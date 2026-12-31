// SPDX-License-Identifier: BSD-2-Clause

//! Checker api operations. Errors and resource limits retain the public checker contract.

use crate::nbe::val::{Clo, EMPTY_VENV, FVAR_UID_BIT, Head, NONE, Val, ValId};
use crate::nbe::{ID_LEVEL_SUB, level_slice};
use crate::syntax::expr::{BinderInfo, ExprId};
use crate::syntax::theory::KernelError;

use crate::check::context::{Mode, R, TypeChecker, guard_stack};

impl<'env> TypeChecker<'env> {
    pub(crate) fn eval_and_quote(
        &mut self,
        e: ExprId,
        core_only: bool,
    ) -> Result<ExprId, KernelError> {
        let r = (|| {
            let v = self.eval(EMPTY_VENV, ID_LEVEL_SUB, e)?;
            let w = if core_only {
                self.whnf_core_val(v)?
            } else {
                self.whnf_val(v)?
            };
            self.quote_val(w, 0, &mut Vec::new())
        })();
        self.export(r)
    }
    /// Weak-head normalizes `e` and quotes the resulting value back into [`ExprId`].
    pub fn whnf(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        self.eval_and_quote(e, false)
    }
    /// Reduces `e` via iota/projection/zeta without delta unfolding or `Nat` arithmetic.
    pub fn whnf_core(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        self.eval_and_quote(e, true)
    }

    /// Infers and checks the closed type of `root`.
    pub fn infer_type(&mut self, root: ExprId) -> Result<ExprId, KernelError> {
        let r = (|| {
            self.req(
                self.exprs.loose_bvar_range(root) == 0,
                "loose bvar in infer_type",
            )?;
            let ty = self.infer(EMPTY_VENV, ID_LEVEL_SUB, root, Mode::Check)?;
            self.quote_val(ty, 0, &mut Vec::new())
        })();
        self.export(r)
    }

    /// Checks typed definitional equality between `root_t` and `root_s`.
    pub fn is_def_eq(&mut self, root_t: ExprId, root_s: ExprId) -> Result<bool, KernelError> {
        let r = self.def_eq_roots(root_t, root_s, true);
        self.export(r)
    }

    pub(crate) fn check_def_eq_with_types(
        &mut self,
        a: ExprId,
        b: ExprId,
    ) -> Result<bool, KernelError> {
        let r = (|| {
            let ta = self.infer(EMPTY_VENV, ID_LEVEL_SUB, a, Mode::Check)?;
            let tb = self.infer(EMPTY_VENV, ID_LEVEL_SUB, b, Mode::Check)?;
            Ok(self.def_eq_val(ta, tb, true)? && self.def_eq_roots(a, b, true)?)
        })();
        self.export(r)
    }

    pub(crate) fn def_eq_roots(&mut self, a: ExprId, b: ExprId, typed: bool) -> R<bool> {
        if a == b {
            self.counters.def_eq_calls += 1;
            return Ok(true);
        }
        let (vt, vs) = (
            self.eval(EMPTY_VENV, ID_LEVEL_SUB, a)?,
            self.eval(EMPTY_VENV, ID_LEVEL_SUB, b)?,
        );
        self.def_eq_val(vt, vs, typed)
    }

    #[inline(never)]
    pub(crate) fn quote_val(
        &mut self,
        v: ValId,
        depth: u32,
        binds: &mut Vec<(u32, u32)>,
    ) -> R<ExprId> {
        guard_stack!(self, |tc| tc.quote_val(v, depth, binds));
        self.tick()?;
        if let Some(atom) = self
            .s
            .quote_atom(&mut self.exprs, &self.env.levels, v, depth, binds)
        {
            return Ok(atom);
        }
        match self.s.bank.decode(v) {
            Val::Pi(dom, clo) => {
                let c_cod = self.s.bank.memo(v).whnf_core;
                if c_cod != NONE {
                    let dom_e = self.quote_val(dom, depth, binds)?;
                    let body_e = self.quote_val(c_cod, depth + 1, binds)?;
                    Ok(self.exprs.mk_pi(0, BinderInfo::Default, dom_e, body_e))
                } else {
                    self.quote_binder(dom, clo, true, depth, binds)
                }
            }
            Val::Lam(de, clo) => {
                let dom = self.eval(clo.env, clo.sub, de)?;
                self.quote_binder(dom, clo, false, depth, binds)
            }
            Val::Neu(head, st, len) => {
                let mut acc = match head {
                    Head::Const(cname, ls) => self.exprs.mk_const(
                        &(&self.env.levels, &self.s.level_scratch),
                        cname,
                        level_slice(&self.s.subs, ls),
                    ),
                    Head::Proj(sname, idx, sv) => {
                        let se = self.quote_val(sv, depth, binds)?;
                        self.exprs.mk_proj(sname, idx, se)
                    }
                    Head::Local(lidx) => {
                        let (uid, _, let_val) = self.s.bank.locals[lidx as usize];
                        if (uid & FVAR_UID_BIT) != 0 {
                            self.exprs.mk_fvar(uid & !FVAR_UID_BIT)
                        } else if let Some((_, lvl)) = binds.iter().rev().find(|p| p.0 == uid) {
                            self.exprs.mk_bvar(depth - 1 - *lvl)
                        } else if let_val != NONE {
                            self.quote_val(let_val, depth, binds)?
                        } else {
                            return self.fail("unbound local in quote");
                        }
                    }
                };
                for a in self.s.bank.spine(st, len).to_vec() {
                    let ae = self.quote_val(a, depth, binds)?;
                    acc = self.exprs.mk_app(acc, ae);
                }
                Ok(acc)
            }
            _ => unreachable!(),
        }
    }

    pub(crate) fn quote_binder(
        &mut self,
        dom: ValId,
        clo: Clo,
        is_pi: bool,
        depth: u32,
        binds: &mut Vec<(u32, u32)>,
    ) -> R<ExprId> {
        let dom_e = self.quote_val(dom, depth, binds)?;
        let body_e = if !clo.typed && clo.env == EMPTY_VENV && clo.sub == ID_LEVEL_SUB {
            clo.body
        } else {
            let uid = self.s.next_local_uid;
            self.s.next_local_uid += 1;
            let x = self.s.mk_local_raw(uid, dom, NONE);
            binds.push((uid, depth));
            let res = self
                .inst_clo(clo, x)
                .and_then(|val| self.quote_val(val, depth + 1, binds));
            binds.pop();
            res?
        };
        Ok(if is_pi {
            self.exprs.mk_pi(0, BinderInfo::Default, dom_e, body_e)
        } else {
            self.exprs.mk_lam(0, BinderInfo::Default, dom_e, body_e)
        })
    }
}
