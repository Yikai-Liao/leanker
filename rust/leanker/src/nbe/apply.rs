// SPDX-License-Identifier: BSD-2-Clause

//! Checker apply operations. Errors and resource limits retain the public checker contract.

use stria::WordMap;

use crate::nbe::val::{
    Clo, DERIVE_UID_BIT, Head, NONE, VENV_FRAME, VT_LAM, VT_PI, Val, ValEnvId, ValEnvNode, ValId,
    ValRaw,
};
use crate::syntax::expr::TAG_LAM;

use crate::check::context::{Mode, R, Subst, TypeChecker, guard_stack, vtry};

impl<'env> TypeChecker<'env> {
    #[inline(always)]
    pub(crate) fn inst_clo(&mut self, c: Clo, x: ValId) -> R<ValId> {
        let v = self.inst_clo_raw(c, x);
        self.ok_val(v)
    }

    #[inline(always)]
    pub(crate) fn inst_clo_raw(&mut self, c: Clo, x: ValId) -> ValId {
        let env1 = self.s.push_env(c.env, x);
        if c.typed {
            self.infer_raw(env1, c.sub, c.body, Mode::Only)
        } else {
            self.eval_raw(env1, c.sub, c.body)
        }
    }

    #[inline(always)]
    pub(crate) fn apply(&mut self, f: ValId, args: &[ValId]) -> R<ValId> {
        let v = self.apply_raw(f, args);
        self.ok_val(v)
    }

    pub(crate) fn apply_raw(&mut self, mut f: ValId, args: &[ValId]) -> ValId {
        let mut i = 0usize;
        while i < args.len() {
            match self.s.bank.decode(f) {
                Val::Lam(_, c) if !c.typed => {
                    self.counters.beta_steps += 1;
                    let (mut env, mut body) = (self.s.push_env(c.env, args[i]), c.body);
                    i += 1;
                    while i < args.len() && (self.entry(body).w0 & 0xF) as u8 == TAG_LAM {
                        (env, body, i) =
                            (self.s.push_env(env, args[i]), self.entry(body).w2, i + 1);
                    }
                    f = vtry!(self.eval_raw(env, c.sub, body));
                }
                Val::Lam(_, c) => {
                    self.counters.beta_steps += 1;
                    (f, i) = (vtry!(self.inst_clo_raw(c, args[i])), i + 1);
                }
                Val::Neu(head, st, len) => {
                    let rest = &args[i..];
                    return if len == 0 {
                        self.s.mk_neu(head, rest)
                    } else {
                        self.s.mk_neu_core(head, is_open(f), st, len, rest)
                    };
                }
                _ => return self.fail_val("function expected in application"),
            }
        }
        f
    }
    pub(crate) fn apply_spine(&mut self, f: ValId, st: u32, len: u32) -> R<ValId> {
        let n = len as usize;
        if n == 0 {
            Ok(f)
        } else if n <= 16 {
            let mut buf = [0u32; 16];
            buf[..n].copy_from_slice(self.s.bank.spine(st, len));
            self.apply(f, &buf[..n])
        } else {
            let vec = self.s.bank.spine(st, len).to_vec();
            self.apply(f, &vec)
        }
    }

    pub(crate) fn run_zeta(&mut self, sub: Subst<'_>, t: ValId) -> R<ValId> {
        if !is_open(t) {
            return Ok(t);
        }
        let mut memo = core::mem::take(&mut self.s.zeta_memo);
        let res = self.zeta_val(sub, t, &mut memo);
        memo.iter_mut().for_each(WordMap::clear);
        self.s.zeta_memo = memo;
        res
    }
    pub(crate) fn zeta_val(
        &mut self,
        sub: Subst<'_>,
        t: ValId,
        memo: &mut [WordMap<u32>; 2],
    ) -> R<ValId> {
        if !is_open(t) {
            return Ok(t);
        }
        if let Some(&r) = memo[0].get(t as u64) {
            return Ok(r);
        }
        self.zeta_open(sub, t, memo)
    }

    #[inline(never)]
    pub(crate) fn zeta_open(
        &mut self,
        sub: Subst<'_>,
        t: ValId,
        memo: &mut [WordMap<u32>; 2],
    ) -> R<ValId> {
        guard_stack!(self, |tc| tc.zeta_open(sub, t, memo));
        self.tick()?;
        let r = match self.s.bank.decode(t) {
            Val::Neu(head, st, len) => {
                let (mut vs, mut changed) = (Vec::with_capacity(len as usize), false);
                for i in 0..len as usize {
                    let old = self.s.bank.spine_at(st as usize + i);
                    let nv = self.zeta_val(sub, old, memo)?;
                    changed |= nv != old;
                    vs.push(nv);
                }
                let hit = match (head, sub) {
                    (Head::Local(li), Subst::One(u, rep))
                        if self.s.bank.locals[li as usize].0 == u =>
                    {
                        Some(rep)
                    }
                    (Head::Local(li), Subst::Slots(sv)) => {
                        let u = self.s.bank.locals[li as usize].0;
                        ((u & DERIVE_UID_BIT) != 0).then(|| sv[(u as usize) & 63])
                    }
                    _ => None,
                };
                if let Some(rep) = hit {
                    self.apply(rep, &vs)?
                } else if let Head::Proj(sn, idx, sv) = head {
                    let sv1 = self.zeta_val(sub, sv, memo)?;
                    if sv1 != sv {
                        let p = self.mk_proj(sn, idx, sv1);
                        self.apply(p, &vs)?
                    } else if changed {
                        self.s.mk_neu(head, &vs)
                    } else {
                        t
                    }
                } else if changed {
                    self.s.mk_neu(head, &vs)
                } else {
                    t
                }
            }
            Val::Pi(d, c) => {
                let (d1, env1) = (
                    self.zeta_val(sub, d, memo)?,
                    self.zeta_env(sub, c.env, memo)?,
                );
                if (d1, env1) == (d, c.env) {
                    t
                } else {
                    let open = is_open(d1 | env1)
                        || self.exprs.has_fvar(c.body)
                        || c.body >= self.durable_lim;
                    self.s
                        .hc_intern(ValRaw::binder(VT_PI, d1, Clo { env: env1, ..c }), open)
                }
            }
            Val::Lam(de, c) => {
                let env1 = self.zeta_env(sub, c.env, memo)?;
                if env1 == c.env {
                    t
                } else {
                    let open = is_open(env1)
                        || self.exprs.has_fvar(c.body)
                        || de >= self.durable_lim
                        || c.body >= self.durable_lim;
                    self.s
                        .hc_intern(ValRaw::binder(VT_LAM, de, Clo { env: env1, ..c }), open)
                }
            }
            _ => t,
        };
        memo[0].insert(t as u64, r);
        Ok(r)
    }

    pub(crate) fn zeta_env(
        &mut self,
        sub: Subst<'_>,
        env: ValEnvId,
        memo: &mut [WordMap<u32>; 2],
    ) -> R<ValEnvId> {
        if !is_open(env) {
            return Ok(env);
        }
        if let Some(&r) = memo[1].get(env as u64) {
            return Ok(r);
        }
        let ValEnvNode(a, b, _, meta) = self.s.bank.venv_node(env);
        let r = if (meta & VENV_FRAME) != 0 {
            let (mut vals, mut changed, mut open) = (Vec::with_capacity(b as usize), false, false);
            for i in 0..b as usize {
                let old = self.s.bank.frame_at(env, a + i as u32);
                let nv = self.zeta_val(sub, old, memo)?;
                changed |= nv != old;
                open |= is_open(nv);
                vals.push(nv);
            }
            if changed {
                self.s.mk_frame_in(&vals, open)
            } else {
                env
            }
        } else {
            let (t1, h1) = (self.zeta_env(sub, b, memo)?, self.zeta_val(sub, a, memo)?);
            if (t1, h1) == (b, a) {
                env
            } else {
                self.s.push_env(t1, h1)
            }
        };
        memo[1].insert(env as u64, r);
        Ok(r)
    }
}

use crate::nbe::val::is_open;
