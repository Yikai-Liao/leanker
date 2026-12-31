// SPDX-License-Identifier: BSD-2-Clause

//! Checker delta operations. Errors and resource limits retain the public checker contract.

use core::cmp::Ordering;

use crate::nbe::EMPTY_LEVELS;
use crate::nbe::val::{DUMMY_VAL, Head, VT_LAM, Val, ValId};
use crate::syntax::theory::{DeclKind, Reducibility};

use crate::check::context::{R, TypeChecker};

impl<'env> TypeChecker<'env> {
    pub(crate) fn step_delta(&mut self, v: ValId) -> R<ValId> {
        match self.unfold_val(v, false)? {
            Some(u) => self.whnf_core_val(u),
            None => self.fail("delta hint without unfolding"),
        }
    }

    pub(crate) fn lazy_delta(
        &mut self,
        mut t: ValId,
        mut s: ValId,
        typed: bool,
    ) -> R<Result<bool, (ValId, ValId)>> {
        let (mut past, mut past_len, mut steps) = ([(false, DUMMY_VAL); 4], 0usize, 0u32);
        loop {
            if let Some(r) = self.nat_offset_eq(t, s, typed)? {
                return Ok(Ok(r));
            }
            let (ht, hs) = (self.delta_hint(t), self.delta_hint(s));
            let is_add = |tc: &Self, v: ValId| {
                tc.env.nat_verified
                    && matches!(tc.s.bank.decode(v), Val::Neu(Head::Const(c, EMPTY_LEVELS), _, 2) if c == tc.env.wk.nat_add)
            };
            let (ta, sa) = (is_add(self, t), is_add(self, s));
            if ta && sa && self.try_const_congr(t, s, typed, true)? {
                return Ok(Ok(true));
            }
            let (defer_t, defer_s) = (
                ta && !sa && hs.is_some() && steps < 16,
                sa && !ta && ht.is_some() && steps < 16,
            );
            if !is_open(t)
                && let Some(tv) = self.reduce_nat_opt(t, !defer_t)?
            {
                return Ok(Ok(self.def_eq_core(tv, s, typed)?));
            }
            if !is_open(s)
                && let Some(sv) = self.reduce_nat_opt(s, !defer_s)?
            {
                return Ok(Ok(self.def_eq_core(t, sv, typed)?));
            }
            if past_len > 0 && self.met_past(t, s, &past[..past_len], typed)? {
                return Ok(Ok(true));
            }
            match (ht, hs) {
                (None, None) => return Ok(Err((t, s))),
                (Some(_), None) => t = self.step_delta(t)?,
                (None, Some(_)) => s = self.step_delta(s)?,
                (Some(ha), Some(hb)) => {
                    let ord = if defer_t {
                        Ordering::Greater
                    } else if defer_s {
                        Ordering::Less
                    } else {
                        ha.cmp_prio(hb)
                    };
                    if ord == Ordering::Equal {
                        if self.try_const_congr(t, s, typed, true)? {
                            return Ok(Ok(true));
                        }
                        (t, s) = (self.step_delta(t)?, self.step_delta(s)?);
                    } else {
                        let (right, h_cur, cur) = if ord == Ordering::Greater {
                            (true, hb, s)
                        } else {
                            (false, ha, t)
                        };
                        if past_len < 4
                            && matches!(h_cur, Reducibility::Regular(_))
                            && matches!(self.s.bank.decode(cur), Val::Neu(Head::Const(..), _, len) if len > 0)
                        {
                            past[past_len] = (right, cur);
                            past_len += 1;
                        }
                        if right {
                            s = self.step_delta(s)?;
                        } else {
                            t = self.step_delta(t)?;
                        }
                    }
                }
            }
            steps += 1;
            if let Some(r) = self.quick_eq(t, s, typed)? {
                return Ok(Ok(r));
            }
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn met_past(
        &mut self,
        t: ValId,
        s: ValId,
        past: &[(bool, ValId)],
        typed: bool,
    ) -> R<bool> {
        for &(right, p) in past {
            if self.try_const_congr(if right { t } else { s }, p, typed, true)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(crate) fn def_eq_app(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        let (Val::Neu(th, _, tl), Val::Neu(sh, _, sl)) =
            (self.s.bank.decode(t), self.s.bank.decode(s))
        else {
            return Ok(false);
        };
        if tl == 0 || tl != sl {
            return Ok(false);
        }
        let h_eq = match (th, sh) {
            (Head::Local(ia), Head::Local(ib)) => ia == ib,
            (Head::Const(ca, la), Head::Const(cb, lb)) => ca == cb && self.levels_eq(la, lb),
            (Head::Proj(ma, ia, xa), Head::Proj(mb, ib, xb)) => {
                ma == mb && ia == ib && self.def_eq_val(xa, xb, typed)?
            }
            _ => false,
        };
        if h_eq {
            self.args_eq(t, s, typed)
        } else {
            Ok(false)
        }
    }

    pub(crate) fn eta_fun(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        let Val::Lam(tl, tc_clo) = self.s.bank.decode(t) else {
            return Ok(false);
        };
        if (self.s.bank.raw(s).0[0] & 7) == VT_LAM || self.deriving {
            return Ok(false);
        }
        let st = self.type_of_val(s)?;
        let st_w = self.whnf_val(st)?;
        let Val::Pi(d, _) = self.s.bank.decode(st_w) else {
            return Ok(false);
        };
        let td = self.eval(tc_clo.env, tc_clo.sub, tl)?;
        if td != d && !self.def_eq_val(td, d, typed)? {
            return Ok(false);
        }
        self.with_depth(|tc| {
            let x = tc.binder_local(d);
            let (a, b) = (tc.inst_clo(tc_clo, x)?, tc.apply(s, &[x])?);
            tc.def_eq_val(a, b, typed)
        })
    }

    pub(crate) fn eta_struct(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        if self.deriving {
            return Ok(false);
        }
        let Val::Neu(Head::Const(ctor_name, cls), st, len) = self.s.bank.decode(s) else {
            return Ok(false);
        };
        let Some(DeclKind::Constructor {
            induct,
            num_params,
            num_fields,
            ..
        }) = self.lookup_const(ctor_name).map(|i| &i.kind)
        else {
            return Ok(false);
        };
        let (induct, np, nf) = (*induct, *num_params, *num_fields);
        if len != np + nf {
            return Ok(false);
        }
        let Some((cn, _, _, ttw, _)) = self.struct_eta_check(induct, t, Some(cls), typed)? else {
            return Ok(false);
        };
        if cn != ctor_name {
            return Ok(false);
        }
        let st_ty = self.type_of_val(s)?;
        if !self.def_eq_val(ttw, st_ty, typed)? {
            return Ok(false);
        }
        for (i, fv) in self
            .s
            .bank
            .spine(st + np, nf)
            .to_vec()
            .into_iter()
            .enumerate()
        {
            let p = self.mk_proj(induct, i as u32, t);
            if !self.def_eq_val(p, fv, typed)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn string_expand_eq(&mut self, t: ValId, s: ValId, typed: bool) -> R<Option<bool>> {
        let wk = &self.env.wk;
        for (a, b, flip) in [(t, s, false), (s, t, true)] {
            if let Val::Str(sid) = self.s.bank.decode(a)
                && matches!(self.s.bank.decode(b), Val::Neu(Head::Const(n, _), _, _) if n == wk.string_of_list || n == wk.string_mk)
                && let Some(exp) = self.s.str_to_ctor(
                    self.env,
                    self.local_consts,
                    self.order_ceiling,
                    &self.exprs,
                    sid,
                )
            {
                return Ok(Some(if flip {
                    self.def_eq_core(b, exp, typed)?
                } else {
                    self.def_eq_core(exp, b, typed)?
                }));
            }
        }
        Ok(None)
    }

    pub(crate) fn eta_partial(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        let cand = |tc: &Self, v: ValId| {
            matches!(tc.s.bank.decode(v), Val::Neu(Head::Const(c, _), _, l)
                if tc.env.is_partial_eta_cand(tc.local_consts, tc.order_ceiling, c, l))
        };
        if self.deriving || (!cand(self, t) && !cand(self, s)) {
            return Ok(false);
        }
        let (tt, st) = (self.type_of_val(t)?, self.type_of_val(s)?);
        let (ttw, stw) = (self.whnf_val(tt)?, self.whnf_val(st)?);
        let (Val::Pi(d, _), Val::Pi(e, _)) = (self.s.bank.decode(ttw), self.s.bank.decode(stw))
        else {
            return Ok(false);
        };
        if d != e && !self.def_eq_val(d, e, typed)? {
            return Ok(false);
        }
        self.with_depth(|tc| {
            let x = tc.binder_local(d);
            let (a, b) = (tc.apply(t, &[x])?, tc.apply(s, &[x])?);
            tc.def_eq_val(a, b, typed)
        })
    }

    pub(crate) fn unit_valued(&mut self, v: ValId, typed: bool) -> R<bool> {
        let ty = self.type_of_val(v)?;
        let tyw = self.whnf_val(ty)?;
        match self.s.bank.decode(tyw) {
            Val::Pi(d, _) if typed => self.with_depth(|tc| {
                let x = tc.binder_local(d);
                let b = tc.apply(v, &[x])?;
                tc.unit_valued(b, typed)
            }),
            Val::Neu(Head::Const(ind_name, _), _, _) => {
                let Some((_, _, nf, _, _)) = self.struct_eta_check(ind_name, v, None, typed)?
                else {
                    return Ok(false);
                };
                if !typed && nf != 0 {
                    return Ok(false);
                }
                for i in 0..nf {
                    let p = self.mk_proj(ind_name, i, v);
                    let pt = self.type_of_val(p)?;
                    if !(typed && self.is_prop_val(pt)?) && !self.unit_valued(p, typed)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }
}

use crate::nbe::val::is_open;
