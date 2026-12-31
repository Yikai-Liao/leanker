// SPDX-License-Identifier: BSD-2-Clause

//! Checker conv operations. Errors and resource limits retain the public checker contract.

use stria::mix64;

use crate::check::state::V_PFAIL;
use crate::nbe::EMPTY_LEVELS;
use crate::nbe::val::{DUMMY_VAL, Head, NAT0_VAL, Val, ValId, pack_sym};
use crate::syntax::level_eq;
use crate::syntax::theory::Reducibility;

use crate::check::context::{R, Stop, TypeChecker};

impl<'env> TypeChecker<'env> {
    pub(crate) fn def_eq_val(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        self.counters.def_eq_calls += 1;
        if t == s {
            return Ok(true);
        }
        let (rf_t, rf_s) = (self.s.bank.rigid_fp(t), self.s.bank.rigid_fp(s));
        if rf_t != 0 && rf_s != 0 && rf_t != rf_s {
            return Ok(false);
        }
        if let Some(ans) = self.s.lookup_verdict(t, s, typed) {
            self.counters.def_eq_cache_hits += 1;
            return Ok(ans);
        }
        self.def_eq_slow(t, s, typed)
    }

    #[inline(never)]
    pub(crate) fn def_eq_slow(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        self.tick()?;
        let mut fuel = 512u32;
        if self.s.bank.same_val(t, s, &mut fuel) {
            self.s.record_verdict(self.deriving, t, s, typed, true);
            return Ok(true);
        }
        let eq = if self.stack_low() {
            self.hop_stack(|tc| tc.def_eq_core(t, s, typed))?
        } else {
            self.def_eq_core(t, s, typed)?
        };
        self.s.record_verdict(self.deriving, t, s, typed, eq);
        Ok(eq)
    }

    pub(crate) fn quick_eq(&mut self, t: ValId, s: ValId, typed: bool) -> R<Option<bool>> {
        if t == s || self.s.lookup_verdict(t, s, typed) == Some(true) {
            return Ok(Some(true));
        }
        Ok(match (self.s.bank.decode(t), self.s.bank.decode(s)) {
            (Val::Lam(..), Val::Lam(..)) | (Val::Pi(..), Val::Pi(..)) => {
                Some(self.def_eq_binding(t, s, typed)?)
            }
            (Val::Sort(a), Val::Sort(b)) => {
                Some(level_eq(&self.env.levels, &mut self.s.level_scratch, a, b))
            }
            (Val::NatSmall(a), Val::NatSmall(b)) => Some(a == b),
            (Val::NatBig(a), Val::NatBig(b)) => {
                Some(self.s.bank.nats[a as usize] == self.s.bank.nats[b as usize])
            }
            (Val::NatSmall(_), Val::NatBig(_)) | (Val::NatBig(_), Val::NatSmall(_)) => Some(false),
            (Val::Str(a), Val::Str(b)) => {
                Some(a == b || self.exprs.string(a) == self.exprs.string(b))
            }
            _ => None,
        })
    }

    #[inline(never)]
    pub(crate) fn def_eq_binding(&mut self, t0: ValId, s0: ValId, typed: bool) -> R<bool> {
        self.with_depth(|tc| {
            let (mut t, mut s) = (t0, s0);
            loop {
                let (is_pi, td, c1, sd, c2) = match (tc.s.bank.decode(t), tc.s.bank.decode(s)) {
                    (Val::Pi(td, c1), Val::Pi(sd, c2)) => (true, td, c1, sd, c2),
                    (Val::Lam(te, c1), Val::Lam(se, c2)) => {
                        if te == se && c1.same_key(c2) {
                            return Ok(true);
                        }
                        (
                            false,
                            tc.eval(c1.env, c1.sub, te)?,
                            c1,
                            tc.eval(c2.env, c2.sub, se)?,
                            c2,
                        )
                    }
                    _ => return tc.def_eq_val(t, s, typed),
                };
                if td != sd && !tc.def_eq_val(td, sd, typed)? {
                    return Ok(false);
                }
                if c1.same_key(c2) {
                    return Ok(true);
                }
                let x = if c1.uses_b0 || c2.uses_b0 {
                    tc.s.conv_local(tc.binder_depth, sd)
                } else {
                    DUMMY_VAL
                };
                tc.binder_depth += 1;
                (t, s) = if is_pi {
                    (tc.inst_pi(t, c1, x)?, tc.inst_pi(s, c2, x)?)
                } else {
                    (tc.inst_clo(c1, x)?, tc.inst_clo(c2, x)?)
                };
            }
        })
    }

    pub(crate) fn try_const_congr(
        &mut self,
        a: ValId,
        b: ValId,
        typed: bool,
        reg_only: bool,
    ) -> R<bool> {
        let (Val::Neu(Head::Const(ca, la), _, len_a), Val::Neu(Head::Const(cb, lb), _, len_b)) =
            (self.s.bank.decode(a), self.s.bank.decode(b))
        else {
            return Ok(false);
        };
        if len_a == 0 || len_a != len_b || ca != cb {
            return Ok(false);
        }
        let Some(hint) = self.delta_hint(a) else {
            return Ok(false);
        };
        if reg_only && !matches!(hint, Reducibility::Regular(_)) {
            return Ok(false);
        }
        if !self.levels_eq(la, lb) {
            return Ok(false);
        }
        let budget =
            if !reg_only && matches!(hint, Reducibility::Abbrev | Reducibility::Regular(0..=2)) {
                1_024
            } else {
                16_384
            };
        self.probe_args(a, b, typed, budget)
    }

    #[inline(never)]
    pub(crate) fn def_eq_core(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        if let Some(r) = self.quick_eq(t, s, typed)? {
            return Ok(r);
        }
        if self.env.bool_verified {
            let (bt, bf) = (self.env.wk.bool_true, self.env.wk.bool_false);
            for (x, y) in [(t, s), (s, t)] {
                if !is_open(x)
                    && matches!(self.s.bank.decode(y), Val::Neu(Head::Const(n, EMPTY_LEVELS), _, 0) if n == bt)
                {
                    let xw = self.whnf_val(x)?;
                    if let Val::Neu(Head::Const(n, EMPTY_LEVELS), _, 0) = self.s.bank.decode(xw)
                        && (n == bt || n == bf)
                    {
                        return Ok(n == bt);
                    }
                }
            }
        }
        if self.try_const_congr(t, s, typed, false)? {
            return Ok(true);
        }
        if typed && let Some(r) = self.check_proof_irrel(t, s)? {
            return Ok(r);
        }
        let (tn, sn) = (self.whnf_core_val(t)?, self.whnf_core_val(s)?);
        if (tn != t || sn != s)
            && let Some(r) = self.quick_eq(tn, sn, typed)?
        {
            return Ok(r);
        }
        let (tn, sn) = match self.lazy_delta(tn, sn, typed)? {
            Ok(r) => return Ok(r),
            Err(pair) => pair,
        };
        match (self.s.bank.decode(tn), self.s.bank.decode(sn)) {
            (Val::Neu(Head::Const(ca, la), _, 0), Val::Neu(Head::Const(cb, lb), _, 0))
                if ca == cb && self.levels_eq(la, lb) =>
            {
                return Ok(true);
            }
            (Val::Neu(Head::Proj(ma, ia, xa), _, 0), Val::Neu(Head::Proj(mb, ib, xb), _, 0))
                if (ma, ia) == (mb, ib) && self.def_eq_val(xa, xb, typed)? =>
            {
                return Ok(true);
            }
            _ => {}
        }
        let (tnn, snn) = (self.whnf_core_val(tn)?, self.whnf_core_val(sn)?);
        if tnn != tn || snn != sn {
            return self.def_eq_core(tnn, snn, typed);
        }
        if self.def_eq_app(tn, sn, typed)?
            || self.eta_fun(tn, sn, typed)?
            || self.eta_fun(sn, tn, typed)?
            || self.eta_struct(tn, sn, typed)?
            || self.eta_struct(sn, tn, typed)?
            || self.eta_partial(tn, sn, typed)?
        {
            return Ok(true);
        }
        if let Some(r) = self.string_expand_eq(tn, sn, typed)? {
            return Ok(r);
        }
        if self.deriving || !self.unit_valued(tn, typed)? {
            return Ok(false);
        }
        let (tt, st) = (self.type_of_val(tn)?, self.type_of_val(sn)?);
        self.def_eq_core(tt, st, typed)
    }

    pub(crate) fn check_proof_irrel(&mut self, t: ValId, s: ValId) -> R<Option<bool>> {
        if self.deriving
            || self.env.val_not_proof(
                &self.s.bank,
                self.local_consts,
                self.order_ceiling,
                &self.exprs,
                &self.s.level_scratch,
                t,
            )
        {
            return Ok(None);
        }
        let tt = self.type_of_val(t)?;
        if !self.is_prop_val(tt)? {
            return Ok(None);
        }
        self.counters.proof_irrel_hits += 1;
        if self.env.val_not_proof(
            &self.s.bank,
            self.local_consts,
            self.order_ceiling,
            &self.exprs,
            &self.s.level_scratch,
            s,
        ) {
            return Ok(Some(false));
        }
        let st = self.type_of_val(s)?;
        self.def_eq_val(tt, st, true).map(Some)
    }

    pub(crate) fn probe_args(&mut self, t: ValId, s: ValId, typed: bool, budget: u32) -> R<bool> {
        let vtier = usize::from(is_open(t | s));
        let fkey = pack_sym(t, s);
        let fh = mix64(fkey);
        if (self.s.verdicts[vtier]
            .get_with_hash(fh, fkey)
            .copied()
            .unwrap_or(0)
            & V_PFAIL)
            != 0
        {
            return Ok(false);
        }
        if self.get_fuel().is_some() {
            return self.args_eq(t, s, typed);
        }
        self.set_fuel(Some(budget));
        let r = self.args_eq(t, s, typed);
        self.set_fuel(None);
        match r {
            Ok(true) => Ok(true),
            Ok(false) | Err(Stop::Fuel) => {
                *self.s.verdicts[vtier].get_or_insert_with_hash(fh, fkey, || 0) |= V_PFAIL;
                Ok(false)
            }
            Err(Stop::Err) => Err(Stop::Err),
        }
    }

    pub(crate) fn args_eq(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        let (Val::Neu(th, ts, tl), Val::Neu(_, ss, sl)) =
            (self.s.bank.decode(t), self.s.bank.decode(s))
        else {
            return Ok(false);
        };
        if tl != sl {
            return Ok(false);
        }
        let n = tl as usize;
        if n == 0 {
            return Ok(true);
        }
        let rel = match th {
            Head::Const(cname, _) => self.s.relevant_mask64(
                self.env,
                self.local_consts,
                self.order_ceiling,
                &self.exprs,
                (cname, n, typed),
            ),
            _ => u64::MAX,
        };
        for i in 0..n {
            if i >= 64 || ((rel >> i) & 1) != 0 {
                let (ai, bi) = (
                    self.s.bank.spine_at(ts as usize + i),
                    self.s.bank.spine_at(ss as usize + i),
                );
                if ai != bi && !self.def_eq_val(ai, bi, typed)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    pub(crate) fn nat_offset_eq(
        &mut self,
        mut t: ValId,
        mut s: ValId,
        typed: bool,
    ) -> R<Option<bool>> {
        let is_zero = |tc: &Self, v: ValId| {
            v == NAT0_VAL
                || (tc.env.nat_verified
                    && matches!(tc.s.bank.decode(v), Val::Neu(Head::Const(c, EMPTY_LEVELS), _, 0) if c == tc.env.wk.nat_zero))
        };
        let is_succ = |tc: &Self, v: ValId| {
            tc.env.nat_verified
                && matches!(tc.s.bank.decode(v), Val::Neu(Head::Const(c, EMPTY_LEVELS), _, 1) if c == tc.env.wk.nat_succ)
        };
        let mut peeled = false;
        loop {
            if t == s || (is_zero(self, t) && is_zero(self, s)) {
                return Ok(Some(true));
            }
            if !is_succ(self, t) && !is_succ(self, s) {
                return Ok(if peeled {
                    Some(self.def_eq_val(t, s, typed)?)
                } else {
                    None
                });
            }
            let (Some(a), Some(b)) = (
                self.s.nat_pred_val(self.env, t),
                self.s.nat_pred_val(self.env, s),
            ) else {
                return Ok(if peeled {
                    Some(self.def_eq_val(t, s, typed)?)
                } else {
                    None
                });
            };
            (t, s, peeled) = (a, b, true);
        }
    }
}

use crate::nbe::val::is_open;
