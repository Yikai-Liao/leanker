// SPDX-License-Identifier: BSD-2-Clause

//! Checker whnf operations. Errors and resource limits retain the public checker contract.

use std::sync::atomic::Ordering as AtomicOrd;
use stria::mix64;

use crate::check::state::HOT_RULE;
use crate::nbe::val::{DUMMY_VAL, EMPTY_VENV, Head, NONE, Val, ValId, pack_u64};
use crate::nbe::{EMPTY_LEVELS, level_slice};
use crate::syntax::NameId;
use crate::syntax::theory::{DeclKind, Reducibility};

use crate::check::context::{R, TypeChecker, guard_stack};

impl<'env> TypeChecker<'env> {
    #[inline(always)]
    pub(crate) fn whnf_core_val(&mut self, v: ValId) -> R<ValId> {
        if self.s.bank.is_irred(v) {
            return Ok(v);
        }
        let cached = self.s.bank.memo(v).whnf_core;
        if cached != NONE {
            self.counters.whnf_cache_hits += 1;
            return Ok(cached);
        }
        self.whnf_core_miss(v)
    }

    #[inline(never)]
    pub(crate) fn whnf_core_miss(&mut self, v: ValId) -> R<ValId> {
        match self.step_entry() {
            0 => {}
            1 => return self.hop_stack(|tc| tc.whnf_core_miss(v)),
            _ => return Err(self.last_stop),
        }
        let Val::Neu(head, st, len) = self.s.bank.decode(v) else {
            unreachable!()
        };
        let r = match head {
            Head::Const(cname, ls) => match self.reduce_rec_or_quot(cname, ls, st, len)? {
                Some(next) => self.whnf_core_val(next)?,
                None => v,
            },
            Head::Proj(sname, idx, sv) => match self.reduce_proj(sname, idx, sv)? {
                Some(fv) => {
                    let app = self.apply_spine(fv, st, len)?;
                    self.whnf_core_val(app)?
                }
                None => v,
            },
            Head::Local(li) => {
                self.counters.zeta_steps += 1;
                let app = self.apply_spine(self.s.bank.locals[li as usize].2, st, len)?;
                self.whnf_core_val(app)?
            }
        };
        if !self.deriving || !is_open(v) {
            self.s.bank.set_whnf_core(v, r);
        }
        Ok(r)
    }

    #[inline(always)]
    pub(crate) fn whnf_val(&mut self, v: ValId) -> R<ValId> {
        let r = self.whnf_val_raw(v);
        self.ok_val(r)
    }

    #[inline(always)]
    pub(crate) fn whnf_val_raw(&mut self, v: ValId) -> ValId {
        if self.s.bank.is_irred(v) {
            return v;
        }
        let cached = self.s.bank.memo(v).whnf;
        if cached != NONE {
            self.counters.whnf_cache_hits += 1;
            return cached;
        }
        self.whnf_val_slow(v).unwrap_or(NONE)
    }

    #[inline(never)]
    pub(crate) fn whnf_val_slow(&mut self, v: ValId) -> R<ValId> {
        guard_stack!(self, |tc| tc.whnf_val_slow(v));
        let mut mono_oid: Option<usize> = None;
        if !self.deriving
            && self.local_consts.is_none()
            && self.env.nat_verified
            && self.env.bool_verified
            && let Val::Neu(Head::Const(cname, EMPTY_LEVELS), _, 0) = self.s.bank.decode(v)
            && let Some(ref plans) = self.env.sealed_plans
            && let Some(&oid) = plans.name_to_order.get(cname as usize)
            && oid < self.order_ceiling
            && oid >= plans.pin_ceiling
            && (oid as usize) < plans.mono_ground.len()
        {
            let g = plans.mono_ground[oid as usize].load(AtomicOrd::Relaxed);
            match g >> 56 {
                0 => mono_oid = Some(oid as usize),
                2 => {
                    let ans = self.s.mk_nat_u64(g & 0x00FF_FFFF_FFFF_FFFF);
                    self.s.bank.set_whnf(v, ans);
                    return Ok(ans);
                }
                3 => {
                    let rc = (g & 0xFFFF_FFFF) as u32;
                    if self.lookup_const(rc).is_some() {
                        let ans = self.s.mk_const_head(rc, EMPTY_LEVELS);
                        self.s.bank.set_whnf(v, ans);
                        return Ok(ans);
                    }
                }
                _ => {}
            }
        }
        self.counters.whnf_calls += 1;
        let (mut cur, mut path, mut plen, mut extra) = (v, [DUMMY_VAL; 16], 0usize, Vec::new());
        let ans = loop {
            self.tick()?;
            let c = self.s.bank.memo(cur).whnf;
            if c != NONE {
                self.counters.whnf_cache_hits += 1;
                break c;
            }
            if plen < 16 {
                path[plen] = cur;
                plen += 1;
            } else {
                extra.push(cur);
            }
            let t1 = self.whnf_core_val(cur)?;
            if let Some(nv) = self.reduce_nat_opt(t1, true)? {
                break nv;
            }
            if self.deriving
                && is_open(t1)
                && matches!(self.s.bank.decode(t1), Val::Neu(Head::Const(c, _), _, _) if self.env.is_nat_prim(c))
            {
                return Ok(t1);
            }
            match self.unfold_val(t1, true)? {
                Some(next) => cur = next,
                None => break t1,
            }
        };
        for &p in path[..plen].iter().chain(&extra) {
            if !self.deriving || !is_open(p) {
                self.s.bank.set_whnf(p, ans);
            }
        }
        if let Some(oid) = mono_oid
            && let Some(ref plans) = self.env.sealed_plans
        {
            let enc = match self.s.bank.decode(ans) {
                Val::NatSmall(n) if n < (1u64 << 56) => (2u64 << 56) | n,
                Val::Neu(Head::Const(rc, EMPTY_LEVELS), _, 0)
                    if matches!(
                        self.lookup_const(rc).map(|i| &i.kind),
                        Some(DeclKind::Constructor { .. }) | Some(DeclKind::Inductive { .. })
                    ) =>
                {
                    (3u64 << 56) | (rc as u64)
                }
                _ => 1u64 << 56,
            };
            plans.mono_ground[oid].store(enc, AtomicOrd::Relaxed);
        }
        Ok(ans)
    }

    pub(crate) fn whnf_unstr(&mut self, v: ValId) -> R<ValId> {
        let w = self.whnf_val(v)?;
        if let Val::Str(sid) = self.s.bank.decode(w)
            && let Some(exp) = self.s.str_to_ctor(
                self.env,
                self.local_consts,
                self.order_ceiling,
                &self.exprs,
                sid,
            )
        {
            return self.whnf_val(exp);
        }
        Ok(w)
    }
    pub(crate) fn delta_hint(&self, v: ValId) -> Option<Reducibility> {
        if self.s.bank.memo(v).unfold == NONE - 1 {
            return None;
        }
        let Val::Neu(Head::Const(cname, ls), _, _) = self.s.bank.decode(v) else {
            return None;
        };
        let info = self.lookup_const(cname)?;
        let DeclKind::Def {
            value: Some(_),
            reducibility,
        } = info.kind
        else {
            return None;
        };
        (level_slice(&self.s.subs, ls).len() == info.level_params.len()).then_some(reducibility)
    }

    pub(crate) fn unfold_val(&mut self, v: ValId, use_rules: bool) -> R<Option<ValId>> {
        let cached = self.s.bank.memo(v).unfold;
        if cached == NONE - 1 {
            return Ok(None);
        }
        if cached != NONE && !use_rules {
            return Ok(Some(cached));
        }
        let Val::Neu(Head::Const(cname, ls), st, len) = self.s.bank.decode(v) else {
            return Ok(None);
        };
        let Some(info) = self.lookup_const(cname) else {
            return Ok(None);
        };
        let DeclKind::Def {
            value: Some(body), ..
        } = info.kind
        else {
            if !self.deriving && self.local_consts.is_none() {
                self.s.bank.set_unfold(v, NONE - 1);
            }
            return Ok(None);
        };
        if level_slice(&self.s.subs, ls).len() != info.level_params.len() {
            return Ok(None);
        }
        if self.local_consts.is_some() {
            let sub = self.mk_sub(&info.level_params, ls);
            let fv = self.eval(EMPTY_VENV, sub, body)?;
            self.counters.delta_steps += 1;
            return self.apply_spine(fv, st, len).map(Some);
        }
        let (is_deriving, dkey) = (self.deriving, pack_u64(cname, ls));
        let dh = mix64(dkey);
        let (def_val, hot) = match self.s.wm64[1].get_with_hash(dh, dkey).copied() {
            Some(entry) => {
                let (dv, mut h) = ((entry >> 32) as u32, entry as u32);
                if h < 32 && !is_deriving {
                    h += 1;
                    self.s.wm64[1].insert_with_hash(dh, dkey, pack_u64(dv, h));
                }
                (dv, h)
            }
            None => {
                let sub = self.mk_sub(&info.level_params, ls);
                let fv = self.eval(EMPTY_VENV, sub, body)?;
                if !is_open(fv) {
                    let keys = &mut self.s.wm64_1_keys;
                    *self.s.wm64[1].get_or_insert_with_hash(dh, dkey, || {
                        keys.push(dkey);
                        0
                    }) = pack_u64(fv, 1);
                }
                (fv, 1)
            }
        };
        let rule_idx = if !use_rules {
            None
        } else if (hot & HOT_RULE) != 0 {
            Some(hot & !HOT_RULE)
        } else if hot == 32 && !is_deriving && !self.env.is_nat_backed(cname) {
            let h = self.derive_rule(def_val, body)?;
            self.s.wm64[1].insert_with_hash(dh, dkey, pack_u64(def_val, h));
            ((h & HOT_RULE) != 0).then_some(h & !HOT_RULE)
        } else {
            None
        };
        if let Some(ri) = rule_idx
            && let Some(fired) = self.fire_rule(ri, st, len)?
        {
            self.counters.delta_steps += 1;
            return Ok(Some(fired));
        }
        if cached != NONE {
            return Ok(Some(cached));
        }
        self.counters.delta_steps += 1;
        let unfolded = self.apply_spine(def_val, st, len)?;
        if !self.deriving || !is_open(v) {
            self.s.bank.set_unfold(v, unfolded);
        }
        Ok(Some(unfolded))
    }

    pub(crate) fn reduce_proj(&mut self, sname: NameId, idx: u32, sv: ValId) -> R<Option<ValId>> {
        if let Some(v) = self.try_proj_through_def(sname, idx, sv) {
            return Ok(Some(v));
        }
        let c = self.whnf_unstr(sv)?;
        let Val::Neu(Head::Const(cname, _), st, len) = self.s.bank.decode(c) else {
            return Ok(None);
        };
        let Some(DeclKind::Constructor { num_params, .. }) =
            self.lookup_const(cname).map(|i| &i.kind)
        else {
            return Ok(None);
        };
        let pos = num_params.saturating_add(idx);
        Ok((pos < len).then(|| {
            self.counters.proj_steps += 1;
            self.s.bank.spine_at((st + pos) as usize)
        }))
    }
}

use crate::nbe::val::is_open;
