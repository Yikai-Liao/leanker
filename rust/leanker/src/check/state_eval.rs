// SPDX-License-Identifier: BSD-2-Clause

//! State eval operations over shared session state.

use std::sync::atomic::Ordering;
use stria::FlatMap;

use crate::nbe::val::{
    CHECKED_BIT, FVAR_UID_BIT, Head, NONE, Val, ValEnvId, ValId, pack_open, pack_u64,
};
use crate::nbe::{
    EMPTY_LEVELS, LevelSliceId, LevelSubId, intern_level_1, level_slice, strip_motive_level,
};
use crate::syntax::expr::{ExprBank, ExprId};
use crate::syntax::{LEVEL_ZERO, LevelBank, NameId};
use crate::syntax::{NatLit, NatOp, nat_pred};
use stria::mix64;

use crate::syntax::theory::{ConstantInfo, DeclKind, Environment};

use crate::check::state::SavedTcState;
impl SavedTcState {
    pub(crate) fn relevant_mask64(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprBank,
        (cname, count, typed): (NameId, usize, bool),
    ) -> u64 {
        let capped = count.min(64);
        if local.is_some() {
            return env.const_relevant_mask64(local, ceil, exprs, cname, capped, typed);
        }
        if let Some(ref plans) = env.sealed_plans
            && let Some(&oid) = plans.name_to_order.get(cname as usize)
            && oid < ceil
            && (oid as usize) < plans.def_lam_arity.len()
            && capped >= plans.def_lam_arity[oid as usize] as usize
        {
            let bit = if typed { 2u8 } else { 1u8 };
            let slot = if typed {
                &plans.rel_typed[oid as usize]
            } else {
                &plans.rel_untyped[oid as usize]
            };
            let mask_cap = if capped == 64 {
                u64::MAX
            } else {
                (1u64 << capped) - 1
            };
            if (plans.rel_state[oid as usize].load(Ordering::Acquire) & bit) != 0 {
                return slot.load(Ordering::Relaxed) & mask_cap;
            }
            let full = env.const_relevant_mask64(None, ceil, exprs, cname, 64, typed);
            slot.store(full, Ordering::Relaxed);
            plans.rel_state[oid as usize].fetch_or(bit, Ordering::Release);
            return full & mask_cap;
        }
        let key = pack_u64(cname, (capped as u32) | (u32::from(typed) << 16));
        let h = mix64(key);
        if let Some(&m) = self.wm64[2].get_with_hash(h, key) {
            return m;
        }
        let m = env.const_relevant_mask64(None, ceil, exprs, cname, capped, typed);
        self.wm64[2].insert_with_hash(h, key, m);
        m
    }

    pub(crate) fn mk_proj_val(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        (sname, idx, sv): (NameId, u32, ValId),
        proj_steps: &mut u64,
    ) -> ValId {
        let m = self.bank.memo(sv);
        let t = if m.whnf != NONE {
            m.whnf
        } else if m.whnf_core != NONE {
            m.whnf_core
        } else {
            sv
        };
        if let Val::Neu(Head::Const(c, _), st, len) = self.bank.decode(t)
            && let Some(DeclKind::Constructor { num_params, .. }) =
                env.lookup_visible(local, ceil, c).map(|i| &i.kind)
        {
            let pos = num_params.saturating_add(idx);
            if pos < len {
                *proj_steps += 1;
                return self.bank.spine_at((st + pos) as usize);
            }
        }
        self.mk_neu(Head::Proj(sname, idx, sv), &[])
    }

    pub(crate) fn nat_pred_val(&mut self, env: &Environment, v: ValId) -> Option<ValId> {
        match self.bank.decode(v) {
            Val::NatSmall(n) if n > 0 => Some(self.mk_nat_u64(n - 1)),
            Val::NatBig(ni) => {
                let p = nat_pred(&self.bank.nats[ni as usize])?;
                Some(self.mk_nat(p))
            }
            Val::Neu(Head::Const(c, EMPTY_LEVELS), st, 1)
                if env.nat_verified && c == env.wk.nat_succ =>
            {
                Some(self.bank.spine_at(st as usize))
            }
            _ => None,
        }
    }

    pub(crate) fn nat_to_ctor(&mut self, env: &Environment, v: ValId) -> ValId {
        match self.nat_pred_val(env, v) {
            Some(p) => self.mk_neu(Head::Const(env.wk.nat_succ, EMPTY_LEVELS), &[p]),
            None => self.mk_const_head(env.wk.nat_zero, EMPTY_LEVELS),
        }
    }

    pub(crate) fn str_to_ctor(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprBank,
        sid: u32,
    ) -> Option<ValId> {
        let wk = &env.wk;
        if !env.nat_verified
            || [wk.list_cons, wk.list_nil, wk.char_ty]
                .iter()
                .any(|&c| env.lookup_visible(local, ceil, c).is_none())
        {
            return None;
        }
        let s = exprs.string(sid);
        if !s.is_empty() && env.lookup_visible(local, ceil, wk.char_of_nat).is_none() {
            return None;
        }
        let wrap_c = if env.lookup_visible(local, ceil, wk.string_of_list).is_some() {
            wk.string_of_list
        } else if matches!(
            env.lookup_visible(local, ceil, wk.string_mk)
                .map(|i| &i.kind),
            Some(DeclKind::Constructor { num_fields: 1, .. })
        ) {
            wk.string_mk
        } else {
            return None;
        };
        let l0 = intern_level_1(&mut self.subs, LEVEL_ZERO);
        let ch_ty = self.mk_const_head(wk.char_ty, EMPTY_LEVELS);
        let mut out = self.mk_neu(Head::Const(wk.list_nil, l0), &[ch_ty]);
        for ch in s.chars().rev() {
            let code = self.mk_nat_u64(ch as u64);
            let cv = self.mk_neu(Head::Const(wk.char_of_nat, EMPTY_LEVELS), &[code]);
            out = self.mk_neu(Head::Const(wk.list_cons, l0), &[ch_ty, cv, out]);
        }
        Some(self.mk_neu(Head::Const(wrap_c, EMPTY_LEVELS), &[out]))
    }

    pub(crate) fn check_nat_bin(
        &self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
        st: u32,
    ) -> Option<(NatOp, ValId, ValId)> {
        let op = env.nat_binop(cname)?;
        if (matches!(op, NatOp::Beq | NatOp::Ble) && !env.bool_verified)
            || !env.valid_nat_def(local, ceil, cname)
        {
            return None;
        }
        let [a0, a1] = [
            self.bank.spine_at(st as usize),
            self.bank.spine_at(st as usize + 1),
        ];
        for x in [a0, a1] {
            if matches!(self.bank.decode(x), Val::Neu(Head::Local(li), _, _) if self.bank.locals[li as usize].2 == NONE)
            {
                return None;
            }
        }
        Some((op, a0, a1))
    }

    #[inline(always)]
    pub(crate) fn store_eval(
        &mut self,
        (e, sub): (ExprId, LevelSubId),
        (h_key, ko): (u64, u64),
        (closed, no_local): (bool, bool),
        v: ValId,
    ) {
        if closed {
            if no_local && !is_open(v) {
                self.wm[1].insert_with_hash(h_key, pack_u64(e, sub), v);
            }
        } else if ko != u64::MAX {
            self.ec_open[1].insert_with_hash(h_key, ko, v);
        }
    }

    pub(crate) fn probe_open_infer(
        &mut self,
        (e, sub, raw_env, env): (ExprId, LevelSubId, ValEnvId, ValEnvId),
        h_raw: u64,
        only_ok: bool,
    ) -> Option<ValId> {
        let (ko_raw, ko_env) = (pack_open(e, sub, raw_env), pack_open(e, sub, env));
        let h_env = if env == raw_env { h_raw } else { mix64(ko_env) };
        if env != raw_env
            && ko_env != u64::MAX
            && let Some(cached) = self.ec_open[0].get_with_hash(h_env, ko_env)
            && ((cached & CHECKED_BIT) != 0 || only_ok)
        {
            if ko_raw != u64::MAX {
                self.ec_open[0].insert_with_hash(h_raw, ko_raw, cached);
            }
            return Some(cached & !CHECKED_BIT);
        }
        None
    }

    #[inline(always)]
    pub(crate) fn store_infer(
        &mut self,
        (e, sub, raw_env, env): (ExprId, LevelSubId, ValEnvId, ValEnvId),
        h_raw: u64,
        (closed, no_local): (bool, bool),
        enc: u32,
    ) {
        if closed {
            if no_local && !is_open(enc) {
                let kc = pack_u64(e, sub);
                let prev = self.wm[0].get_with_hash(h_raw, kc).copied().unwrap_or(0) & CHECKED_BIT;
                self.wm[0].insert_with_hash(h_raw, kc, enc | prev);
            }
            return;
        }
        let (ko_raw, ko_env) = (pack_open(e, sub, raw_env), pack_open(e, sub, env));
        let h_env = if env == raw_env { h_raw } else { mix64(ko_env) };
        let prev_o = if ko_env != u64::MAX {
            self.ec_open[0].get_with_hash(h_env, ko_env).unwrap_or(0) & CHECKED_BIT
        } else {
            0
        };
        let full = enc | prev_o;
        if ko_env != u64::MAX {
            self.ec_open[0].insert_with_hash(h_env, ko_env, full);
        }
        if env != raw_env && ko_raw != u64::MAX {
            self.ec_open[0].insert_with_hash(h_raw, ko_raw, full);
        }
    }

    pub(crate) fn prep_derive_ctors(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        (ind_name, rec_ls, slots_len): (NameId, LevelSliceId, usize),
        out: &mut [(NameId, usize); 8],
    ) -> Option<(LevelSliceId, usize)> {
        let ind_info = env.lookup_visible(local, ceil, ind_name)?;
        let DeclKind::Inductive { ref ctors, .. } = ind_info.kind else {
            return None;
        };
        if ctors.len() > 8 {
            return None;
        }
        let cls = strip_motive_level(&mut self.subs, rec_ls, ind_info.level_params.len())?;
        for (dst, &c) in out.iter_mut().zip(ctors) {
            let DeclKind::Constructor {
                num_params,
                num_fields,
                ..
            } = &env.lookup_visible(local, ceil, c)?.kind
            else {
                return None;
            };
            let n = (*num_params + *num_fields) as usize;
            if slots_len + n > 64 {
                return None;
            }
            *dst = (c, n);
        }
        Some((cls, ctors.len()))
    }

    pub(crate) fn step_dbranch(
        &mut self,
        env: &Environment,
        (start, blen): (u32, u16),
        w: ValId,
        slot_vals: &mut [ValId; 64],
    ) -> Option<u32> {
        let (wc, wls, wlen, pred_or_st) = match self.bank.decode(w) {
            Val::NatSmall(_) | Val::NatBig(_) if env.nat_verified => {
                match self.nat_pred_val(env, w) {
                    Some(pv) => (env.wk.nat_succ, EMPTY_LEVELS, 1u32, Ok(pv)),
                    None => (env.wk.nat_zero, EMPTY_LEVELS, 0, Ok(NONE)),
                }
            }
            Val::Neu(Head::Const(c, ls), bst, bl) => (c, ls, bl, Err(bst)),
            _ => return None,
        };
        let &(_, bls, nargs, slot0, next) = self.dbranches
            [start as usize..start as usize + blen as usize]
            .iter()
            .find(|b| b.0 == wc)?;
        if bls != wls || wlen != nargs as u32 {
            return None;
        }
        match pred_or_st {
            Ok(pv) if pv != NONE => slot_vals[slot0 as usize] = pv,
            Ok(_) => {}
            Err(bst) => slot_vals[slot0 as usize..slot0 as usize + wlen as usize]
                .copy_from_slice(self.bank.spine(bst, wlen)),
        }
        Some(next)
    }

    pub(crate) fn quote_atom(
        &self,
        exprs: &mut ExprBank,
        base_levels: &LevelBank,
        v: ValId,
        depth: u32,
        binds: &[(u32, u32)],
    ) -> Option<ExprId> {
        Some(match self.bank.decode(v) {
            Val::Sort(l) => exprs.mk_sort(&(base_levels, &self.level_scratch), l),
            Val::NatSmall(n) => exprs.intern_nat(NatLit::Small(n)),
            Val::NatBig(ni) => exprs.intern_nat(self.bank.nats[ni as usize].clone()),
            Val::Str(sid) => {
                let s = String::from(exprs.string(sid));
                exprs.intern_str(&s)
            }
            Val::Neu(Head::Const(cname, ls), _, 0) => exprs.mk_const(
                &(base_levels, &self.level_scratch),
                cname,
                level_slice(&self.subs, ls),
            ),
            Val::Neu(Head::Local(lidx), _, 0) => {
                let (uid, _, _) = self.bank.locals[lidx as usize];
                if (uid & FVAR_UID_BIT) != 0 {
                    exprs.mk_fvar(uid & !FVAR_UID_BIT)
                } else if let Some((_, lvl)) = binds.iter().rev().find(|p| p.0 == uid) {
                    exprs.mk_bvar(depth - 1 - *lvl)
                } else {
                    return None;
                }
            }
            _ => return None,
        })
    }
}

use crate::nbe::val::is_open;
