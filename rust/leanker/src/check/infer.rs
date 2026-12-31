// SPDX-License-Identifier: BSD-2-Clause

//! Checker infer operations. Errors and resource limits retain the public checker contract.

use stria::{hash_u32x2, mix64};

use crate::nbe::val::{
    CHECKED_BIT, Clo, DUMMY_VAL, EMPTY_VENV, Head, NONE, SORT1_VAL, VT_PI, ValEnvId, ValId, ValRaw,
    pack_open, pack_u64,
};
use crate::nbe::{ID_LEVEL_SUB, LevelSubId};
use crate::syntax::expr::{
    ExprEntry, ExprId, FLAG_HAS_FVAR, TAG_APP, TAG_BVAR, TAG_CONST, TAG_FVAR, TAG_LAM, TAG_LET,
    TAG_NAT, TAG_PI, TAG_PROJ, TAG_SORT, TAG_STR,
};
use crate::syntax::{intern_level_imax, intern_level_succ};

use crate::check::context::{Mode, R, Subst, TypeChecker, flow_inc, step_val, vtry};

impl<'env> TypeChecker<'env> {
    #[inline(always)]
    pub(crate) fn infer(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
    ) -> R<ValId> {
        let v = self.infer_raw(env, sub, e, mode);
        self.ok_val(v)
    }

    #[inline(always)]
    pub(crate) fn infer_raw(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
    ) -> ValId {
        self.counters.infer_calls += 1;
        let ent = self.entry(e);
        let tag = (ent.w0 & 0xF) as u8;
        if tag == TAG_BVAR {
            flow_inc!(self, INFER_ATOM);
            let Some(v) = self.s.bank.venv_get(env, ent.w1) else {
                return self.fail_val("loose bvar in infer_type");
            };
            return match self.s.bank.bare_local_ty(v) {
                Some(ty) => ty,
                None => self.type_of_val(v).unwrap_or(NONE),
            };
        }
        if tag == TAG_SORT && (ent.w0 & 0x20) == 0 && ent.w1 == 0 {
            flow_inc!(self, INFER_ATOM);
            return SORT1_VAL;
        }
        let is_mono_c = tag == TAG_CONST && ent.w3 == 0;
        if is_mono_c
            && self.local_consts.is_none()
            && let Some(ty) = self.s.try_mono_const_ty(ent.w1)
        {
            flow_inc!(self, INFER_MONO_CONST_HIT);
            self.counters.infer_cache_hits += 1;
            return ty;
        }
        self.infer_cached(env, sub, e, ent, mode)
    }

    #[inline(always)]
    pub(crate) fn ty_mode_ok(ty_enc: u32, mode: Mode) -> bool {
        if (ty_enc & CHECKED_BIT) != 0 {
            return true;
        }
        mode == Mode::Only
    }

    pub(crate) fn infer_cached(
        &mut self,
        env: ValEnvId,
        mut sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
        mode: Mode,
    ) -> ValId {
        let w0 = ent.w0;
        if (w0 & 0x20) == 0 {
            sub = ID_LEVEL_SUB;
        }
        if (w0 & 0xFFFF_FF10) == 0 && e < self.durable_lim {
            let kc = pack_u64(e, sub);
            let hc = mix64(kc);
            let cached = self.s.wm[0].get_with_hash(hc, kc).copied().unwrap_or(NONE);
            if cached != NONE && Self::ty_mode_ok(cached, mode) {
                flow_inc!(self, INFER_CLOSED_HIT);
                self.counters.infer_cache_hits += 1;
                return cached & !CHECKED_BIT;
            }
            flow_inc!(self, INFER_CLOSED_MISS);
            return self.infer_slow(EMPTY_VENV, sub, e, mode, hc, true);
        }
        let tag = (w0 & 0xF) as u8;
        if ent.w3 != 0 && ExprEntry::has_open_slot_tag(tag) && self.local_consts.is_none() {
            let idx = (ent.w3 as usize) & crate::check::state::APP_MEMO_MASK;
            let slot = self.s.app_memo[idx];
            if slot.expr_id == e
                && slot.sub == sub
                && slot.ty_enc != NONE
                && Self::ty_mode_ok(slot.ty_enc, mode)
                && self.app_env_matches(slot.ty_env, env, e)
            {
                flow_inc!(
                    self,
                    slot.ty_env == env,
                    INFER_OPEN_EXACT_HIT,
                    INFER_OPEN_PROJ_HIT
                );
                self.s.app_memo[idx].ty_env = env;
                self.counters.infer_cache_hits += 1;
                return slot.ty_enc & !CHECKED_BIT;
            }
            flow_inc!(self, INFER_OPEN_MISS);
            if tag == TAG_APP {
                return self.infer_open_app_miss(env, sub, e, mode, idx);
            }
            return self.infer_open_binder_miss(env, sub, e, mode, idx);
        }
        let ko = pack_open(e, sub, env);
        let ho = if ko != u64::MAX { mix64(ko) } else { 0 };
        if ko != u64::MAX
            && let Some(cached) = self.s.ec_open[0].get_with_hash(ho, ko)
            && Self::ty_mode_ok(cached, mode)
        {
            flow_inc!(self, INFER_OTHER_OPEN_HIT);
            self.counters.infer_cache_hits += 1;
            return cached & !CHECKED_BIT;
        }
        flow_inc!(self, INFER_OTHER_OPEN_MISS);
        self.infer_slow(env, sub, e, mode, ho, false)
    }

    #[inline(always)]
    pub(crate) fn save_open_ty_slot(
        &mut self,
        idx: usize,
        e: ExprId,
        sub: LevelSubId,
        env: ValEnvId,
        mode: Mode,
        ty: ValId,
    ) {
        let enc = ty | if mode == Mode::Check { CHECKED_BIT } else { 0 };
        let slot = &mut self.s.app_memo[idx];
        if slot.expr_id == e && slot.sub == sub {
            let prev_chk = if slot.ty_enc != NONE && slot.ty_env == env {
                slot.ty_enc & CHECKED_BIT
            } else {
                0
            };
            (slot.ty_env, slot.ty_enc) = (env, enc | prev_chk);
        } else {
            *slot = crate::check::state::OpenAppSlot {
                expr_id: e,
                sub,
                val_env: 0,
                val: NONE,
                ty_env: env,
                ty_enc: enc,
            };
        }
    }

    #[inline(always)]
    pub(crate) fn infer_app_core(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
    ) -> ValId {
        let mut raw16 = [0u32; 16];
        let (cur, n, more) = self
            .exprs
            .collect_app_slice(self.base_entries, e, &mut raw16);
        if !more {
            self.infer_spine(env, sub, cur, &raw16[..n], mode)
        } else {
            let (cw, ov) = self.exprs.collect_apps_wide(self.base_entries, e);
            self.infer_spine(env, sub, cw, &ov, mode)
        }
    }

    #[inline(never)]
    pub(crate) fn infer_open_binder_miss(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
        idx: usize,
    ) -> ValId {
        let ty = vtry!(self.infer_slow(env, sub, e, mode, u64::MAX, false));
        self.save_open_ty_slot(idx, e, sub, env, mode, ty);
        ty
    }

    #[inline(never)]
    pub(crate) fn infer_open_app_miss(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
        idx: usize,
    ) -> ValId {
        step_val!(self, |tc| tc.infer_open_app_miss(env, sub, e, mode, idx));
        let ty = vtry!(self.infer_app_core(env, sub, e, mode));
        self.save_open_ty_slot(idx, e, sub, env, mode, ty);
        ty
    }

    #[inline(never)]
    pub(crate) fn infer_slow(
        &mut self,
        raw_env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
        h_in: u64,
        closed: bool,
    ) -> ValId {
        step_val!(self, |tc| tc
            .infer_slow(raw_env, sub, e, mode, h_in, closed));
        let ent = self.entry(e);
        let tag = (ent.w0 & 0xF) as u8;
        if tag == TAG_FVAR {
            let v = vtry!(self.fvar_val(ent.w1).unwrap_or(NONE));
            return self.s.bank.locals[(self.s.bank.raw(v).0[0] >> 32) as usize].1;
        }
        let env = if !closed && matches!(tag, TAG_LAM | TAG_PI | TAG_LET) {
            let Some(id) = self.s.trim_env(raw_env, ent.w0, self.mask(e)) else {
                return self.fail_val("loose bvar in closure");
            };
            id
        } else {
            raw_env
        };
        if !closed
            && h_in != u64::MAX
            && let Some(hit) =
                self.s
                    .probe_open_infer((e, sub, raw_env, env), h_in, mode == Mode::Only)
        {
            self.counters.infer_cache_hits += 1;
            return hit;
        }
        let has_fv = ((ent.w0 >> 4) & (FLAG_HAS_FVAR as u32)) != 0 || e >= self.durable_lim;
        let ty = match tag {
            TAG_SORT => {
                let l = self.apply_sub(sub, ent.w1);
                let su = intern_level_succ(&mut self.levels_mut(), l);
                self.s.mk_sort(su)
            }
            TAG_CONST => {
                let ls = self
                    .s
                    .const_lslice(&self.exprs, &self.env.levels, sub, e, ent);
                vtry!(self.infer_const(ent.w1, ls).unwrap_or(NONE))
            }
            TAG_NAT => vtry!(
                self.literal_type_val(self.env.wk.nat, "Nat not in environment")
                    .unwrap_or(NONE)
            ),
            TAG_STR => vtry!(
                self.literal_type_val(self.env.wk.string_ty, "String not in environment")
                    .unwrap_or(NONE)
            ),
            TAG_APP => vtry!(self.infer_app_core(env, sub, e, mode)),
            TAG_LAM => {
                let dom = if mode == Mode::Check {
                    vtry!(self.eval_checked_dom_raw(env, sub, ent.w1))
                } else {
                    vtry!(self.eval_raw(env, sub, ent.w1))
                };
                let mut bt_pair = None;
                if mode == Mode::Check {
                    let saved = self.binder_depth;
                    let x = self.binder_local(dom);
                    let e1 = self.s.push_env(env, x);
                    let bt = self.infer_raw(e1, sub, ent.w2, Mode::Check);
                    self.binder_depth = saved;
                    if bt == NONE {
                        return NONE;
                    }
                    bt_pair = Some((x, bt));
                }
                let mut clo = Clo::from_binder(env, sub, ent.w2, ent.w0, true);
                if let Some((_, bt)) = bt_pair
                    && !self.deriving
                    && !is_open(bt)
                {
                    clo.uses_b0 = false;
                }
                let p_val = self.s.hc_intern(
                    ValRaw::binder(VT_PI, dom, clo),
                    is_open(dom | env) || has_fv,
                );
                if let Some((x, bt)) = bt_pair
                    && !self.deriving
                {
                    if !clo.uses_b0 {
                        self.s.bank.set_whnf_core(p_val, bt);
                    } else {
                        self.s.put_inst_pi(hash_u32x2(p_val, x), p_val, x, bt);
                    }
                }
                p_val
            }
            TAG_PI => {
                let s1_v = vtry!(self.infer_raw(env, sub, ent.w1, mode));
                let Ok(s1) = self.ensure_sort_val(s1_v) else {
                    return NONE;
                };
                let dom = vtry!(self.eval_raw(env, sub, ent.w1));
                let saved = self.binder_depth;
                let x = self.binder_local(dom);
                let e1 = self.s.push_env(env, x);
                let s2_v = self.infer_raw(e1, sub, ent.w2, mode);
                self.binder_depth = saved;
                if s2_v == NONE {
                    return NONE;
                }
                let Ok(s2) = self.ensure_sort_val(s2_v) else {
                    return NONE;
                };
                let im = intern_level_imax(&mut self.levels_mut(), s1, s2);
                self.s.mk_sort(im)
            }
            TAG_LET => {
                let mut tv = DUMMY_VAL;
                if mode == Mode::Check {
                    tv = vtry!(self.eval_checked_dom_raw(env, sub, ent.w1));
                    if !self.check_arg(env, sub, ent.w2, tv, "let value type mismatch") {
                        return NONE;
                    }
                }
                let v = vtry!(self.eval_raw(env, sub, ent.w2));
                let te = self.entry(ent.w1);
                if mode == Mode::Check
                    && (te.w0 & 0xF) as u8 == TAG_CONST
                    && te.w1 == self.env.wk.nat
                    && te.w3 == 0
                {
                    let uid = self.s.next_local_uid;
                    self.s.next_local_uid += 1;
                    let x = self.s.mk_local_raw(uid, tv, v);
                    let env1 = self.s.push_env(env, x);
                    let bt = vtry!(self.infer_raw(env1, sub, ent.w3, Mode::Check));
                    vtry!(self.run_zeta(Subst::One(uid, v), bt).unwrap_or(NONE))
                } else {
                    let env1 = self.s.push_env(env, v);
                    vtry!(self.infer_raw(env1, sub, ent.w3, mode))
                }
            }
            TAG_PROJ => {
                let known_ty = if mode == Mode::Check {
                    let t = self.infer_raw(env, sub, ent.w3, Mode::Check);
                    if t == NONE {
                        return NONE;
                    }
                    Some(t)
                } else {
                    None
                };
                let sv = vtry!(self.eval_raw(env, sub, ent.w3));
                let p_neu = self.s.mk_neu(Head::Proj(ent.w1, ent.w2, sv), &[]);
                let m_ty = self.s.bank.memo(p_neu).ty;
                if m_ty != NONE && ((m_ty & CHECKED_BIT) != 0 || mode == Mode::Only) {
                    m_ty & !CHECKED_BIT
                } else {
                    let pt = vtry!(
                        self.proj_type_val(ent.w1, ent.w2, sv, known_ty, mode == Mode::Check)
                            .unwrap_or(NONE)
                    );
                    self.s.bank.set_ty_checked(p_neu, pt, mode == Mode::Check);
                    pt
                }
            }
            _ => unreachable!(),
        };
        let enc = ty | if mode == Mode::Check { CHECKED_BIT } else { 0 };
        if closed || h_in != u64::MAX {
            self.s.store_infer(
                (e, sub, raw_env, env),
                h_in,
                (closed, self.local_consts.is_none()),
                enc,
            );
        }
        ty
    }
}

use crate::nbe::val::is_open;
