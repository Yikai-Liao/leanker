// SPDX-License-Identifier: BSD-2-Clause

//! Checker eval operations. Errors and resource limits retain the public checker contract.

use stria::mix64;

use crate::nbe::val::{
    Clo, DUMMY_VAL, EMPTY_VENV, Head, NONE, SORT1_VAL, VT_LAM, VT_PI, VT_STR, Val, ValEnvId, ValId,
    ValRaw, pack_open, pack_u64,
};
use crate::nbe::{EMPTY_LEVELS, ID_LEVEL_SUB, LevelSubId, level_slice};
use crate::syntax::NameId;
use crate::syntax::expr::{
    ExprEntry, ExprId, FLAG_HAS_FVAR, TAG_APP, TAG_BVAR, TAG_CONST, TAG_FVAR, TAG_LAM, TAG_LET,
    TAG_NAT, TAG_PI, TAG_PROJ, TAG_SORT, TAG_STR,
};
use crate::syntax::theory::DeclKind;

use crate::check::context::{R, TypeChecker, flow_inc, step_val, vtry};

impl<'env> TypeChecker<'env> {
    #[inline(always)]
    pub(crate) fn eval(&mut self, env: ValEnvId, sub: LevelSubId, e: ExprId) -> R<ValId> {
        let v = self.eval_raw(env, sub, e);
        self.ok_val(v)
    }

    #[inline(always)]
    pub(crate) fn eval_raw(&mut self, env: ValEnvId, sub: LevelSubId, e: ExprId) -> ValId {
        flow_inc!(self, EVAL_CALLS);
        let ent = self.entry(e);
        if (ent.w0 & 0xF) as u8 == TAG_BVAR {
            flow_inc!(self, EVAL_ATOM);
            return match self.s.bank.venv_get(env, ent.w1) {
                Some(v) => v,
                None => self.fail_val("loose bound variable in eval"),
            };
        }
        let tag = (ent.w0 & 0xF) as u8;
        if tag == TAG_SORT && (ent.w0 & 0x20) == 0 && ent.w1 <= 1 {
            flow_inc!(self, EVAL_ATOM);
            return if ent.w1 == 0 { DUMMY_VAL } else { SORT1_VAL };
        }
        if tag == TAG_CONST && ent.w3 == 0 {
            flow_inc!(self, EVAL_ATOM);
            return self.s.mono_const_head(ent.w1);
        }
        self.eval_cached(env, sub, e, ent)
    }

    #[inline(always)]
    pub(crate) fn app_env_matches(&mut self, saved: ValEnvId, env: ValEnvId, e: ExprId) -> bool {
        if saved == env {
            return true;
        }
        let mask = self.mask(e);
        let ok = self.s.env_projects(saved, env, mask) == Some(true);
        #[cfg(feature = "tc-stats")]
        {
            use crate::perf::flow_idx::*;
            let f = &mut self.counters.flow.0;
            f[ENV_AGREE_PROBES] += 1;
            if mask != 0 && mask != u64::MAX {
                f[ENV_WALK_BITS] += u64::from(mask.count_ones());
            }
            f[if ok { ENV_AGREE_OK } else { ENV_AGREE_FAIL }] += 1;
        }
        ok
    }

    pub(crate) fn eval_cached(
        &mut self,
        env: ValEnvId,
        mut sub: LevelSubId,
        e: ExprId,
        en: ExprEntry,
    ) -> ValId {
        let w0 = en.w0;
        if (w0 & 0x20) == 0 {
            sub = ID_LEVEL_SUB;
        }
        if (w0 & 0xFFFF_FF10) == 0 && e < self.durable_lim {
            let kc = pack_u64(e, sub);
            let hc = mix64(kc);
            if let Some(&v) = self.s.wm[1].get_with_hash(hc, kc) {
                flow_inc!(self, EVAL_CLOSED_HIT);
                return v;
            }
            flow_inc!(self, EVAL_CLOSED_MISS);
            return self.eval_miss(EMPTY_VENV, sub, e, hc, u64::MAX);
        }
        let tag = (w0 & 0xF) as u8;
        if en.w3 != 0 && ExprEntry::has_open_slot_tag(tag) && self.local_consts.is_none() {
            let idx = (en.w3 as usize) & crate::check::state::APP_MEMO_MASK;
            let slot = self.s.app_memo[idx];
            if slot.expr_id == e
                && slot.sub == sub
                && slot.val != NONE
                && self.app_env_matches(slot.val_env, env, e)
            {
                flow_inc!(
                    self,
                    slot.val_env == env,
                    EVAL_OPEN_EXACT_HIT,
                    EVAL_OPEN_PROJ_HIT
                );
                self.s.app_memo[idx].val_env = env;
                return slot.val;
            }
            #[cfg(feature = "tc-stats")]
            {
                use crate::perf::flow_idx::*;
                let k = if slot.expr_id == e && slot.sub == sub && slot.val != NONE {
                    EVAL_OPEN_MISS_ENV
                } else if slot.expr_id == 0 || (slot.expr_id == e && slot.sub == sub) {
                    EVAL_OPEN_MISS_EMPTY
                } else {
                    EVAL_OPEN_MISS_CONFLICT
                };
                self.counters.flow.0[k] += 1;
            }
            if tag == TAG_APP {
                return self.eval_open_app_miss(env, sub, e, en, idx);
            }
            return self.eval_open_binder_miss(env, sub, e, en, idx);
        }
        let ko = pack_open(e, sub, env);
        let ho = if ko != u64::MAX { mix64(ko) } else { 0 };
        if ko != u64::MAX
            && let Some(v) = self.s.ec_open[1].get_with_hash(ho, ko)
        {
            flow_inc!(self, EVAL_OTHER_OPEN_HIT);
            return v;
        }
        flow_inc!(self, EVAL_OTHER_OPEN_MISS);
        self.eval_miss(env, sub, e, ho, ko)
    }

    #[inline(always)]
    pub(crate) fn save_open_val(
        &mut self,
        idx: usize,
        e: ExprId,
        sub: LevelSubId,
        env: ValEnvId,
        v: ValId,
    ) {
        let slot = &mut self.s.app_memo[idx];
        if slot.expr_id == e && slot.sub == sub {
            (slot.val_env, slot.val) = (env, v);
        } else {
            *slot = crate::check::state::OpenAppSlot {
                expr_id: e,
                sub,
                val_env: env,
                val: v,
                ty_env: 0,
                ty_enc: NONE,
            };
        }
    }

    #[inline(always)]
    pub(crate) fn eval_app_core(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
    ) -> ValId {
        let fe = self.entry(ent.w1);
        if (fe.w0 & 0xF) as u8 != TAG_APP {
            let a0 = vtry!(self.eval_raw(env, sub, ent.w2));
            return self.eval_app_head_raw(env, sub, ent.w1, fe, &[a0]);
        }
        let ffe = self.entry(fe.w1);
        if (ffe.w0 & 0xF) as u8 != TAG_APP {
            let a0 = vtry!(self.eval_raw(env, sub, fe.w2));
            let a1 = vtry!(self.eval_raw(env, sub, ent.w2));
            return self.eval_app_head_raw(env, sub, fe.w1, ffe, &[a0, a1]);
        }
        let mut raw16 = [0u32; 16];
        let (cur, n, more) = self
            .exprs
            .collect_app_slice(self.base_entries, e, &mut raw16);
        if !more {
            let mut vs = [0u32; 16];
            for (dst, &a) in vs[..n].iter_mut().zip(raw16[..n].iter().rev()) {
                *dst = vtry!(self.eval_raw(env, sub, a));
            }
            let ce = self.entry(cur);
            self.eval_app_head_raw(env, sub, cur, ce, &vs[..n])
        } else {
            let (cw, rev) = self.exprs.collect_apps_wide(self.base_entries, e);
            let mut vs = Vec::with_capacity(rev.len());
            for &a in rev.iter().rev() {
                vs.push(vtry!(self.eval_raw(env, sub, a)));
            }
            let ce = self.entry(cw);
            self.eval_app_head_raw(env, sub, cw, ce, &vs)
        }
    }

    #[inline(always)]
    pub(crate) fn eval_binder_core(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
        has_fv: bool,
    ) -> ValId {
        let Some(env1) = self.s.trim_env(env, ent.w0, self.mask(e)) else {
            return self.fail_val("loose bvar in closure");
        };
        let clo = Clo::from_binder(env1, sub, ent.w2, ent.w0, false);
        if (ent.w0 & 0xF) as u8 == TAG_LAM {
            self.s
                .hc_intern(ValRaw::binder(VT_LAM, ent.w1, clo), is_open(env1) || has_fv)
        } else {
            let dom = vtry!(self.eval_raw(env1, sub, ent.w1));
            self.s.hc_intern(
                ValRaw::binder(VT_PI, dom, clo),
                is_open(dom | env1) || has_fv,
            )
        }
    }

    #[inline(never)]
    pub(crate) fn eval_open_app_miss(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
        idx: usize,
    ) -> ValId {
        step_val!(self, |tc| tc.eval_open_app_miss(env, sub, e, ent, idx));
        let v = vtry!(self.eval_app_core(env, sub, e, ent));
        self.save_open_val(idx, e, sub, env, v);
        v
    }

    #[inline(never)]
    pub(crate) fn eval_open_binder_miss(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
        idx: usize,
    ) -> ValId {
        step_val!(self, |tc| tc.eval_open_binder_miss(env, sub, e, ent, idx));
        let has_fv = ((ent.w0 >> 4) & (FLAG_HAS_FVAR as u32)) != 0 || e >= self.durable_lim;
        let v = vtry!(self.eval_binder_core(env, sub, e, ent, has_fv));
        self.save_open_val(idx, e, sub, env, v);
        v
    }

    #[inline(always)]
    pub(crate) fn eval_app_head_raw(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        cur: ExprId,
        ce: ExprEntry,
        vs: &[ValId],
    ) -> ValId {
        if (ce.w0 & 0xF) as u8 == TAG_CONST {
            let ls = self
                .s
                .const_lslice(&self.exprs, &self.env.levels, sub, cur, ce);
            if vs.is_empty() {
                self.s.mk_const_head(ce.w1, ls)
            } else {
                self.s.mk_neu_core(Head::Const(ce.w1, ls), false, 0, 0, vs)
            }
        } else {
            let fv = vtry!(self.eval_raw(env, sub, cur));
            self.apply_raw(fv, vs)
        }
    }

    #[inline(never)]
    pub(crate) fn eval_miss(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        e: ExprId,
        h_key: u64,
        ko: u64,
    ) -> ValId {
        step_val!(self, |tc| tc.eval_miss(env, sub, e, h_key, ko));
        let ent = self.entry(e);
        let ovl = e >= self.durable_lim;
        let (closed, tag) = ((ent.w0 & 0xFFFF_FF10) == 0 && !ovl, (ent.w0 & 0xF) as u8);
        let has_fv = ((ent.w0 >> 4) & (FLAG_HAS_FVAR as u32)) != 0 || ovl;
        let v = match tag {
            TAG_FVAR => return self.fvar_val(ent.w1).unwrap_or(NONE),
            TAG_SORT => {
                let l = self.apply_sub(sub, ent.w1);
                self.s.mk_sort(l)
            }
            TAG_CONST => {
                let ls = self
                    .s
                    .const_lslice(&self.exprs, &self.env.levels, sub, e, ent);
                self.s.mk_const_head(ent.w1, ls)
            }
            TAG_NAT => self.s.mk_nat(self.exprs.nat(ent.w1).clone()),
            TAG_STR => self
                .s
                .hc_intern(ValRaw([((ent.w1 as u64) << 32) | VT_STR, 0]), ovl),
            TAG_APP => vtry!(self.eval_app_core(env, sub, e, ent)),
            TAG_LAM | TAG_PI => vtry!(self.eval_binder_core(env, sub, e, ent, has_fv)),
            TAG_LET => {
                self.counters.zeta_steps += 1;
                let val_v = vtry!(self.eval_raw(env, sub, ent.w2));
                let env1 = self.s.push_env(env, val_v);
                vtry!(self.eval_raw(env1, sub, ent.w3))
            }
            TAG_PROJ => {
                let sv = vtry!(self.eval_raw(env, sub, ent.w3));
                self.mk_proj(ent.w1, ent.w2, sv)
            }
            _ => unreachable!(),
        };
        self.s.store_eval(
            (e, sub),
            (h_key, ko),
            (closed, self.local_consts.is_none()),
            v,
        );
        v
    }

    pub(crate) fn build_spine_venv(&mut self, st: u32, len: u32) -> ValEnvId {
        match len {
            0 => EMPTY_VENV,
            1 => {
                let a0 = self.s.bank.spine_at(st as usize);
                self.s.push_env(EMPTY_VENV, a0)
            }
            2 => {
                let a0 = self.s.bank.spine_at(st as usize);
                let a1 = self.s.bank.spine_at(st as usize + 1);
                let e0 = self.s.push_env(EMPTY_VENV, a0);
                self.s.push_env(e0, a1)
            }
            _ => {
                let n = len as usize;
                let mut rev = [DUMMY_VAL; 32];
                let mut open = false;
                for (k, dst) in rev[..n].iter_mut().enumerate() {
                    let ak = self.s.bank.spine_at(st as usize + (n - 1 - k));
                    *dst = ak;
                    if is_open(ak) {
                        open = true;
                    }
                }
                self.s.mk_frame_in(&rev[..n], open)
            }
        }
    }

    pub(crate) fn try_bvar_proj_chain(
        &mut self,
        st: u32,
        len: u32,
        root_e: ExprId,
    ) -> Option<ValId> {
        let mut stack = [(0u32, 0u32); 8];
        let mut depth = 0usize;
        let mut cur = root_e;
        while depth < 8 {
            let ce = self.entry(cur);
            if (ce.w0 & 0xF) as u8 == TAG_PROJ {
                stack[depth] = (ce.w1, ce.w2);
                depth += 1;
                cur = ce.w3;
            } else {
                break;
            }
        }
        let ce = self.entry(cur);
        if (ce.w0 & 0xF) as u8 != TAG_BVAR || ce.w1 >= len {
            return None;
        }
        let mut v = self.s.bank.spine_at((st + len - 1 - ce.w1) as usize);
        for &(ps, pidx) in stack[..depth].iter().rev() {
            v = self.mk_proj(ps, pidx, v);
        }
        Some(v)
    }

    pub(crate) fn try_proj_through_def(
        &mut self,
        sname: NameId,
        idx: u32,
        mut sv: ValId,
    ) -> Option<ValId> {
        if self.deriving || self.local_consts.is_some() || self.stack_low() {
            return None;
        }
        for _ in 0..16 {
            let m = self.s.bank.memo(sv);
            let t = if m.whnf != NONE {
                m.whnf
            } else if m.whnf_core != NONE {
                m.whnf_core
            } else {
                sv
            };
            let Val::Neu(Head::Const(cname, ls), st, len) = self.s.bank.decode(t) else {
                return None;
            };
            let info = self.lookup_const(cname)?;
            if let DeclKind::Constructor {
                induct, num_params, ..
            } = info.kind
            {
                if induct == sname {
                    let pos = num_params.saturating_add(idx);
                    if pos < len {
                        self.counters.proj_steps += 1;
                        return Some(self.s.bank.spine_at((st + pos) as usize));
                    }
                }
                return None;
            }
            let plans = self.env.sealed_plans.as_ref()?;
            let plan = *plans.def_projs.get(info.order_id as usize)?;
            if plan.fields_start == u32::MAX
                || u32::from(plan.arity) != len
                || level_slice(&self.s.subs, ls).len() != info.level_params.len()
            {
                return None;
            }
            if plan.num_fields == 0 {
                let inner_e = plan.fields_start;
                let inner_v = if let Some(v) = self.try_bvar_proj_chain(st, len, inner_e) {
                    v
                } else {
                    let arg_env = self.build_spine_venv(st, len);
                    let sub = if ls == EMPTY_LEVELS {
                        ID_LEVEL_SUB
                    } else {
                        self.mk_sub(&info.level_params, ls)
                    };
                    let v = self.eval_raw(arg_env, sub, inner_e);
                    if v == NONE {
                        return None;
                    }
                    v
                };
                sv = self.mk_proj(plan.struct_name, u32::from(plan.proj_idx), inner_v);
                continue;
            }
            if plan.struct_name != sname || idx >= u32::from(plan.num_fields) {
                return None;
            }
            let field_e = plans.def_proj_fields[(plan.fields_start + idx) as usize];
            if let Some(v) = self.try_bvar_proj_chain(st, len, field_e) {
                self.counters.proj_steps += 1;
                return Some(v);
            }
            let arg_env = self.build_spine_venv(st, len);
            let sub = if ls == EMPTY_LEVELS {
                ID_LEVEL_SUB
            } else {
                self.mk_sub(&info.level_params, ls)
            };
            let out = self.eval_raw(arg_env, sub, field_e);
            return if out != NONE {
                self.counters.proj_steps += 1;
                Some(out)
            } else {
                None
            };
        }
        None
    }
    pub(crate) fn mk_proj(&mut self, sname: NameId, idx: u32, sv: ValId) -> ValId {
        if let Some(v) = self.try_proj_through_def(sname, idx, sv) {
            return v;
        }
        self.s.mk_proj_val(
            self.env,
            self.local_consts,
            self.order_ceiling,
            (sname, idx, sv),
            &mut self.counters.proj_steps,
        )
    }
}

use crate::nbe::val::is_open;
