// SPDX-License-Identifier: BSD-2-Clause

//! Checker admission operations. Errors and resource limits retain the public checker contract.

use stria::mix64;

use crate::check::induct::{derr, has_dup_names};
use crate::nbe::val::{
    CHECKED_BIT, DUMMY_VAL, EMPTY_VENV, NONE, SORT1_VAL, VT_SORT, Val, ValEnvId, ValId, pack_open,
    pack_u64,
};
use crate::nbe::{ID_LEVEL_SUB, LevelSubId};
use crate::syntax::expr::{BinderInfo, ExprBank};
use crate::syntax::expr::{ExprEntry, ExprId, TAG_APP, TAG_BVAR, TAG_LAM, TAG_PI, TAG_SORT};
use crate::syntax::theory::{ConstantInfo, DeclKind, Environment, KernelError, QuotKind, Safety};
use crate::syntax::{
    LEVEL_ZERO, LevelId, NameId, format_name, intern_dotted_name, intern_level_imax,
    intern_level_param, level_is_zero,
};

use crate::check::context::{Mode, R, TypeChecker};

impl<'env> TypeChecker<'env> {
    /// Verifies a declaration signature and body using typed definitional equality.
    pub fn check_decl_body(
        &mut self,
        ty: ExprId,
        value: ExprId,
        require_prop_ty: bool,
    ) -> Result<(), KernelError> {
        let r = (|| {
            let s = self.check_telescope(ty)?;
            let ok =
                !require_prop_ty || level_is_zero(&self.env.levels, &mut self.s.level_scratch, s);
            self.req(ok, "theorem proposition type must inhabit Prop (Sort 0)")?;
            self.check_value(value, ty)
        })();
        self.export(r)
    }

    pub(crate) fn check_telescope(&mut self, ty: ExprId) -> R<LevelId> {
        let ent = self.entry(ty);
        if (ent.w0 & 0xFFFF_FF10) != 0
            || ty >= self.durable_lim
            || (ent.w0 & 0xF) as u8 != TAG_PI
            || self.s.wm[0]
                .get_with_hash(
                    mix64(pack_u64(ty, ID_LEVEL_SUB)),
                    pack_u64(ty, ID_LEVEL_SUB),
                )
                .is_some_and(|&v| (v & CHECKED_BIT) != 0)
        {
            return self.ensure_sort_at(EMPTY_VENV, ID_LEVEL_SUB, ty);
        }
        self.with_depth(|tc| {
            let (mut env, mut cur, mut s_inline, mut n) = (EMPTY_VENV, ty, [0u32; 32], 0usize);
            let mut s_rest = Vec::new();
            while (tc.entry(cur).w0 & 0xF) as u8 == TAG_PI {
                let ce = tc.entry(cur);
                tc.tick()?;
                let s = tc.ensure_sort_at(env, ID_LEVEL_SUB, ce.w1)?;
                if n < 32 {
                    s_inline[n] = s;
                } else {
                    s_rest.push(s);
                }
                n += 1;
                let dom = tc.eval(env, ID_LEVEL_SUB, ce.w1)?;
                let x = tc.binder_local(dom);
                (env, cur) = (tc.s.push_env(env, x), ce.w2);
            }
            let mut l = tc.ensure_sort_at(env, ID_LEVEL_SUB, cur)?;
            for &s1 in s_rest
                .iter()
                .rev()
                .chain(s_inline[..n.min(32)].iter().rev())
            {
                l = intern_level_imax(&mut tc.levels_mut(), s1, l);
            }
            if tc.local_consts.is_none() && ty < tc.durable_lim {
                let (kc, sv) = (pack_u64(ty, ID_LEVEL_SUB), tc.s.mk_sort(l) | CHECKED_BIT);
                tc.s.wm[0].insert_with_hash(mix64(kc), kc, sv);
            }
            Ok(l)
        })
    }

    pub(crate) fn check_value(&mut self, mut v: ExprId, mut ty: ExprId) -> R<()> {
        self.with_depth(|tc| {
            let (mut env, mut doms) = (EMPTY_VENV, Vec::new());
            loop {
                let (ve, te) = (tc.entry(v), tc.entry(ty));
                if (ve.w0 & 0xF) as u8 != TAG_LAM || (te.w0 & 0xF) as u8 != TAG_PI {
                    break;
                }
                let dom = tc.eval(env, ID_LEVEL_SUB, ve.w1)?;
                if ve.w1 != te.w1 && !tc.exprs.struct_eq(ve.w1, te.w1) {
                    tc.ensure_sort_at(env, ID_LEVEL_SUB, ve.w1)?;
                    doms.push((dom, env, te.w1));
                }
                let x = tc.binder_local(dom);
                (env, v, ty) = (tc.s.push_env(env, x), ve.w2, te.w2);
            }
            for (dom, d_env, pi_dom) in doms {
                let want = tc.eval(d_env, ID_LEVEL_SUB, pi_dom)?;
                let eq = dom == want || tc.def_eq_val(dom, want, true)?;
                tc.req(
                    eq,
                    "definition/theorem binder domain does not match declared signature",
                )?;
            }
            let want = tc.eval(env, ID_LEVEL_SUB, ty)?;
            let ok = tc.check_term(env, ID_LEVEL_SUB, v, want)?;
            tc.req(
                ok,
                "definition/theorem body type does not match declared signature",
            )
        })
    }

    /// Infers `ty_e` has type `Sort(u)` and returns `u`.
    pub fn ensure_type_sort(&mut self, ty_e: ExprId) -> Result<LevelId, KernelError> {
        let r = self.ensure_sort_at(EMPTY_VENV, ID_LEVEL_SUB, ty_e);
        self.export(r)
    }

    pub(crate) fn infer_sort_unchecked(&mut self, ty_e: ExprId) -> Result<LevelId, KernelError> {
        let r = self
            .infer(EMPTY_VENV, ID_LEVEL_SUB, ty_e, Mode::Only)
            .and_then(|s| self.ensure_sort_val(s));
        self.export(r)
    }

    pub(crate) fn mark_tainted(&mut self) {
        self.s.tainted = true;
    }
    pub(crate) fn ensure_sort_at(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        ty_e: ExprId,
    ) -> R<LevelId> {
        let s = self.infer(env, sub, ty_e, Mode::Check)?;
        self.ensure_sort_val(s)
    }

    pub(crate) fn eval_checked_dom_raw(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        dom_e: ExprId,
    ) -> ValId {
        let ent = self.entry(dom_e);
        let tag = (ent.w0 & 0xF) as u8;
        if tag == TAG_BVAR {
            let Some(v) = self.s.bank.venv_get(env, ent.w1) else {
                return self.fail_val("loose bvar in infer_type");
            };
            if let Some(ty) = self.s.bank.bare_local_ty(v)
                && (self.s.bank.raw(ty).0[0] & 7) == VT_SORT
            {
                return v;
            }
            let Ok(ty) = self.type_of_val(v) else {
                return NONE;
            };
            if self.ensure_sort_val(ty).is_err() {
                return NONE;
            }
            return v;
        }
        if tag == TAG_SORT {
            if (ent.w0 & 0x20) == 0 && ent.w1 <= 1 {
                return if ent.w1 == 0 { DUMMY_VAL } else { SORT1_VAL };
            }
            let l = self.apply_sub(sub, ent.w1);
            return self.s.mk_sort(l);
        }
        let eff_sub = if (ent.w0 & 0x20) == 0 {
            ID_LEVEL_SUB
        } else {
            sub
        };
        if (ent.w0 & 0xFFFF_FF10) == 0 && dom_e < self.durable_lim {
            let kc = pack_u64(dom_e, eff_sub);
            let hc = mix64(kc);
            let cached_ty = self.s.wm[0].get_with_hash(hc, kc).copied().unwrap_or(NONE);
            if cached_ty != NONE
                && (cached_ty & CHECKED_BIT) != 0
                && (self.s.bank.raw(cached_ty & !CHECKED_BIT).0[0] & 7) == VT_SORT
            {
                self.counters.infer_cache_hits += 1;
                if let Some(&ev) = self.s.wm[1].get_with_hash(hc, kc) {
                    return ev;
                }
                return self.eval_miss(EMPTY_VENV, eff_sub, dom_e, hc, u64::MAX);
            }
        } else if ent.w3 != 0 && ExprEntry::has_open_slot_tag(tag) && self.local_consts.is_none() {
            let idx = (ent.w3 as usize) & crate::check::state::APP_MEMO_MASK;
            let slot = self.s.app_memo[idx];
            if slot.expr_id == dom_e
                && slot.sub == eff_sub
                && slot.ty_enc != NONE
                && (slot.ty_enc & CHECKED_BIT) != 0
                && (self.s.bank.raw(slot.ty_enc & !CHECKED_BIT).0[0] & 7) == VT_SORT
                && self.app_env_matches(slot.ty_env, env, dom_e)
            {
                self.s.app_memo[idx].ty_env = env;
                self.counters.infer_cache_hits += 1;
                if slot.val != NONE && self.app_env_matches(slot.val_env, env, dom_e) {
                    self.s.app_memo[idx].val_env = env;
                    return slot.val;
                }
                if tag == TAG_APP {
                    return self.eval_open_app_miss(env, eff_sub, dom_e, ent, idx);
                }
                return self.eval_open_binder_miss(env, eff_sub, dom_e, ent, idx);
            }
        } else {
            let ko = pack_open(dom_e, eff_sub, env);
            if ko != u64::MAX {
                let ho = mix64(ko);
                if let Some(cached_ty) = self.s.ec_open[0].get_with_hash(ho, ko)
                    && (cached_ty & CHECKED_BIT) != 0
                    && (self.s.bank.raw(cached_ty & !CHECKED_BIT).0[0] & 7) == VT_SORT
                {
                    self.counters.infer_cache_hits += 1;
                    if let Some(ev) = self.s.ec_open[1].get_with_hash(ho, ko) {
                        return ev;
                    }
                    return self.eval_miss(env, eff_sub, dom_e, ho, ko);
                }
            }
        }
        if self.ensure_sort_at(env, sub, dom_e).is_err() {
            return NONE;
        }
        self.eval_raw(env, sub, dom_e)
    }

    pub(crate) fn ensure_sort_val(&mut self, t: ValId) -> R<LevelId> {
        if let Val::Sort(l) = self.s.bank.decode(t) {
            return Ok(l);
        }
        let w = self.whnf_val(t)?;
        match self.s.bank.decode(w) {
            Val::Sort(l) => Ok(l),
            _ => self.fail("type expected (Sort)"),
        }
    }

    pub(crate) fn is_prop_val(&mut self, ty_v: ValId) -> R<bool> {
        let s = self.type_of_val(ty_v)?;
        let sw = self.whnf_val(s)?;
        Ok(
            matches!(self.s.bank.decode(sw), Val::Sort(l) if level_is_zero(&self.env.levels, &mut self.s.level_scratch, l)),
        )
    }
}

/// Verifies and admits one of Lean 4's four quotient primitives (`type`, `ctor`, `lift`, `ind`).
pub fn check_and_add_quot(
    env: &mut Environment,
    name: NameId,
    lparams: Vec<NameId>,
    ty: ExprId,
    kind_str: &str,
) -> Result<(), KernelError> {
    let dname = format_name(&env.names, name);
    if has_dup_names(&lparams) {
        return Err(derr(&dname, "duplicate universe parameters in quot"));
    }
    env.check_expr_wf(ty, &lparams, Safety::Safe)
        .map_err(|e| derr(&dname, e.message))?;

    let (qkind, expected_name, expected_arity) = [
        ("type", QuotKind::Type, env.wk.quot, 1),
        ("ctor", QuotKind::Mk, env.wk.quot_mk, 1),
        ("lift", QuotKind::Lift, env.wk.quot_lift, 2),
        ("ind", QuotKind::Ind, env.wk.quot_ind, 1),
    ]
    .into_iter()
    .find(|(kind, _, _, _)| *kind == kind_str)
    .map(|(_, kind, name, arity)| (kind, name, arity))
    .ok_or_else(|| derr(&dname, format!("unknown quotient kind `{kind_str}`")))?;
    if name != expected_name || lparams.len() != expected_arity {
        return Err(derr(&dname, "invalid quotient name or universe arity"));
    }
    if qkind != QuotKind::Type && !env.quot_initialized {
        return Err(derr(&dname, "quotient primitive before Quot type"));
    }

    let u = intern_level_param(&mut env.levels, lparams[0]);
    let sort_u = env.exprs.mk_sort(&env.levels, u);
    let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let b2 = env.exprs.mk_bvar(2);
    let b3 = env.exprs.mk_bvar(3);
    let b4 = env.exprs.mk_bvar(4);

    use BinderInfo::{Default as D, Implicit as I};
    let relation = mk_pis(&mut env.exprs, &[(D, b0), (D, b1)], prop);
    let quot = env.exprs.mk_const(&env.levels, env.wk.quot, &[u]);
    let mut binders = vec![(I, sort_u), (I, relation)];
    let ret = match qkind {
        QuotKind::Type => {
            binders[1].0 = D;
            sort_u
        }
        QuotKind::Mk => {
            binders[1].0 = D;
            binders.push((D, b1));
            env.exprs.mk_app_many(quot, &[b2, b1])
        }
        QuotKind::Lift => {
            let eq_name = intern_dotted_name(&mut env.names, "Eq");
            let eq = env
                .get(eq_name)
                .ok_or_else(|| derr(&dname, "Quot.lift requires Eq"))?;
            if eq.safety != Safety::Safe || eq.level_params.len() != 1 {
                return Err(derr(&dname, "invalid Eq for Quot.lift"));
            }
            let v = intern_level_param(&mut env.levels, lparams[1]);
            let sort_v = env.exprs.mk_sort(&env.levels, v);
            let f_ty = mk_pis(&mut env.exprs, &[(D, b2)], b1);
            let rab = env.exprs.mk_app_many(b4, &[b1, b0]);
            let eq = env.exprs.mk_const(&env.levels, eq_name, &[v]);
            let fa = env.exprs.mk_app(b3, b2);
            let fb = env.exprs.mk_app(b3, b1);
            let eq = env.exprs.mk_app_many(eq, &[b4, fa, fb]);
            let respects = mk_pis(&mut env.exprs, &[(D, b3), (D, b4), (D, rab)], eq);
            let domain = env.exprs.mk_app_many(quot, &[b4, b3]);
            binders.extend([(I, sort_v), (D, f_ty), (D, respects), (D, domain)]);
            b3
        }
        QuotKind::Ind => {
            if !env.contains(env.wk.quot_mk) {
                return Err(derr(&dname, "Quot.ind requires Quot.mk"));
            }
            let domain = env.exprs.mk_app_many(quot, &[b1, b0]);
            let motive = mk_pis(&mut env.exprs, &[(D, domain)], prop);
            let mk = env.exprs.mk_const(&env.levels, env.wk.quot_mk, &[u]);
            let mk = env.exprs.mk_app_many(mk, &[b3, b2, b0]);
            let step = env.exprs.mk_app(b1, mk);
            let step = mk_pis(&mut env.exprs, &[(D, b2)], step);
            let domain = env.exprs.mk_app_many(quot, &[b3, b2]);
            binders.extend([(I, motive), (D, step), (D, domain)]);
            env.exprs.mk_app(b2, b0)
        }
    };
    let expected_ty = mk_pis(&mut env.exprs, &binders, ret);

    if !env.exprs.struct_eq(ty, expected_ty) {
        return Err(derr(&dname, "quotient primitive type mismatch"));
    }
    env.insert(ConstantInfo {
        name,
        level_params: lparams,
        ty,
        safety: Safety::Safe,
        order_id: 0,
        kind: DeclKind::Quot(qkind),
    })?;
    if qkind == QuotKind::Type {
        env.quot_initialized = true;
    }
    Ok(())
}

// Domains are already expressed under all preceding binders.
fn mk_pis(exprs: &mut ExprBank, binders: &[(BinderInfo, ExprId)], ret: ExprId) -> ExprId {
    binders
        .iter()
        .rev()
        .fold(ret, |body, &(bi, dom)| exprs.mk_pi(0, bi, dom, body))
}
