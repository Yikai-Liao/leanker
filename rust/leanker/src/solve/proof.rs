// SPDX-License-Identifier: BSD-2-Clause

//! Shared proof-term construction used by certifying solvers.

/// Diagnostic error returned when a certifying tactic cannot close a goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolveError {
    /// Human-readable reason why proof search or kernel certification failed.
    pub message: String,
}

impl SolveError {
    pub(crate) fn new(msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
        }
    }
}

impl fmt::Display for SolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for SolveError {}

/// Scoped hypothesis or active dictionary value passed to certifying tactics.
#[derive(Clone, Copy, Debug)]
pub struct HypEntry {
    /// Optional surface binder name.
    pub name: Option<NameId>,
    /// Proof or dictionary expression (either `BVar`-scoped at `tc.depth()` or closed).
    pub expr: ExprId,
    /// Proposition or typeclass expression of `expr`.
    pub ty: ExprId,
}

use super::decide::{as_eq_open, lookup_const, mk_const_open};
use crate::check::checker::ScopedTcSession;
use crate::syntax::expr::{BinderInfo, ExprId, ExprKind};
use crate::syntax::{LEVEL_ONE, LEVEL_ZERO, LevelId, NameId};
use std::fmt;

pub(crate) fn mk_eq_app(
    tc: &mut ScopedTcSession<'_>,
    u: LevelId,
    ty: ExprId,
    lhs: ExprId,
    rhs: ExprId,
) -> Result<ExprId, SolveError> {
    let eq_c = mk_const_open(tc, "Eq", &[u])?;
    Ok(tc.tc.exprs.mk_app_many(eq_c, &[ty, lhs, rhs]))
}

pub(crate) fn mk_eq_refl(
    tc: &mut ScopedTcSession<'_>,
    u: LevelId,
    ty: ExprId,
    a: ExprId,
) -> Result<ExprId, SolveError> {
    let c = mk_const_open(tc, "Eq.refl", &[u])?;
    Ok(tc.tc.exprs.mk_app_many(c, &[ty, a]))
}

pub(crate) fn mk_eq_symm(
    tc: &mut ScopedTcSession<'_>,
    u: LevelId,
    ty: ExprId,
    a: ExprId,
    b: ExprId,
    h_ab: ExprId,
) -> Result<ExprId, SolveError> {
    if a == b {
        return mk_eq_refl(tc, u, ty, a);
    }
    if let Some(id) = lookup_const(tc.tc.env, "Eq.symm") {
        let c = tc.tc.mk_const(id, &[u]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[ty, a, b, h_ab]));
    }
    // `@Eq.rec.{0, u}(ty, a, fun x _ => Eq ty x a, Eq.refl ty a, b, h_ab)`
    let rec_c = mk_const_open(tc, "Eq.rec", &[LEVEL_ZERO, u])?;
    let b0 = tc.tc.exprs.mk_bvar(0);
    let b1 = tc.tc.exprs.mk_bvar(1);
    let ty_1 = tc.tc.exprs.lift_loose_bvars(ty, 0, 1);
    let ty_2 = tc.tc.exprs.lift_loose_bvars(ty, 0, 2);
    let a_1 = tc.tc.exprs.lift_loose_bvars(a, 0, 1);
    let a_2 = tc.tc.exprs.lift_loose_bvars(a, 0, 2);
    let eq_a_x = mk_eq_app(tc, u, ty_1, a_1, b0)?;
    let eq_x_a = mk_eq_app(tc, u, ty_2, b1, a_2)?;
    let inner = tc.tc.exprs.mk_lam(0, BinderInfo::Default, eq_a_x, eq_x_a);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, ty, inner);
    let refl_a = mk_eq_refl(tc, u, ty, a)?;
    Ok(tc
        .tc
        .exprs
        .mk_app_many(rec_c, &[ty, a, motive, refl_a, b, h_ab]))
}

pub(crate) fn mk_eq_trans(
    tc: &mut ScopedTcSession<'_>,
    u: LevelId,
    ty: ExprId,
    (a, b, c_e): (ExprId, ExprId, ExprId),
    h_ab: ExprId,
    h_bc: ExprId,
) -> Result<ExprId, SolveError> {
    if a == b {
        return Ok(h_bc);
    }
    if b == c_e {
        return Ok(h_ab);
    }
    if let Some(id) = lookup_const(tc.tc.env, "Eq.trans") {
        let c = tc.tc.mk_const(id, &[u]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[ty, a, b, c_e, h_ab, h_bc]));
    }
    // `@Eq.rec.{0, u}(ty, b, fun x _ => Eq ty a x, h_ab, c_e, h_bc)`
    let rec_c = mk_const_open(tc, "Eq.rec", &[LEVEL_ZERO, u])?;
    let b0 = tc.tc.exprs.mk_bvar(0);
    let b1 = tc.tc.exprs.mk_bvar(1);
    let ty_1 = tc.tc.exprs.lift_loose_bvars(ty, 0, 1);
    let ty_2 = tc.tc.exprs.lift_loose_bvars(ty, 0, 2);
    let a_2 = tc.tc.exprs.lift_loose_bvars(a, 0, 2);
    let b_1 = tc.tc.exprs.lift_loose_bvars(b, 0, 1);
    let eq_b_x = mk_eq_app(tc, u, ty_1, b_1, b0)?;
    let eq_a_x = mk_eq_app(tc, u, ty_2, a_2, b1)?;
    let inner = tc.tc.exprs.mk_lam(0, BinderInfo::Default, eq_b_x, eq_a_x);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, ty, inner);
    Ok(tc
        .tc
        .exprs
        .mk_app_many(rec_c, &[ty, b, motive, h_ab, c_e, h_bc]))
}

pub(crate) struct CongrSpec {
    pub(crate) u_a: LevelId,
    pub(crate) u_b: LevelId,
    pub(crate) ty_a: ExprId,
    pub(crate) ty_b: ExprId,
}

pub(crate) fn mk_congr_arg(
    tc: &mut ScopedTcSession<'_>,
    sp: &CongrSpec,
    a1: ExprId,
    a2: ExprId,
    f: ExprId,
    h_a: ExprId,
) -> Result<ExprId, SolveError> {
    if a1 == a2 {
        let fa1 = tc.tc.exprs.mk_app(f, a1);
        return mk_eq_refl(tc, sp.u_b, sp.ty_b, fa1);
    }
    if let Some(id) = lookup_const(tc.tc.env, "congrArg") {
        let c = tc.tc.mk_const(id, &[sp.u_a, sp.u_b]);
        return Ok(tc
            .tc
            .exprs
            .mk_app_many(c, &[sp.ty_a, sp.ty_b, a1, a2, f, h_a]));
    }
    let rec_c = mk_const_open(tc, "Eq.rec", &[LEVEL_ZERO, sp.u_a])?;
    let b0 = tc.tc.exprs.mk_bvar(0);
    let b1 = tc.tc.exprs.mk_bvar(1);
    let tya_1 = tc.tc.exprs.lift_loose_bvars(sp.ty_a, 0, 1);
    let tyb_2 = tc.tc.exprs.lift_loose_bvars(sp.ty_b, 0, 2);
    let a1_1 = tc.tc.exprs.lift_loose_bvars(a1, 0, 1);
    let f_2 = tc.tc.exprs.lift_loose_bvars(f, 0, 2);
    let fa1 = tc.tc.exprs.mk_app(f, a1);
    let fa1_2 = tc.tc.exprs.lift_loose_bvars(fa1, 0, 2);
    let fx = tc.tc.exprs.mk_app(f_2, b1);
    let eq_a1_x = mk_eq_app(tc, sp.u_a, tya_1, a1_1, b0)?;
    let eq_fa1_fx = mk_eq_app(tc, sp.u_b, tyb_2, fa1_2, fx)?;
    let inner = tc
        .tc
        .exprs
        .mk_lam(0, BinderInfo::Default, eq_a1_x, eq_fa1_fx);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, sp.ty_a, inner);
    let refl = mk_eq_refl(tc, sp.u_b, sp.ty_b, fa1)?;
    Ok(tc
        .tc
        .exprs
        .mk_app_many(rec_c, &[sp.ty_a, a1, motive, refl, a2, h_a]))
}

pub(crate) fn mk_congr(
    tc: &mut ScopedTcSession<'_>,
    sp: &CongrSpec,
    (f1, f2, h_f): (ExprId, ExprId, ExprId),
    (a1, a2, h_a): (ExprId, ExprId, ExprId),
) -> Result<ExprId, SolveError> {
    if f1 == f2 {
        return mk_congr_arg(tc, sp, a1, a2, f1, h_a);
    }
    if let Some(id) = lookup_const(tc.tc.env, "congr") {
        let c = tc.tc.mk_const(id, &[sp.u_a, sp.u_b]);
        return Ok(tc
            .tc
            .exprs
            .mk_app_many(c, &[sp.ty_a, sp.ty_b, f1, f2, a1, a2, h_f, h_a]));
    }
    let cod = tc.tc.exprs.lift_loose_bvars(sp.ty_b, 0, 1);
    let fn_ty = tc.tc.exprs.mk_pi(0, BinderInfo::Default, sp.ty_a, cod);
    let u_fn = tc
        .ensure_sort_open(fn_ty)
        .map_err(|e| SolveError::new(format!("congr fn sort: {e}")))?;
    let a1_1 = tc.tc.exprs.lift_loose_bvars(a1, 0, 1);
    let b0 = tc.tc.exprs.mk_bvar(0);
    let app_b0_a1 = tc.tc.exprs.mk_app(b0, a1_1);
    let eval_a1 = tc.tc.exprs.mk_lam(0, BinderInfo::Default, fn_ty, app_b0_a1);
    let sp_fn = CongrSpec {
        u_a: u_fn,
        u_b: sp.u_b,
        ty_a: fn_ty,
        ty_b: sp.ty_b,
    };
    let p1 = mk_congr_arg(tc, &sp_fn, f1, f2, eval_a1, h_f)?;
    if a1 == a2 {
        return Ok(p1);
    }
    let p2 = mk_congr_arg(tc, sp, a1, a2, f2, h_a)?;
    let f1a1 = tc.tc.exprs.mk_app(f1, a1);
    let f2a1 = tc.tc.exprs.mk_app(f2, a1);
    let f2a2 = tc.tc.exprs.mk_app(f2, a2);
    mk_eq_trans(tc, sp.u_b, sp.ty_b, (f1a1, f2a1, f2a2), p1, p2)
}

pub(crate) fn mk_eq_mp(
    tc: &mut ScopedTcSession<'_>,
    p: ExprId,
    q: ExprId,
    h_eq: ExprId,
    h_p: ExprId,
) -> Result<ExprId, SolveError> {
    if p == q {
        return Ok(h_p);
    }
    if let Some(id) = lookup_const(tc.tc.env, "Eq.mp") {
        let c = tc.tc.mk_const(id, &[LEVEL_ZERO]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[p, q, h_eq, h_p]));
    }
    let one = LEVEL_ONE;
    let prop_sort = tc.tc.mk_sort(LEVEL_ZERO);
    let rec_c = mk_const_open(tc, "Eq.rec", &[LEVEL_ZERO, one])?;
    let b0 = tc.tc.exprs.mk_bvar(0);
    let b1 = tc.tc.exprs.mk_bvar(1);
    let p_1 = tc.tc.exprs.lift_loose_bvars(p, 0, 1);
    let eq_p_x = mk_eq_app(tc, one, prop_sort, p_1, b0)?;
    let inner = tc.tc.exprs.mk_lam(0, BinderInfo::Default, eq_p_x, b1);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, prop_sort, inner);
    Ok(tc
        .tc
        .exprs
        .mk_app_many(rec_c, &[prop_sort, p, motive, h_p, q, h_eq]))
}

pub(crate) fn mk_eq_mpr(
    tc: &mut ScopedTcSession<'_>,
    p: ExprId,
    q: ExprId,
    h_eq: ExprId,
    h_q: ExprId,
) -> Result<ExprId, SolveError> {
    let one = LEVEL_ONE;
    let prop_sort = tc.tc.mk_sort(LEVEL_ZERO);
    let sym = mk_eq_symm(tc, one, prop_sort, p, q, h_eq)?;
    mk_eq_mp(tc, q, p, sym, h_q)
}

/// Elaborates a constant lemma over `ExprBank`'s `BinderInfo`-erased `Pi` telescope:
/// `Sort` domains bind `carrier_ty`, resolvable dictionary domains distinct from
/// `carrier_ty` synthesize an instance, and remaining parameters consume `explicit_args`.
/// Every candidate term is validated through `ScopedTcSession::infer_open`.
pub(crate) fn apply_const_lemma<'env, S>(
    state: &mut S,
    u: LevelId,
    carrier_ty: ExprId,
    dotted: &str,
    explicit_args: &[ExprId],
    tc_of: for<'r> fn(&'r mut S) -> &'r mut ScopedTcSession<'env>,
    resolve_inst: fn(&mut S, ExprId) -> Option<ExprId>,
) -> Option<ExprId> {
    let (mut cur, mut cur_ty) = {
        let tc = tc_of(state);
        let id = lookup_const(tc.tc.env, dotted)?;
        let param_len = tc.tc.env.get(id)?.level_params.len();
        let us = vec![u; param_len];
        let cur = tc.tc.mk_const(id, &us);
        let cur_ty = tc.infer_open(cur).ok()?;
        (cur, cur_ty)
    };
    let mut exp_idx = 0usize;
    loop {
        let next_pi = {
            let tc = tc_of(state);
            match tc.tc.exprs.kind(cur_ty) {
                ExprKind::Pi(_, _, dom, _) => {
                    Some((dom, matches!(tc.tc.exprs.kind(dom), ExprKind::Sort(_))))
                }
                _ => None,
            }
        };
        let keep_going = exp_idx < explicit_args.len()
            || next_pi.is_some_and(|(d, is_sort)| {
                is_sort || (d != carrier_ty && resolve_inst(state, d).is_some())
            });
        if !keep_going {
            break;
        }
        let (dom, body, dom_is_sort) = {
            let tc = tc_of(state);
            cur_ty = tc.whnf_open(cur_ty).ok()?;
            let ExprKind::Pi(_, _, dom, body) = tc.tc.exprs.kind(cur_ty) else {
                break;
            };
            let dom_is_sort = matches!(tc.tc.exprs.kind(dom), ExprKind::Sort(_));
            (dom, body, dom_is_sort)
        };
        let arg = if dom_is_sort {
            carrier_ty
        } else if dom != carrier_ty
            && let Some(inst) = resolve_inst(state, dom)
        {
            inst
        } else if exp_idx < explicit_args.len() {
            let a = explicit_args[exp_idx];
            exp_idx += 1;
            a
        } else {
            break;
        };
        let tc = tc_of(state);
        cur = tc.tc.exprs.mk_app(cur, arg);
        cur_ty = tc.tc.exprs.instantiate1(body, arg);
    }
    let tc = tc_of(state);
    (exp_idx == explicit_args.len() && tc.infer_open(cur).is_ok()).then_some(cur)
}

/// Certifies an equality goal `@Eq.{u}(ty, lhs, rhs)` via kernel definitional equality (`@Eq.refl`).
pub fn prove_refl(tc: &mut ScopedTcSession<'_>, goal_bvar: ExprId) -> Result<ExprId, SolveError> {
    let goal_open = tc.open_bvars(goal_bvar);
    let (u, ty, lhs, rhs) = as_eq_open(tc, goal_open)
        .ok_or_else(|| SolveError::new("`lk.refl()` requires an equality goal `lhs == rhs`"))?;
    let ok = tc
        .is_def_eq_open(lhs, rhs)
        .map_err(|e| SolveError::new(format!("kernel def_eq error in `refl`: {e}")))?;
    if !ok {
        return Err(SolveError::new(
            "`lk.refl()` failed: sides are not definitionally equal",
        ));
    }
    let pf_open = mk_eq_refl(tc, u, ty, lhs)?;
    Ok(tc.close_to_bvars(pf_open))
}
