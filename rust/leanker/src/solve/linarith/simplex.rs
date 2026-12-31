// SPDX-License-Identifier: BSD-2-Clause

//! Certifying Fourier-Motzkin linear arithmetic data and shared solver helpers.

use std::collections::BTreeSet;

use crate::check::checker::ScopedTcSession;
use crate::solve::{HypEntry, SolveError, as_eq_open, lookup_const, mk_const_open};
use crate::syntax::expr::{BinderInfo, ExprId, ExprKind};

pub(super) const MAX_FM_ROWS: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum IneqKind {
    Le,
    Lt,
}

#[derive(Clone, Debug)]
pub(super) struct InputIneq {
    pub(super) kind: IneqKind,
    pub(super) lhs: ExprId,
    pub(super) rhs: ExprId,
    pub(super) proof: ExprId,
    /// `lhs - rhs` linear coefficients (`var_idx -> coeff`) and constant offset `cst`.
    pub(super) coeffs: Vec<i128>,
    pub(super) cst: i128,
}

#[derive(Clone, Debug)]
pub(super) struct FmRow {
    pub(super) strict: bool,
    pub(super) coeffs: Vec<i128>,
    pub(super) cst: i128,
    /// Positive integer Farkas weights over `inputs[0..M]`.
    pub(super) weights: Vec<i128>,
    pub(super) origins: BTreeSet<usize>,
}

pub(super) fn prune_dominated_rows(mut rows: Vec<FmRow>) -> Vec<FmRow> {
    tessera_order::sort_by_key(&mut rows, |r| r.origins.len());
    let mut kept: Vec<FmRow> = Vec::with_capacity(rows.len());
    'outer: for r in rows {
        for prev in &kept {
            if prev.coeffs == r.coeffs && prev.cst >= r.cst && (prev.strict || !r.strict) {
                continue 'outer;
            }
            // Chernikov origin-subset redundancy check on identical variable coefficients.
            if prev.origins.is_subset(&r.origins)
                && prev.coeffs == r.coeffs
                && prev.cst >= r.cst
                && (prev.strict || !r.strict)
            {
                continue 'outer;
            }
        }
        kept.push(r);
    }
    kept
}

pub(super) fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

pub(super) fn match_ineq_open(
    tc: &mut ScopedTcSession<'_>,
    e_open: ExprId,
) -> Option<(IneqKind, ExprId, ExprId, ExprId)> {
    if let Some(m) = match_ineq_raw(tc, e_open) {
        return Some(m);
    }
    let w = tc.whnf_open(e_open).ok()?;
    match_ineq_raw(tc, w)
}

pub(super) fn match_ineq_raw(
    tc: &mut ScopedTcSession<'_>,
    e: ExprId,
) -> Option<(IneqKind, ExprId, ExprId, ExprId)> {
    let mut args = Vec::new();
    let head = tc.tc.exprs.unfold_apps(e, &mut args);
    let ExprKind::Const(cname, _) = tc.tc.exprs.kind(head) else {
        return None;
    };
    let hstr = crate::syntax::format_name(&tc.tc.env.names, cname);
    match (hstr.as_str(), args.as_slice()) {
        ("LE.le", [ty, _, l, r]) => Some((IneqKind::Le, *ty, *l, *r)),
        ("LT.lt", [ty, _, l, r]) => Some((IneqKind::Lt, *ty, *l, *r)),
        ("GE.ge", [ty, _, l, r]) => Some((IneqKind::Le, *ty, *r, *l)),
        ("GT.gt", [ty, _, l, r]) => Some((IneqKind::Lt, *ty, *r, *l)),
        ("Nat.le", [l, r]) => {
            let ty = tc.tc.mk_const(lookup_const(tc.tc.env, "Nat")?, &[]);
            Some((IneqKind::Le, ty, *l, *r))
        }
        ("Nat.lt", [l, r]) => {
            let ty = tc.tc.mk_const(lookup_const(tc.tc.env, "Nat")?, &[]);
            Some((IneqKind::Lt, ty, *l, *r))
        }
        ("Int.le", [l, r]) => {
            let ty = tc.tc.mk_const(lookup_const(tc.tc.env, "Int")?, &[]);
            Some((IneqKind::Le, ty, *l, *r))
        }
        ("Int.lt", [l, r]) => {
            let ty = tc.tc.mk_const(lookup_const(tc.tc.env, "Int")?, &[]);
            Some((IneqKind::Lt, ty, *l, *r))
        }
        _ => None,
    }
}

pub(super) fn detect_carrier_from_hyps(
    tc: &mut ScopedTcSession<'_>,
    hyps_open: &[HypEntry],
) -> Option<ExprId> {
    for h in hyps_open {
        if let Some((_, ty, _, _)) = match_ineq_open(tc, h.ty) {
            return Some(ty);
        }
        if let Some((_, ty, _, _)) = as_eq_open(tc, h.ty)
            && !matches!(tc.tc.exprs.kind(ty), ExprKind::Sort(_))
        {
            return Some(ty);
        }
    }
    None
}

pub(super) fn mk_false_elim_goal(
    tc: &mut ScopedTcSession<'_>,
    goal: ExprId,
    false_pf: ExprId,
) -> Result<ExprId, SolveError> {
    let u = tc
        .ensure_sort_open(goal)
        .map_err(|e| SolveError::new(format!("False.elim goal sort: {e}")))?;
    if let Some(id) = lookup_const(tc.tc.env, "False.elim") {
        let c = tc.tc.mk_const(id, &[u]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[goal, false_pf]));
    }
    let rec = mk_const_open(tc, "False.rec", &[u])?;
    let false_ty = mk_const_open(tc, "False", &[])?;
    let goal_1 = tc.tc.exprs.lift_loose_bvars(goal, 0, 1);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, false_ty, goal_1);
    Ok(tc.tc.exprs.mk_app_many(rec, &[motive, false_pf]))
}
