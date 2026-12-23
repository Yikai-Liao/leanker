// SPDX-License-Identifier: BSD-2-Clause

//! Kernel-certified ground decision procedure.

use crate::check::checker::ScopedTcSession;
use crate::expr::{ExprId, ExprKind};
use crate::solve::{HypEntry, SolveError, mk_eq_refl};
use crate::syntax::theory::Environment;
use crate::syntax::{LevelId, NameId, lookup_dotted_name};

/// Prove an equality goal when its sides are definitionally equal.
pub fn prove_decide(
    tc: &mut ScopedTcSession<'_>,
    _hyps: &[HypEntry],
    goal_bvar: ExprId,
) -> Result<ExprId, SolveError> {
    let goal_open = tc.open_bvars(goal_bvar);
    if let Some((u, ty, lhs, rhs)) = as_eq_open(tc, goal_open) {
        if !tc
            .is_def_eq_open(lhs, rhs)
            .map_err(|e| SolveError::new(format!("definitional equality failed: {e}")))?
        {
            return Err(SolveError::new(
                "equality is not decidable by kernel reduction",
            ));
        }
        let proof = mk_eq_refl(tc, u, ty, lhs)?;
        tc.infer_open(proof)
            .map_err(|e| SolveError::new(format!("invalid decide proof: {e}")))?;
        return Ok(tc.close_to_bvars(proof));
    }
    if let Ok(goal_whnf) = tc.whnf_open(goal_open)
        && let Some(intro) = lookup_const(tc.tc.env, "True.intro")
    {
        let true_ty = mk_const_open(tc, "True", &[])?;
        if tc
            .is_def_eq_open(goal_whnf, true_ty)
            .map_err(|e| SolveError::new(format!("goal comparison failed: {e}")))?
        {
            let proof = tc.tc.mk_const(intro, &[]);
            tc.infer_open(proof)
                .map_err(|e| SolveError::new(format!("invalid True.intro proof: {e}")))?;
            return Ok(tc.close_to_bvars(proof));
        }
    }
    let goal_whnf = tc.whnf_open(goal_open).unwrap_or(goal_open);
    let mut args = Vec::new();
    let head = tc.tc.exprs.unfold_apps(goal_whnf, &mut args);
    let dom = match tc.tc.exprs.kind(head) {
        ExprKind::Pi(_, _, dom, cod) if matches!(tc.tc.exprs.kind(cod), ExprKind::Const(c, _) if lookup_const(tc.tc.env, "False") == Some(c)) => {
            dom
        }
        _ => return Err(SolveError::new("goal is not decided by kernel reduction")),
    };
    if let Some((_, ty, lhs, rhs)) = as_eq_open(tc, dom)
        && lookup_const(tc.tc.env, "Nat")
            == match tc.tc.exprs.kind(ty) {
                ExprKind::Const(c, _) => Some(c),
                _ => None,
            }
        && let (Some(beq), Some(false_id), Some(lemma)) = (
            lookup_const(tc.tc.env, "Nat.beq"),
            lookup_const(tc.tc.env, "Bool.false"),
            lookup_const(tc.tc.env, "Nat.ne_of_beq_eq_false"),
        )
    {
        let beq_fn = tc.tc.mk_const(beq, &[]);
        let beq_call = tc.tc.exprs.mk_app_many(beq_fn, &[lhs, rhs]);
        let false_expr = tc.tc.mk_const(false_id, &[]);
        if tc.is_def_eq_open(beq_call, false_expr).unwrap_or(false) {
            let bool_ty = mk_const_open(tc, "Bool", &[])?;
            let eq_refl = mk_eq_refl(tc, crate::syntax::LEVEL_ONE, bool_ty, false_expr)?;
            let lemma_fn = tc.tc.mk_const(lemma, &[]);
            let pf_open = tc.tc.exprs.mk_app_many(lemma_fn, &[lhs, rhs, eq_refl]);
            let inferred = tc
                .infer_open(pf_open)
                .map_err(|e| SolveError::new(format!("invalid disequality proof: {e}")))?;
            if tc.is_def_eq_open(inferred, goal_open).unwrap_or(false) {
                return Ok(tc.close_to_bvars(pf_open));
            }
        }
    }
    Err(SolveError::new("goal is not decided by kernel reduction"))
}

pub(crate) fn open_hyps(tc: &mut ScopedTcSession<'_>, hyps: &[HypEntry]) -> Vec<HypEntry> {
    hyps.iter()
        .map(|h| HypEntry {
            name: h.name,
            expr: tc.open_bvars(h.expr),
            ty: tc.open_bvars(h.ty),
        })
        .collect()
}

pub(crate) fn lookup_const(env: &Environment, dotted: &str) -> Option<NameId> {
    let id = lookup_dotted_name(&env.names, dotted)?;
    env.contains(id).then_some(id)
}

pub(crate) fn mk_const_open(
    tc: &mut ScopedTcSession<'_>,
    dotted: &str,
    us: &[LevelId],
) -> Result<ExprId, SolveError> {
    let id = lookup_const(tc.tc.env, dotted)
        .ok_or_else(|| SolveError::new(format!("missing kernel constant `{dotted}`")))?;
    Ok(tc.tc.mk_const(id, us))
}

pub(crate) fn as_eq_open(
    tc: &mut ScopedTcSession<'_>,
    e_open: ExprId,
) -> Option<(LevelId, ExprId, ExprId, ExprId)> {
    if let Some(t) = match_eq_raw(tc, e_open) {
        return Some(t);
    }
    let w = tc.whnf_open(e_open).ok()?;
    match_eq_raw(tc, w)
}

fn match_eq_raw(
    tc: &mut ScopedTcSession<'_>,
    e: ExprId,
) -> Option<(LevelId, ExprId, ExprId, ExprId)> {
    let mut args = Vec::new();
    let head = tc.tc.exprs.unfold_apps(e, &mut args);
    if args.len() != 3 {
        return None;
    }
    let ExprKind::Const(cname, sl) = tc.tc.exprs.kind(head) else {
        return None;
    };
    if lookup_const(tc.tc.env, "Eq") != Some(cname) {
        return None;
    }
    let &[u] = tc.tc.exprs.level_slice(sl) else {
        return None;
    };
    Some((u, args[0], args[1], args[2]))
}
