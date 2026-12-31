// SPDX-License-Identifier: BSD-2-Clause

//! Kernel-certified ground decision procedure.

use crate::check::checker::ScopedTcSession;
use crate::solve::{HypEntry, SolveError, mk_eq_refl};
use crate::syntax::expr::{ExprId, ExprKind};
use crate::syntax::theory::Environment;
use crate::syntax::{LevelId, NameId, lookup_dotted_name};

/// Decide a ground equality, including the closed comparison left after
/// weakening a natural upper bound from the context.
pub fn prove_decide(
    tc: &mut ScopedTcSession<'_>,
    hyps: &[HypEntry],
    goal_bvar: ExprId,
) -> Result<ExprId, SolveError> {
    let goal_open = tc.open_bvars(goal_bvar);
    if is_open_nat_bound(tc, goal_open) {
        // Only reduce the closed endpoints, never the open comparison.
        return weaken_nat_bound(tc, hyps, goal_open)
            .ok_or_else(|| SolveError::new("equality is not decidable by kernel reduction"));
    }
    let equality = reduction_equality(tc, goal_open)?;
    if let Some((u, ty, lhs, rhs)) = equality {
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

fn binary_args(tc: &ScopedTcSession<'_>, e: ExprId, op: NameId) -> Option<(ExprId, ExprId)> {
    let arena = &tc.tc.exprs;
    let ExprKind::App(f, b) = arena.kind(e) else {
        return None;
    };
    let ExprKind::App(head, a) = arena.kind(f) else {
        return None;
    };
    matches!(arena.kind(head), ExprKind::Const(n, _) if n == op).then_some((a, b))
}

// Nat has no additive inverses. Rather than subtracting a negative excess
// during linear cancellation, lift a bound through addition and compose it
// with a ground proof. The resulting term must infer the original goal.
fn weaken_nat_bound(
    tc: &mut ScopedTcSession<'_>,
    hyps: &[HypEntry],
    goal: ExprId,
) -> Option<ExprId> {
    let le = lookup_const(tc.tc.env, "Nat.le")?;
    let (lhs, end) = binary_args(tc, goal, le)?;
    if !matches!(tc.tc.exprs.kind(end), ExprKind::NatVal(_)) {
        return None;
    }
    let add = tc.tc.env.wk.nat_add;
    for h in hyps {
        let ty = tc.open_bvars(h.ty);
        let Some((start, bound)) = binary_args(tc, ty, le) else {
            continue;
        };
        if !matches!(tc.tc.exprs.kind(bound), ExprKind::NatVal(_)) {
            continue;
        }
        let mut proof = tc.open_bvars(h.expr);
        if ty == goal && tc.infer_open(proof) == Ok(goal) {
            return Some(h.expr);
        }
        let mid = if start == lhs {
            bound
        } else if let Some((base, offset)) = binary_args(tc, lhs, add)
            && base == start
            && matches!(tc.tc.exprs.kind(offset), ExprKind::NatVal(_))
        {
            let lift = mk_const_open(tc, "Nat.add_le_add", &[]).ok()?;
            let refl = mk_const_open(tc, "Nat.le_refl", &[]).ok()?;
            let same = tc.tc.exprs.mk_app(refl, offset);
            proof = tc
                .tc
                .exprs
                .mk_app_many(lift, &[start, bound, offset, offset, proof, same]);
            let plus = tc.tc.mk_const(add, &[]);
            tc.tc.exprs.mk_app_many(plus, &[bound, offset])
        } else {
            continue;
        };
        let order = tc.tc.mk_const(le, &[]);
        let closed = tc.tc.exprs.mk_app_many(order, &[mid, end]);
        let Ok(tail) = crate::solve::prove_refl(tc, closed) else {
            continue;
        };
        let trans = mk_const_open(tc, "Nat.le_trans", &[]).ok()?;
        let result = tc
            .tc
            .exprs
            .mk_app_many(trans, &[lhs, mid, end, proof, tail]);
        if tc.infer_open(result) == Ok(goal) {
            return Some(tc.close_to_bvars(result));
        }
    }
    None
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

// Keep symbolic bounds in order form for omega/linarith. When the right
// endpoint is itself a variable, subtraction is stuck immediately; simp
// can still unfold the comparison to rewrite it along equalities.
fn is_open_nat_bound(tc: &ScopedTcSession<'_>, e: ExprId) -> bool {
    let arena = &tc.tc.exprs;
    if !arena.has_fvar(e) && arena.loose_bvar_range(e) == 0 {
        return false;
    }
    ["Nat.le", "Nat.lt"].iter().any(|s| {
        lookup_const(tc.tc.env, s)
            .and_then(|op| binary_args(tc, e, op))
            .is_some_and(|(_, end)| matches!(arena.kind(end), ExprKind::NatVal(_)))
    })
}

// Nat.sub recurses on its second argument. With an open first argument the
// literal fast path cannot fire, so even a single comparison can exhaust fuel.
fn costly_nat_reduction(tc: &ScopedTcSession<'_>, e: ExprId) -> bool {
    let arena = &tc.tc.exprs;
    if !arena.has_fvar(e) && arena.loose_bvar_range(e) == 0 {
        return false;
    }
    let mut todo = vec![e];
    let mut seen = std::collections::HashSet::new();
    while let Some(term) = todo.pop() {
        if (!arena.has_fvar(term) && arena.loose_bvar_range(term) == 0) || !seen.insert(term) {
            continue;
        }
        match arena.kind(term) {
            ExprKind::App(f, arg) => {
                if let ExprKind::NatVal(id) = arena.kind(arg)
                    && arena.nat(id).as_u64().is_none_or(|n| n > 1024)
                    && let ExprKind::App(op, _) = arena.kind(f)
                    && let ExprKind::Const(n, _) = arena.kind(op)
                    && ["Nat.sub", "Nat.ble", "Nat.blt", "Nat.le", "Nat.lt"]
                        .iter()
                        .any(|s| lookup_const(tc.tc.env, s) == Some(n))
                {
                    return true;
                }
                todo.extend([f, arg]);
            }
            ExprKind::Pi(_, _, a, b) | ExprKind::Lam(_, _, a, b) => todo.extend([a, b]),
            ExprKind::Let(_, a, b, c) => todo.extend([a, b, c]),
            ExprKind::Proj(_, _, a) => todo.push(a),
            _ => {}
        }
    }
    false
}

pub(crate) fn as_eq_open(
    tc: &mut ScopedTcSession<'_>,
    e_open: ExprId,
) -> Option<(LevelId, ExprId, ExprId, ExprId)> {
    if is_open_nat_bound(tc, e_open) {
        return None;
    }
    reduction_equality(tc, e_open).ok().flatten()
}

type Equality = (LevelId, ExprId, ExprId, ExprId);

// A refused reduction is distinct from a non-equality: decide must not retry
// the same expression through its True or disequality fallbacks.
fn reduction_equality(
    tc: &mut ScopedTcSession<'_>,
    e: ExprId,
) -> Result<Option<Equality>, SolveError> {
    let mut term = e;
    loop {
        let eq = match_eq_raw(tc, term);
        if eq.is_some_and(|(_, _, lhs, rhs)| lhs == rhs) {
            return Ok(eq);
        }
        if costly_nat_reduction(tc, term) {
            return Err(SolveError::new(
                "equality is not decidable by kernel reduction",
            ));
        }
        if eq.is_some() || term != e {
            return Ok(eq);
        }
        term = tc.whnf_open(e).unwrap_or(e);
        if term == e {
            return Ok(None);
        }
    }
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
