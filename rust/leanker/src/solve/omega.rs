// SPDX-License-Identifier: BSD-2-Clause

//! Discrete arithmetic preprocessing with kernel-checked linear certificates.

use crate::check::checker::ScopedTcSession;
use crate::solve::{HypEntry, SolveError, lookup_const, prove_decide, prove_linarith};
use crate::syntax::expr::{ExprId, ExprKind};

/// Proves discrete linear goals by translating strict order into successor order.
pub fn prove_omega(
    tc: &mut ScopedTcSession<'_>,
    goal_bvar: ExprId,
    hyps: &[HypEntry],
) -> Result<ExprId, SolveError> {
    if let Ok(proof) = prove_decide(tc, hyps, goal_bvar) {
        return Ok(proof);
    }

    let mut opened: Vec<HypEntry> = hyps
        .iter()
        .map(|h| HypEntry {
            name: h.name,
            expr: tc.open_bvars(h.expr),
            ty: tc.open_bvars(h.ty),
        })
        .collect();
    add_nat_nonnegativity(tc, goal_bvar, &mut opened);
    let original = opened.clone();
    for h in original {
        let mut args = Vec::new();
        let head = tc.tc.exprs.unfold_apps(h.ty, &mut args);
        let ExprKind::Const(name, _) = tc.tc.exprs.kind(head) else {
            continue;
        };
        let (strict, target) = if lookup_const(tc.tc.env, "Nat.lt") == Some(name) {
            ("Nat.succ_le_of_lt", "Nat.le")
        } else if lookup_const(tc.tc.env, "Int.lt") == Some(name) {
            if lookup_const(tc.tc.env, "Int.add_one_le_of_lt").is_some() {
                ("Int.add_one_le_of_lt", "Int.le")
            } else {
                continue;
            }
        } else {
            continue;
        };
        if args.len() != 2 {
            continue;
        }
        let Some(lemma) = lookup_const(tc.tc.env, strict) else {
            continue;
        };
        let f = tc.tc.mk_const(lemma, &[]);
        let proof = tc.tc.exprs.mk_app_many(f, &[args[0], args[1], h.expr]);
        let Ok(ty) = tc.infer_open(proof) else {
            continue;
        };
        let mut ty_args = Vec::new();
        let ty_head = tc.tc.exprs.unfold_apps(ty, &mut ty_args);
        if !matches!(tc.tc.exprs.kind(ty_head), ExprKind::Const(n, _) if lookup_const(tc.tc.env, target) == Some(n))
        {
            continue;
        }
        opened.push(HypEntry {
            name: None,
            expr: proof,
            ty,
        });
    }
    let augmented: Vec<_> = opened
        .iter()
        .map(|h| HypEntry {
            name: h.name,
            expr: tc.close_to_bvars(h.expr),
            ty: tc.close_to_bvars(h.ty),
        })
        .collect();

    if let Ok(proof) = prove_linarith(tc, goal_bvar, &augmented) {
        let proof_open = tc.open_bvars(proof);
        tc.infer_open(proof_open)
            .map_err(|e| SolveError::new(format!("invalid omega certificate: {e}")))?;
        return Ok(proof);
    }

    let goal = tc.open_bvars(goal_bvar);
    let mut args = Vec::new();
    let head = tc.tc.exprs.unfold_apps(goal, &mut args);
    let ExprKind::Const(name, _) = tc.tc.exprs.kind(head) else {
        return Err(SolveError::new("omega could not prove the goal"));
    };
    let lt_name = if lookup_const(tc.tc.env, "Nat.lt") == Some(name) {
        Some(("Nat.lt_of_succ_le", "Nat.le"))
    } else if lookup_const(tc.tc.env, "Int.lt") == Some(name) {
        Some(("Int.lt_of_add_one_le", "Int.le"))
    } else {
        None
    };
    if let Some((lemma_name, le_name)) = lt_name
        && args.len() == 2
        && let Some(lemma) = lookup_const(tc.tc.env, lemma_name)
    {
        let le = lookup_const(tc.tc.env, le_name)
            .ok_or_else(|| SolveError::new("missing discrete order"))?;
        let succ_name = tc.tc.env.wk.nat_succ;
        let zero_name = tc.tc.env.wk.nat_zero;
        let succ_fn = tc.tc.mk_const(succ_name, &[]);
        let zero = tc.tc.mk_const(zero_name, &[]);
        let one = tc.tc.exprs.mk_app(succ_fn, zero);
        let succ = tc.tc.exprs.mk_app(succ_fn, args[0]);
        let add = lookup_const(tc.tc.env, "Nat.add").map(|id| {
            let f = tc.tc.mk_const(id, &[]);
            tc.tc.exprs.mk_app_many(f, &[args[0], one])
        });
        let mut selected = None;
        for lhs in [Some(succ), add].into_iter().flatten() {
            let le_fn = tc.tc.mk_const(le, &[]);
            let premise = tc.tc.exprs.mk_app_many(le_fn, &[lhs, args[1]]);
            let premise_bvar = tc.close_to_bvars(premise);
            let p = prove_linarith(tc, premise_bvar, &augmented).ok();
            if let Some(p) = p {
                let p_open = tc.open_bvars(p);
                let lemma_fn = tc.tc.mk_const(lemma, &[]);
                let candidate = tc
                    .tc
                    .exprs
                    .mk_app_many(lemma_fn, &[args[0], args[1], p_open]);
                if tc.infer_open(candidate).is_ok() {
                    selected = Some(candidate);
                    break;
                }
            }
        }
        let proof =
            selected.ok_or_else(|| SolveError::new("omega could not prove the strict goal"))?;
        tc.infer_open(proof)
            .map_err(|e| SolveError::new(format!("invalid strict omega certificate: {e}")))?;
        return Ok(tc.close_to_bvars(proof));
    }
    Err(SolveError::new("omega could not prove the goal"))
}

fn add_nat_nonnegativity(
    tc: &mut ScopedTcSession<'_>,
    goal_bvar: ExprId,
    opened: &mut Vec<HypEntry>,
) {
    let Some(zle) = lookup_const(tc.tc.env, "Nat.zero_le") else {
        return;
    };
    let nat = tc.tc.mk_const(tc.tc.env.wk.nat, &[]);
    let mut propositions = vec![tc.open_bvars(goal_bvar)];
    propositions.extend(opened.iter().map(|h| h.ty));
    let mut terms = Vec::new();
    for proposition in propositions {
        let mut args = Vec::new();
        let head = tc.tc.exprs.unfold_apps(proposition, &mut args);
        let ExprKind::Const(name, _) = tc.tc.exprs.kind(head) else {
            continue;
        };
        let eq_nat =
            crate::solve::as_eq_open(tc, proposition).is_some_and(|(_, ty, _, _)| ty == nat);
        let order = ["Nat.lt", "Nat.le"]
            .iter()
            .any(|n| lookup_const(tc.tc.env, n) == Some(name));
        if eq_nat || order {
            terms.extend(args.into_iter().take(2));
        }
    }
    terms.sort_unstable();
    terms.dedup();
    for t in terms {
        if tc.infer_open(t) != Ok(nat) {
            continue;
        }
        let zle_fn = tc.tc.mk_const(zle, &[]);
        let pf = tc.tc.exprs.mk_app(zle_fn, t);
        if let Ok(ty) = tc.infer_open(pf) {
            opened.push(HypEntry {
                name: None,
                expr: pf,
                ty,
            });
        }
    }
}
