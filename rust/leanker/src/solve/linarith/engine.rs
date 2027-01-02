// SPDX-License-Identifier: BSD-2-Clause

//! Linear arithmetic collection, normalization, and solver entrypoints.

use std::collections::{BTreeSet, HashMap};

use crate::check::checker::ScopedTcSession;
use crate::solve::{
    AlgNode, AlgebraicCtx, HypEntry, SolveError, as_eq_open, mk_eq_symm, open_hyps, prove_ring,
};
use crate::syntax::LevelId;
use crate::syntax::expr::{ExprId, ExprKind};

use super::simplex::{
    FmRow, IneqKind, InputIneq, MAX_FM_ROWS, detect_carrier_from_hyps, gcd_i128, match_ineq_open,
    mk_false_elim_goal, prune_dominated_rows,
};

fn overflow() -> SolveError {
    SolveError::new("linarith i128 overflow")
}

// Never wrap a coefficient, constant, or certificate weight, even in release builds.
fn weighted_sum(a: i128, x: i128, b: i128, y: i128) -> Result<i128, SolveError> {
    let ax = a.checked_mul(x).ok_or_else(overflow)?;
    let by = b.checked_mul(y).ok_or_else(overflow)?;
    ax.checked_add(by).ok_or_else(overflow)
}

/// Certifies linear inequality, equality (`le_antisymm`), or contradiction goals.
pub fn prove_linarith(
    tc: &mut ScopedTcSession<'_>,
    goal_bvar: ExprId,
    hyps: &[HypEntry],
) -> Result<ExprId, SolveError> {
    let goal_open = tc.open_bvars(goal_bvar);
    let hyps_open = open_hyps(tc, hyps);

    // 1. Equality goal `lhs == rhs`: try `prove_ring` directly first, then `le_antisymm(lhs <= rhs, rhs <= lhs)`.
    if let Some((_eq_u, ty, lhs, rhs)) = as_eq_open(tc, goal_open) {
        if let Ok(pf) = prove_ring(tc, goal_bvar, hyps) {
            return Ok(pf);
        }
        let mut eng = LinEngine::new(tc, ty, &hyps_open)?;
        if let Ok(false_pf) = eng.try_prove_contradiction() {
            let pf_open = mk_false_elim_goal(eng.tc, goal_open, false_pf)?;
            return Ok(eng.tc.close_to_bvars(pf_open));
        }
        let h_lr = eng.prove_le_target(lhs, rhs)?;
        let h_rl = eng.prove_le_target(rhs, lhs)?;
        let pf_open = eng.apply_order_lemma(
            &["le_antisymm", "Nat.le_antisymm", "Int.le_antisymm"],
            &[lhs, rhs, h_lr, h_rl],
        )?;
        return Ok(eng.tc.close_to_bvars(pf_open));
    }

    // 2. Inequality goal `lhs <= rhs` or `lhs < rhs`.
    if let Some((kind, ty, lhs, rhs)) = match_ineq_open(tc, goal_open) {
        let mut eng = LinEngine::new(tc, ty, &hyps_open)?;
        if let Ok(false_pf) = eng.try_prove_contradiction() {
            let pf_open = mk_false_elim_goal(eng.tc, goal_open, false_pf)?;
            return Ok(eng.tc.close_to_bvars(pf_open));
        }
        let pf_open = match kind {
            IneqKind::Le => eng.prove_le_target(lhs, rhs)?,
            IneqKind::Lt => eng.prove_lt_target(lhs, rhs)?,
        };
        return Ok(eng.tc.close_to_bvars(pf_open));
    }

    // 3. Arbitrary goal (`False` or any `P`) discharged by refuting contradictory linear hypotheses.
    if let Some(ty) = detect_carrier_from_hyps(tc, &hyps_open) {
        let mut eng = LinEngine::new(tc, ty, &hyps_open)?;
        let false_pf = eng.try_prove_contradiction()?;
        let pf_open = mk_false_elim_goal(eng.tc, goal_open, false_pf)?;
        return Ok(eng.tc.close_to_bvars(pf_open));
    }

    Err(SolveError::new(
        "`lk.linarith` requires linear inequality/equality goals or contradictory linear hypotheses",
    ))
}

pub(super) struct LinEngine<'a, 'env> {
    pub(super) tc: &'a mut ScopedTcSession<'env>,
    pub(super) ctx: AlgebraicCtx,
    pub(super) eq_u: LevelId,
    pub(super) le_pred: Option<ExprId>,
    pub(super) lt_pred: Option<ExprId>,
    pub(super) vars: Vec<ExprId>,
    // Variable indices are append-only. Omitted trailing coefficients are zero.
    forms: HashMap<ExprId, (Vec<i128>, i128)>,
    pub(super) inputs: Vec<InputIneq>,
}

impl<'a, 'env> LinEngine<'a, 'env> {
    pub(super) fn new(
        tc: &'a mut ScopedTcSession<'env>,
        ty: ExprId,
        hyps_open: &[HypEntry],
    ) -> Result<Self, SolveError> {
        let eq_u = tc
            .ensure_sort_open(ty)
            .map_err(|e| SolveError::new(format!("linarith carrier sort: {e}")))?;
        let ctx = AlgebraicCtx::discover(tc, ty, hyps_open)?;
        let mut eng = Self {
            tc,
            ctx,
            eq_u,
            le_pred: None,
            lt_pred: None,
            vars: Vec::new(),
            forms: HashMap::new(),
            inputs: Vec::new(),
        };
        eng.harvest_hyps(hyps_open)?;
        Ok(eng)
    }

    pub(super) fn harvest_hyps(&mut self, hyps_open: &[HypEntry]) -> Result<(), SolveError> {
        let mut raw_items: Vec<(IneqKind, ExprId, ExprId, ExprId)> = Vec::new();
        for h in hyps_open {
            if let Some((kind, hty, l, r)) = match_ineq_open(self.tc, h.ty)
                && (hty == self.ctx.ty || self.tc.is_def_eq_open(hty, self.ctx.ty).unwrap_or(false))
            {
                self.capture_pred_head(kind, h.ty);
                raw_items.push((kind, l, r, h.expr));
            } else if let Some((_, hty, l, r)) = as_eq_open(self.tc, h.ty)
                && (hty == self.ctx.ty || self.tc.is_def_eq_open(hty, self.ctx.ty).unwrap_or(false))
            {
                if let Ok(p_lr) = self.apply_order_lemma(
                    &["le_of_eq", "Nat.le_of_eq", "Int.le_of_eq"],
                    &[l, r, h.expr],
                ) {
                    if let Ok(pty) = self.tc.infer_open(p_lr) {
                        self.capture_pred_head(IneqKind::Le, pty);
                    }
                    raw_items.push((IneqKind::Le, l, r, p_lr));
                }
                if let Ok(sym) = mk_eq_symm(self.tc, self.eq_u, self.ctx.ty, l, r, h.expr)
                    && let Ok(p_rl) = self.apply_order_lemma(
                        &["le_of_eq", "Nat.le_of_eq", "Int.le_of_eq"],
                        &[r, l, sym],
                    )
                {
                    raw_items.push((IneqKind::Le, r, l, p_rl));
                }
            }
        }
        let mut parsed = Vec::with_capacity(raw_items.len());
        for (kind, l, r, pf) in raw_items {
            let (coeffs, cst) = self.linear_difference(l, r)?;
            parsed.push((kind, l, r, pf, coeffs, cst));
        }
        let total_vars = self.vars.len();
        for (kind, lhs, rhs, proof, mut coeffs, cst) in parsed {
            coeffs.resize(total_vars, 0);
            self.inputs.push(InputIneq {
                kind,
                lhs,
                rhs,
                proof,
                coeffs,
                cst,
            });
        }
        Ok(())
    }

    pub(super) fn capture_pred_head(&mut self, kind: IneqKind, prop_e: ExprId) {
        if let ExprKind::App(f1, _) = self.tc.tc.exprs.kind(prop_e)
            && let ExprKind::App(pred_fn, _) = self.tc.tc.exprs.kind(f1)
        {
            match kind {
                IneqKind::Le if self.le_pred.is_none() => self.le_pred = Some(pred_fn),
                IneqKind::Lt if self.lt_pred.is_none() => self.lt_pred = Some(pred_fn),
                _ => {}
            }
        }
    }

    pub(super) fn intern_var(&mut self, e: ExprId) -> usize {
        for (idx, &v) in self.vars.iter().enumerate() {
            if v == e || self.tc.is_def_eq_open(v, e).unwrap_or(false) {
                return idx;
            }
        }
        let idx = self.vars.len();
        self.vars.push(e);
        for inp in &mut self.inputs {
            inp.coeffs.resize(self.vars.len(), 0);
        }
        idx
    }

    pub(super) fn linear_difference(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Result<(Vec<i128>, i128), SolveError> {
        let (mut lc, left) = self.linearize(lhs)?;
        let (rc, right) = self.linearize(rhs)?;
        lc.resize(self.vars.len(), 0);
        for (slot, v) in lc.iter_mut().zip(rc) {
            *slot = slot.checked_sub(v).ok_or_else(overflow)?;
        }
        Ok((lc, left.checked_sub(right).ok_or_else(overflow)?))
    }

    fn form(&self, id: ExprId) -> (Vec<i128>, i128) {
        let (mut coeffs, k) = self.forms[&id].clone();
        coeffs.resize(self.vars.len(), 0);
        (coeffs, k)
    }

    // Postorder over distinct expressions, not paths through the DAG. With V
    // atoms each cached form costs O(V); a repeated doubling costs one addition.
    fn linearize(&mut self, root: ExprId) -> Result<(Vec<i128>, i128), SolveError> {
        use AlgNode::*;
        let mut work = vec![(root, None)];
        while let Some((e, ready)) = work.pop() {
            if self.forms.contains_key(&e) {
                continue;
            }
            let Some(node) = ready else {
                let node = self.ctx.classify(self.tc, e);
                match node {
                    Let(a) | Neg(a) => work.extend([(e, Some(node)), (a, None)]),
                    Add(a, b) | Sub(a, b) | Mul(a, b) => {
                        work.extend([(e, Some(node)), (b, None), (a, None)]);
                    }
                    _ => work.push((e, Some(node))),
                }
                continue;
            };
            let form = match node {
                Let(a) => self.form(a),
                Const(k) => (vec![], k),
                Add(a, b) | Sub(a, b) => {
                    let combine = if matches!(node, Add(..)) {
                        i128::checked_add
                    } else {
                        i128::checked_sub
                    };
                    let (mut ca, ka) = self.form(a);
                    let (cb, kb) = &self.forms[&b];
                    for (slot, &v) in ca.iter_mut().zip(cb) {
                        *slot = combine(*slot, v).ok_or_else(overflow)?;
                    }
                    (ca, combine(ka, *kb).ok_or_else(overflow)?)
                }
                Neg(a) => self.scaled(a, -1)?,
                Mul(a, b) if self.forms[&a].0.iter().all(|&v| v == 0) => {
                    self.scaled(b, self.forms[&a].1)?
                }
                Mul(a, b) if self.forms[&b].0.iter().all(|&v| v == 0) => {
                    self.scaled(a, self.forms[&b].1)?
                }
                Mul(..) | PowConst(..) | Atom(_) => {
                    let idx = self.intern_var(e);
                    let mut coeffs = vec![0; self.vars.len()];
                    coeffs[idx] = 1;
                    (coeffs, 0)
                }
            };
            self.forms.insert(e, form);
        }
        Ok(self.form(root))
    }

    fn scaled(&self, id: ExprId, scale: i128) -> Result<(Vec<i128>, i128), SolveError> {
        let (mut coeffs, k) = self.form(id);
        for v in &mut coeffs {
            *v = v.checked_mul(scale).ok_or_else(overflow)?;
        }
        Ok((coeffs, k.checked_mul(scale).ok_or_else(overflow)?))
    }

    /// Eliminates all variables NOT in `keep_vars` using min-`|pos|*|neg|` pivot + Chernikov pruning.
    pub(super) fn eliminate_except(
        &self,
        keep_vars: &BTreeSet<usize>,
    ) -> Result<Vec<FmRow>, SolveError> {
        let m = self.inputs.len();
        let nvars = self.vars.len();
        let mut rows: Vec<FmRow> = self
            .inputs
            .iter()
            .enumerate()
            .map(|(i, inp)| {
                let mut weights = vec![0i128; m];
                weights[i] = 1;
                let mut origins = BTreeSet::new();
                origins.insert(i);
                FmRow {
                    strict: inp.kind == IneqKind::Lt,
                    coeffs: inp.coeffs.clone(),
                    cst: inp.cst,
                    weights,
                    origins,
                }
            })
            .collect();

        let mut eliminated = BTreeSet::new();
        let mut step = 0usize;
        loop {
            let mut best_var: Option<(usize, usize)> = None;
            for v in 0..nvars {
                if keep_vars.contains(&v) || eliminated.contains(&v) {
                    continue;
                }
                let mut pos = 0usize;
                let mut neg = 0usize;
                for r in &rows {
                    let c = r.coeffs.get(v).copied().unwrap_or(0);
                    if c > 0 {
                        pos += 1;
                    } else if c < 0 {
                        neg += 1;
                    }
                }
                if pos == 0 && neg == 0 {
                    eliminated.insert(v);
                    continue;
                }
                let score = pos.saturating_mul(neg);
                if best_var.is_none_or(|(_, best_s)| score < best_s) {
                    best_var = Some((v, score));
                }
            }
            let Some((pivot, _)) = best_var else {
                break;
            };
            eliminated.insert(pivot);
            step += 1;

            let mut zero_rows = Vec::new();
            let mut pos_rows = Vec::new();
            let mut neg_rows = Vec::new();
            for r in rows {
                let c = r.coeffs.get(pivot).copied().unwrap_or(0);
                if c > 0 {
                    pos_rows.push(r);
                } else if c < 0 {
                    neg_rows.push(r);
                } else {
                    zero_rows.push(r);
                }
            }

            let mut candidates = zero_rows;
            let chernikov_cap = step + 2;
            for pr in &pos_rows {
                let cp = pr.coeffs[pivot];
                for nr in &neg_rows {
                    if candidates.len() >= MAX_FM_ROWS {
                        break;
                    }
                    let mut origins = pr.origins.clone();
                    origins.extend(nr.origins.iter().copied());
                    // Chernikov minimal-support cardinality bound (`|origins| <= step + 2`).
                    if origins.len() > chernikov_cap {
                        continue;
                    }
                    let cn = nr.coeffs[pivot].checked_neg().ok_or_else(overflow)?;
                    let g = gcd_i128(cp, cn);
                    let mp = cn / g;
                    let mn = cp / g;
                    let mut coeffs = vec![0i128; nvars];
                    for (k, slot) in coeffs.iter_mut().enumerate() {
                        *slot = weighted_sum(mp, pr.coeffs[k], mn, nr.coeffs[k])?;
                    }
                    coeffs[pivot] = 0;
                    let cst = weighted_sum(mp, pr.cst, mn, nr.cst)?;
                    let mut weights = vec![0i128; m];
                    for (i, slot) in weights.iter_mut().enumerate() {
                        *slot = weighted_sum(mp, pr.weights[i], mn, nr.weights[i])?;
                    }
                    candidates.push(FmRow {
                        strict: pr.strict || nr.strict,
                        coeffs,
                        cst,
                        weights,
                        origins,
                    });
                }
            }
            rows = prune_dominated_rows(candidates);
        }
        Ok(rows)
    }

    pub(super) fn try_prove_contradiction(&mut self) -> Result<ExprId, SolveError> {
        if self.inputs.is_empty() {
            return Err(SolveError::new("no linear hypotheses"));
        }
        let empty = BTreeSet::new();
        let rows = self.eliminate_except(&empty)?;
        for r in &rows {
            if r.coeffs.iter().all(|&c| c == 0) && (r.cst > 0 || (r.strict && r.cst >= 0)) {
                return self.certify_contradiction_row(r);
            }
        }
        Err(SolveError::new("linear hypotheses are satisfiable"))
    }

    pub(super) fn prove_le_target(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Result<ExprId, SolveError> {
        if lhs == rhs || self.tc.is_def_eq_open(lhs, rhs).unwrap_or(false) {
            return self.apply_order_lemma(&["le_refl", "Nat.le_refl", "Int.le_refl"], &[lhs]);
        }
        let (lc, target_cst) = self.linear_difference(lhs, rhs)?;
        let n = self.vars.len();

        if self.ctx.carrier_name.as_deref() == Some("Nat")
            && let Some(proof) = self.nat_prefix_bound(lhs, rhs)
        {
            return Ok(proof);
        }

        // Trivial constant inequality `lhs - rhs == cst <= 0` (`rhs == lhs + (-cst)`).
        if lc.iter().all(|&c| c == 0) && target_cst <= 0 {
            return self.prove_const_offset_le(
                lhs,
                rhs,
                target_cst.checked_neg().ok_or_else(overflow)?,
            );
        }

        let mut keep = BTreeSet::new();
        for (i, &c) in lc.iter().enumerate() {
            if c != 0 {
                keep.insert(i);
            }
        }
        let rows = self.eliminate_except(&keep)?;
        for r in &rows {
            // Check if `r.coeffs == scale * lc` for some positive integer `scale == 1` (or `scale >= 1` when scale=1 suffices).
            // First test direct 1x match `r.coeffs == lc` with `r.cst >= target_cst`!
            let mut r_padded = r.coeffs.clone();
            r_padded.resize(n, 0);
            if r_padded == lc && r.cst >= target_cst {
                return self.certify_le_from_weights(
                    &r.weights,
                    lhs,
                    rhs,
                    r.cst.checked_sub(target_cst).ok_or_else(overflow)?,
                );
            }
        }
        // Check 2-row combination on kept variables (e.g. `x <= a` + `y <= b` => `x + y <= a + b`)!
        for i in 0..rows.len() {
            for j in i..rows.len() {
                for wi in 1..=3i128 {
                    for wj in 1..=3i128 {
                        let mut comb = vec![0i128; n];
                        for (k, slot) in comb.iter_mut().enumerate() {
                            let ci = rows[i].coeffs.get(k).copied().unwrap_or(0);
                            let cj = rows[j].coeffs.get(k).copied().unwrap_or(0);
                            *slot = weighted_sum(wi, ci, wj, cj)?;
                        }
                        let c_cst = weighted_sum(wi, rows[i].cst, wj, rows[j].cst)?;
                        if comb == lc && c_cst >= target_cst {
                            let mut w = vec![0i128; self.inputs.len()];
                            for (m, slot) in w.iter_mut().enumerate() {
                                *slot =
                                    weighted_sum(wi, rows[i].weights[m], wj, rows[j].weights[m])?;
                            }
                            return self.certify_le_from_weights(
                                &w,
                                lhs,
                                rhs,
                                c_cst.checked_sub(target_cst).ok_or_else(overflow)?,
                            );
                        }
                    }
                }
            }
        }
        Err(SolveError::new(
            "`lk.linarith` could not derive target `<=` bound",
        ))
    }

    pub(super) fn prove_lt_target(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Result<ExprId, SolveError> {
        let (lc, target_cst) = self.linear_difference(lhs, rhs)?;
        let n = self.vars.len();
        let mut keep = BTreeSet::new();
        for (i, &c) in lc.iter().enumerate() {
            if c != 0 {
                keep.insert(i);
            }
        }
        let rows = self.eliminate_except(&keep)?;
        for r in &rows {
            let mut r_padded = r.coeffs.clone();
            r_padded.resize(n, 0);
            if r_padded == lc && r.strict && r.cst >= target_cst {
                return self.certify_lt_from_weights(
                    &r.weights,
                    lhs,
                    rhs,
                    r.cst.checked_sub(target_cst).ok_or_else(overflow)?,
                );
            }
            if r_padded == lc && !r.strict && r.cst > target_cst {
                // `lhs + 1 <= rhs` on discrete `Nat`/`Int` or `lhs + delta <= rhs` where `0 < delta`!
                let delta = r.cst.checked_sub(target_cst).ok_or_else(overflow)?;
                let delta_e = self.ctx.mk_int_const(self.tc, delta)?;
                let lhs_plus_d = self.ctx.mk_add(self.tc, lhs, delta_e)?;
                let h_le = self.certify_le_from_weights(&r.weights, lhs_plus_d, rhs, 0)?;
                let h_lt_d = self.prove_lt_add_pos(lhs, delta)?;
                return self.apply_order_lemma(
                    &["lt_of_lt_of_le", "Nat.lt_of_lt_of_le", "Int.lt_of_lt_of_le"],
                    &[lhs, lhs_plus_d, rhs, h_lt_d, h_le],
                );
            }
        }
        Err(SolveError::new(
            "`lk.linarith` could not derive target `<` bound",
        ))
    }
}
