// SPDX-License-Identifier: BSD-2-Clause

//! Certifying Fourier-Motzkin linear arithmetic solver (`lk.linarith`).
//!
//! Combines:
//! 1. Min-product (`|pos| * |neg|`) variable pivot selection and Chernikov minimal-support pruning
//!    (`|origins| <= step + 2` plus origin-subset dominance filtering) so systems with 12+
//!    coupled distractor variables eliminate in `< 1 ms`.
//! 2. Exact integer Farkas certificate reconstruction producing kernel-verified CIC proof terms
//!    via `add_le_add`, `add_lt_add_of_le_of_lt`, `le_trans`, `le_antisymm`, `False.elim`, and
//!    [`crate::solve::ring::prove_ring`] polynomial transport.

use std::collections::BTreeSet;

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::level::{LevelArena, LevelId};
use crate::solve::{
    AlgNode, AlgebraicCtx, CongrSpec, HypEntry, SolveError, as_eq_open, lookup_const, mk_congr,
    mk_congr_arg, mk_const_open, mk_eq_mp, mk_eq_refl, mk_eq_symm, open_hyps, prove_ring,
};
use crate::tc::ScopedTcSession;

const MAX_FM_ROWS: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IneqKind {
    Le,
    Lt,
}

#[derive(Clone, Debug)]
struct InputIneq {
    kind: IneqKind,
    lhs: ExprId,
    rhs: ExprId,
    proof: ExprId,
    /// `lhs - rhs` linear coefficients (`var_idx -> coeff`) and constant offset `cst`.
    coeffs: Vec<i128>,
    cst: i128,
}

#[derive(Clone, Debug)]
struct FmRow {
    strict: bool,
    coeffs: Vec<i128>,
    cst: i128,
    /// Positive integer Farkas weights over `inputs[0..M]`.
    weights: Vec<i128>,
    origins: BTreeSet<usize>,
}

/// Certifies linear inequality, equality (`le_antisymm`), or contradiction goals.
pub fn prove_linarith(
    tc: &mut ScopedTcSession<'_>,
    heap: &mut dct8::Heap,
    goal_bvar: ExprId,
    hyps: &[HypEntry],
) -> Result<ExprId, SolveError> {
    let goal_open = tc.open_bvars(goal_bvar);
    let hyps_open = open_hyps(tc, hyps);

    // 1. Equality goal `lhs == rhs`: try `prove_ring` directly first, then `le_antisymm(lhs <= rhs, rhs <= lhs)`.
    if let Some((_eq_u, ty, lhs, rhs)) = as_eq_open(tc, goal_open) {
        if let Ok(pf) = prove_ring(tc, heap, goal_bvar, hyps) {
            return Ok(pf);
        }
        let mut eng = LinEngine::new(tc, heap, ty, &hyps_open)?;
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
        let mut eng = LinEngine::new(tc, heap, ty, &hyps_open)?;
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
        let mut eng = LinEngine::new(tc, heap, ty, &hyps_open)?;
        let false_pf = eng.try_prove_contradiction()?;
        let pf_open = mk_false_elim_goal(eng.tc, goal_open, false_pf)?;
        return Ok(eng.tc.close_to_bvars(pf_open));
    }

    Err(SolveError::new(
        "`lk.linarith` requires linear inequality/equality goals or contradictory linear hypotheses",
    ))
}

struct LinEngine<'a, 'env> {
    tc: &'a mut ScopedTcSession<'env>,
    heap: &'a mut dct8::Heap,
    ctx: AlgebraicCtx,
    eq_u: LevelId,
    le_pred: Option<ExprId>,
    lt_pred: Option<ExprId>,
    vars: Vec<ExprId>,
    inputs: Vec<InputIneq>,
}

impl<'a, 'env> LinEngine<'a, 'env> {
    fn new(
        tc: &'a mut ScopedTcSession<'env>,
        heap: &'a mut dct8::Heap,
        ty: ExprId,
        hyps_open: &[HypEntry],
    ) -> Result<Self, SolveError> {
        let eq_u = tc
            .ensure_sort_open(ty)
            .map_err(|e| SolveError::new(format!("linarith carrier sort: {e}")))?;
        let ctx = AlgebraicCtx::discover(tc, ty, hyps_open)?;
        let mut eng = Self {
            tc,
            heap,
            ctx,
            eq_u,
            le_pred: None,
            lt_pred: None,
            vars: Vec::new(),
            inputs: Vec::new(),
        };
        eng.harvest_hyps(hyps_open)?;
        Ok(eng)
    }

    fn harvest_hyps(&mut self, hyps_open: &[HypEntry]) -> Result<(), SolveError> {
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
            let (mut lc, l_cst) = self.linearize(l)?;
            let (rc, r_cst) = self.linearize(r)?;
            let n = lc.len().max(rc.len()).max(self.vars.len());
            lc.resize(n, 0);
            for (i, &rv) in rc.iter().enumerate() {
                lc[i] -= rv;
            }
            parsed.push((kind, l, r, pf, lc, l_cst - r_cst));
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

    fn capture_pred_head(&mut self, kind: IneqKind, prop_e: ExprId) {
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

    fn intern_var(&mut self, e: ExprId) -> usize {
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

    fn linearize(&mut self, e: ExprId) -> Result<(Vec<i128>, i128), SolveError> {
        match self.ctx.classify(self.tc, e) {
            AlgNode::Let(unfolded) => self.linearize(unfolded),
            AlgNode::Const(c) => Ok((vec![0; self.vars.len()], c)),
            AlgNode::Add(a, b) => {
                let (mut ca, ka) = self.linearize(a)?;
                let (cb, kb) = self.linearize(b)?;
                let n = ca.len().max(cb.len()).max(self.vars.len());
                ca.resize(n, 0);
                for (i, &v) in cb.iter().enumerate() {
                    ca[i] += v;
                }
                Ok((ca, ka + kb))
            }
            AlgNode::Sub(a, b) => {
                let (mut ca, ka) = self.linearize(a)?;
                let (cb, kb) = self.linearize(b)?;
                let n = ca.len().max(cb.len()).max(self.vars.len());
                ca.resize(n, 0);
                for (i, &v) in cb.iter().enumerate() {
                    ca[i] -= v;
                }
                Ok((ca, ka - kb))
            }
            AlgNode::Neg(a) => {
                let (mut ca, ka) = self.linearize(a)?;
                for v in &mut ca {
                    *v = -*v;
                }
                Ok((ca, -ka))
            }
            AlgNode::Mul(a, b) => {
                let (mut ca, ka) = self.linearize(a)?;
                let (mut cb, kb) = self.linearize(b)?;
                if ca.iter().all(|&x| x == 0) {
                    for v in &mut cb {
                        *v *= ka;
                    }
                    return Ok((cb, ka * kb));
                }
                if cb.iter().all(|&x| x == 0) {
                    for v in &mut ca {
                        *v *= kb;
                    }
                    return Ok((ca, ka * kb));
                }
                let idx = self.intern_var(e);
                let mut v = vec![0; self.vars.len()];
                v[idx] = 1;
                Ok((v, 0))
            }
            AlgNode::PowConst(_, _) | AlgNode::Atom(_) => {
                let idx = self.intern_var(e);
                let mut v = vec![0; self.vars.len()];
                v[idx] = 1;
                Ok((v, 0))
            }
        }
    }

    /// Eliminates all variables NOT in `keep_vars` using min-`|pos|*|neg|` pivot + Chernikov pruning.
    fn eliminate_except(&self, keep_vars: &BTreeSet<usize>) -> Vec<FmRow> {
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
                    let cn = -nr.coeffs[pivot];
                    let g = gcd_i128(cp, cn);
                    let mp = cn / g;
                    let mn = cp / g;
                    let mut coeffs = vec![0i128; nvars];
                    for (k, slot) in coeffs.iter_mut().enumerate() {
                        *slot = mp * pr.coeffs[k] + mn * nr.coeffs[k];
                    }
                    coeffs[pivot] = 0;
                    let cst = mp * pr.cst + mn * nr.cst;
                    let mut weights = vec![0i128; m];
                    for (i, slot) in weights.iter_mut().enumerate() {
                        *slot = mp * pr.weights[i] + mn * nr.weights[i];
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
        rows
    }

    fn try_prove_contradiction(&mut self) -> Result<ExprId, SolveError> {
        if self.inputs.is_empty() {
            return Err(SolveError::new("no linear hypotheses"));
        }
        let empty = BTreeSet::new();
        let rows = self.eliminate_except(&empty);
        for r in &rows {
            if r.coeffs.iter().all(|&c| c == 0) && (r.cst > 0 || (r.strict && r.cst >= 0)) {
                return self.certify_contradiction_row(r);
            }
        }
        Err(SolveError::new("linear hypotheses are satisfiable"))
    }

    fn prove_le_target(&mut self, lhs: ExprId, rhs: ExprId) -> Result<ExprId, SolveError> {
        if lhs == rhs || self.tc.is_def_eq_open(lhs, rhs).unwrap_or(false) {
            return self.apply_order_lemma(&["le_refl", "Nat.le_refl", "Int.le_refl"], &[lhs]);
        }
        let (mut lc, l_cst) = self.linearize(lhs)?;
        let (rc, r_cst) = self.linearize(rhs)?;
        let n = self.vars.len();
        lc.resize(n, 0);
        for (i, &rv) in rc.iter().enumerate() {
            lc[i] -= rv;
        }
        let target_cst = l_cst - r_cst;

        // Trivial constant inequality `lhs - rhs == cst <= 0` (`rhs == lhs + (-cst)`).
        if lc.iter().all(|&c| c == 0) && target_cst <= 0 {
            return self.prove_const_offset_le(lhs, rhs, -target_cst);
        }

        let mut keep = BTreeSet::new();
        for (i, &c) in lc.iter().enumerate() {
            if c != 0 {
                keep.insert(i);
            }
        }
        let rows = self.eliminate_except(&keep);
        for r in &rows {
            // Check if `r.coeffs == scale * lc` for some positive integer `scale == 1` (or `scale >= 1` when scale=1 suffices).
            // First test direct 1x match `r.coeffs == lc` with `r.cst >= target_cst`!
            let mut r_padded = r.coeffs.clone();
            r_padded.resize(n, 0);
            if r_padded == lc && r.cst >= target_cst {
                return self.certify_le_from_weights(&r.weights, lhs, rhs, r.cst - target_cst);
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
                            *slot = wi * ci + wj * cj;
                        }
                        let c_cst = wi * rows[i].cst + wj * rows[j].cst;
                        if comb == lc && c_cst >= target_cst {
                            let mut w = vec![0i128; self.inputs.len()];
                            for (m, slot) in w.iter_mut().enumerate() {
                                *slot = wi * rows[i].weights[m] + wj * rows[j].weights[m];
                            }
                            return self.certify_le_from_weights(&w, lhs, rhs, c_cst - target_cst);
                        }
                    }
                }
            }
        }
        Err(SolveError::new(
            "`lk.linarith` could not derive target `<=` bound",
        ))
    }

    fn prove_lt_target(&mut self, lhs: ExprId, rhs: ExprId) -> Result<ExprId, SolveError> {
        let (mut lc, l_cst) = self.linearize(lhs)?;
        let (rc, r_cst) = self.linearize(rhs)?;
        let n = self.vars.len();
        lc.resize(n, 0);
        for (i, &rv) in rc.iter().enumerate() {
            lc[i] -= rv;
        }
        let target_cst = l_cst - r_cst;
        let mut keep = BTreeSet::new();
        for (i, &c) in lc.iter().enumerate() {
            if c != 0 {
                keep.insert(i);
            }
        }
        let rows = self.eliminate_except(&keep);
        for r in &rows {
            let mut r_padded = r.coeffs.clone();
            r_padded.resize(n, 0);
            if r_padded == lc && r.strict && r.cst >= target_cst {
                return self.certify_lt_from_weights(&r.weights, lhs, rhs, r.cst - target_cst);
            }
            if r_padded == lc && !r.strict && r.cst > target_cst {
                // `lhs + 1 <= rhs` on discrete `Nat`/`Int` or `lhs + delta <= rhs` where `0 < delta`!
                let delta = r.cst - target_cst;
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

    fn build_weighted_sum(
        &mut self,
        weights: &[i128],
    ) -> Result<(IneqKind, ExprId, ExprId, ExprId), SolveError> {
        let mut acc: Option<(IneqKind, ExprId, ExprId, ExprId)> = None;
        for (idx, &w) in weights.iter().enumerate() {
            if w <= 0 {
                continue;
            }
            let inp = self.inputs[idx].clone();
            let scaled = self.scale_ineq(inp.kind, inp.lhs, inp.rhs, inp.proof, w)?;
            acc = Some(match acc {
                None => scaled,
                Some(prev) => self.combine_two_ineqs(prev, scaled)?,
            });
        }
        acc.ok_or_else(|| SolveError::new("empty Farkas weight vector"))
    }

    fn scale_ineq(
        &mut self,
        kind: IneqKind,
        l: ExprId,
        r: ExprId,
        pf: ExprId,
        w: i128,
    ) -> Result<(IneqKind, ExprId, ExprId, ExprId), SolveError> {
        if w == 1 {
            return Ok((kind, l, r, pf));
        }
        let half = self.scale_ineq(kind, l, r, pf, w / 2)?;
        let doubled = self.combine_two_ineqs(half, half)?;
        if (w % 2) != 0 {
            self.combine_two_ineqs(doubled, (kind, l, r, pf))
        } else {
            Ok(doubled)
        }
    }

    fn combine_two_ineqs(
        &mut self,
        (k1, l1, r1, p1): (IneqKind, ExprId, ExprId, ExprId),
        (k2, l2, r2, p2): (IneqKind, ExprId, ExprId, ExprId),
    ) -> Result<(IneqKind, ExprId, ExprId, ExprId), SolveError> {
        let nl = self.ctx.mk_add(self.tc, l1, l2)?;
        let nr = self.ctx.mk_add(self.tc, r1, r2)?;
        let (out_k, lem_names): (IneqKind, &[&str]) = match (k1, k2) {
            (IneqKind::Le, IneqKind::Le) => (
                IneqKind::Le,
                &["add_le_add", "Nat.add_le_add", "Int.add_le_add"],
            ),
            (IneqKind::Lt, IneqKind::Le) => (
                IneqKind::Lt,
                &[
                    "add_lt_add_of_lt_of_le",
                    "Nat.add_lt_add_of_lt_of_le",
                    "Int.add_lt_add_of_lt_of_le",
                ],
            ),
            (IneqKind::Le, IneqKind::Lt) => (
                IneqKind::Lt,
                &[
                    "add_lt_add_of_le_of_lt",
                    "Nat.add_lt_add_of_le_of_lt",
                    "Int.add_lt_add_of_le_of_lt",
                ],
            ),
            (IneqKind::Lt, IneqKind::Lt) => (
                IneqKind::Lt,
                &["add_lt_add", "Nat.add_lt_add", "Int.add_lt_add"],
            ),
        };
        let pf = self.apply_order_lemma(lem_names, &[l1, r1, l2, r2, p1, p2])?;
        Ok((out_k, nl, nr, pf))
    }

    fn certify_le_from_weights(
        &mut self,
        weights: &[i128],
        lhs: ExprId,
        rhs: ExprId,
        slack: i128,
    ) -> Result<ExprId, SolveError> {
        let (k, sum_l, sum_r, sum_pf) = self.build_weighted_sum(weights)?;
        let base_pf = if k == IneqKind::Lt {
            self.apply_order_lemma(
                &["le_of_lt", "Nat.le_of_lt", "Int.le_of_lt"],
                &[sum_l, sum_r, sum_pf],
            )?
        } else {
            sum_pf
        };
        let eff_lhs = if slack > 0 {
            let sl_e = self.ctx.mk_int_const(self.tc, slack)?;
            self.ctx.mk_add(self.tc, lhs, sl_e)?
        } else {
            lhs
        };
        let h_eff = self.cancel_common_terms_le(sum_l, sum_r, base_pf, eff_lhs, rhs)?;
        if slack > 0 {
            let h_off = self.prove_const_offset_le(lhs, eff_lhs, slack)?;
            self.apply_order_lemma(
                &["le_trans", "Nat.le_trans", "Int.le_trans"],
                &[lhs, eff_lhs, rhs, h_off, h_eff],
            )
        } else {
            Ok(h_eff)
        }
    }

    fn certify_lt_from_weights(
        &mut self,
        weights: &[i128],
        lhs: ExprId,
        rhs: ExprId,
        slack: i128,
    ) -> Result<ExprId, SolveError> {
        let (k, sum_l, sum_r, sum_pf) = self.build_weighted_sum(weights)?;
        if k != IneqKind::Lt {
            return Err(SolveError::new(
                "strict `<` certificate requires at least one strict hypothesis",
            ));
        }
        let eff_lhs = if slack > 0 {
            let sl_e = self.ctx.mk_int_const(self.tc, slack)?;
            self.ctx.mk_add(self.tc, lhs, sl_e)?
        } else {
            lhs
        };
        let h_eff = self.cancel_common_terms_lt(sum_l, sum_r, sum_pf, eff_lhs, rhs)?;
        if slack > 0 {
            let h_off = self.prove_const_offset_le(lhs, eff_lhs, slack)?;
            self.apply_order_lemma(
                &["lt_of_le_of_lt", "Nat.lt_of_le_of_lt", "Int.lt_of_le_of_lt"],
                &[lhs, eff_lhs, rhs, h_off, h_eff],
            )
        } else {
            Ok(h_eff)
        }
    }

    fn cancel_common_terms_le(
        &mut self,
        sum_l: ExprId,
        sum_r: ExprId,
        sum_pf: ExprId,
        target_l: ExprId,
        target_r: ExprId,
    ) -> Result<ExprId, SolveError> {
        if self.ctx.neg_fn.is_some() {
            let neg_sr = self.ctx.mk_neg(self.tc, sum_r)?;
            let shift = self.ctx.mk_add(self.tc, neg_sr, target_r)?;
            let refl_sh = self.apply_order_lemma(&["le_refl", "Int.le_refl"], &[shift])?;
            let sh_pf = self.apply_order_lemma(
                &["add_le_add", "Int.add_le_add"],
                &[sum_l, sum_r, shift, shift, sum_pf, refl_sh],
            )?;
            let sh_l = self.ctx.mk_add(self.tc, sum_l, shift)?;
            let sh_r = self.ctx.mk_add(self.tc, sum_r, shift)?;
            return self.transport_ineq(IneqKind::Le, sh_l, sh_r, sh_pf, target_l, target_r);
        }
        let (mut sr_c, sr_k) = self.linearize(sum_r)?;
        let (tr_c, tr_k) = self.linearize(target_r)?;
        let n = self.vars.len();
        sr_c.resize(n, 0);
        for (i, &v) in tr_c.iter().enumerate() {
            sr_c[i] -= v;
        }
        let rem_k = sr_k - tr_k;
        if sr_c.iter().all(|&c| c == 0) && rem_k == 0 {
            return self.transport_ineq(IneqKind::Le, sum_l, sum_r, sum_pf, target_l, target_r);
        }
        let rem_e = self.build_nonneg_lin_expr(&sr_c, rem_k)?;
        let tl_rem = self.ctx.mk_add(self.tc, target_l, rem_e)?;
        let tr_rem = self.ctx.mk_add(self.tc, target_r, rem_e)?;
        let aligned = self.transport_ineq(IneqKind::Le, sum_l, sum_r, sum_pf, tl_rem, tr_rem)?;
        self.apply_order_lemma(
            &["Nat.le_of_add_le_add_right", "le_of_add_le_add_right"],
            &[target_l, rem_e, target_r, aligned],
        )
        .or_else(|_| {
            self.apply_order_lemma(
                &["le_of_add_le_add_right", "Nat.le_of_add_le_add_right"],
                &[target_l, target_r, rem_e, aligned],
            )
        })
    }

    fn cancel_common_terms_lt(
        &mut self,
        sum_l: ExprId,
        sum_r: ExprId,
        sum_pf: ExprId,
        target_l: ExprId,
        target_r: ExprId,
    ) -> Result<ExprId, SolveError> {
        if self.ctx.neg_fn.is_some() {
            let neg_sr = self.ctx.mk_neg(self.tc, sum_r)?;
            let shift = self.ctx.mk_add(self.tc, neg_sr, target_r)?;
            let refl_sh = self.apply_order_lemma(&["le_refl", "Int.le_refl"], &[shift])?;
            let sh_pf = self.apply_order_lemma(
                &["add_lt_add_of_lt_of_le", "Int.add_lt_add_of_lt_of_le"],
                &[sum_l, sum_r, shift, shift, sum_pf, refl_sh],
            )?;
            let sh_l = self.ctx.mk_add(self.tc, sum_l, shift)?;
            let sh_r = self.ctx.mk_add(self.tc, sum_r, shift)?;
            return self.transport_ineq(IneqKind::Lt, sh_l, sh_r, sh_pf, target_l, target_r);
        }
        let (mut sr_c, sr_k) = self.linearize(sum_r)?;
        let (tr_c, tr_k) = self.linearize(target_r)?;
        let n = self.vars.len();
        sr_c.resize(n, 0);
        for (i, &v) in tr_c.iter().enumerate() {
            sr_c[i] -= v;
        }
        let rem_k = sr_k - tr_k;
        if sr_c.iter().all(|&c| c == 0) && rem_k == 0 {
            return self.transport_ineq(IneqKind::Lt, sum_l, sum_r, sum_pf, target_l, target_r);
        }
        let rem_e = self.build_nonneg_lin_expr(&sr_c, rem_k)?;
        let tl_rem = self.ctx.mk_add(self.tc, target_l, rem_e)?;
        let tr_rem = self.ctx.mk_add(self.tc, target_r, rem_e)?;
        let aligned = self.transport_ineq(IneqKind::Lt, sum_l, sum_r, sum_pf, tl_rem, tr_rem)?;
        self.apply_order_lemma(
            &["Nat.lt_of_add_lt_add_right", "lt_of_add_lt_add_right"],
            &[target_l, rem_e, target_r, aligned],
        )
        .or_else(|_| {
            self.apply_order_lemma(
                &["lt_of_add_lt_add_right", "Nat.lt_of_add_lt_add_right"],
                &[target_l, target_r, rem_e, aligned],
            )
        })
    }

    fn certify_contradiction_row(&mut self, row: &FmRow) -> Result<ExprId, SolveError> {
        let zero = self.ctx.mk_int_const(self.tc, 0)?;
        if row.strict {
            let delta = row.cst;
            let h_zero_lt_zero = if delta == 0 {
                let (_, sl, sr, spf) = self.build_weighted_sum(&row.weights)?;
                self.cancel_common_terms_lt(sl, sr, spf, zero, zero)?
            } else {
                let d_e = self.ctx.mk_int_const(self.tc, delta)?;
                let (_, sl, sr, spf) = self.build_weighted_sum(&row.weights)?;
                let h_d_lt_0 = self.cancel_common_terms_lt(sl, sr, spf, d_e, zero)?;
                let h_0_le_d = self.prove_const_offset_le(zero, d_e, delta)?;
                self.apply_order_lemma(
                    &["lt_of_le_of_lt", "Nat.lt_of_le_of_lt", "Int.lt_of_le_of_lt"],
                    &[zero, d_e, zero, h_0_le_d, h_d_lt_0],
                )?
            };
            let irr =
                self.apply_order_lemma(&["lt_irrefl", "Nat.lt_irrefl", "Int.lt_irrefl"], &[zero])?;
            return Ok(self.tc.tc.exprs.mk_app(irr, h_zero_lt_zero));
        }
        // Non-strict `row.cst > 0`: `cst <= 0` contradicts `0 < cst`!
        let d_e = self.ctx.mk_int_const(self.tc, row.cst)?;
        let h_d_le_0 = self.certify_le_from_weights(&row.weights, d_e, zero, 0)?;
        let h_0_lt_d = self.prove_zero_lt_pos(row.cst)?;
        let h_0_lt_0 = self.apply_order_lemma(
            &["lt_of_lt_of_le", "Nat.lt_of_lt_of_le", "Int.lt_of_lt_of_le"],
            &[zero, d_e, zero, h_0_lt_d, h_d_le_0],
        )?;
        let irr =
            self.apply_order_lemma(&["lt_irrefl", "Nat.lt_irrefl", "Int.lt_irrefl"], &[zero])?;
        Ok(self.tc.tc.exprs.mk_app(irr, h_0_lt_0))
    }

    fn prove_zero_lt_pos(&mut self, c: i128) -> Result<ExprId, SolveError> {
        let zero = self.ctx.mk_int_const(self.tc, 0)?;
        let one = self.ctx.mk_int_const(self.tc, 1)?;
        let h01 =
            self.apply_order_lemma(&["zero_lt_one", "Nat.zero_lt_one", "Int.zero_lt_one"], &[])?;
        if c == 1 {
            return Ok(h01);
        }
        let target = self.ctx.mk_int_const(self.tc, c)?;
        let h_1_le_c = self.prove_const_offset_le(one, target, c - 1)?;
        self.apply_order_lemma(
            &["lt_of_lt_of_le", "Nat.lt_of_lt_of_le", "Int.lt_of_lt_of_le"],
            &[zero, one, target, h01, h_1_le_c],
        )
    }

    fn prove_lt_add_pos(&mut self, lhs: ExprId, delta: i128) -> Result<ExprId, SolveError> {
        let zero = self.ctx.mk_int_const(self.tc, 0)?;
        let d_e = self.ctx.mk_int_const(self.tc, delta)?;
        let h_0_lt_d = self.prove_zero_lt_pos(delta)?;
        let refl_l = self.apply_order_lemma(&["le_refl", "Nat.le_refl", "Int.le_refl"], &[lhs])?;
        let l_0 = self.ctx.mk_add(self.tc, lhs, zero)?;
        let l_d = self.ctx.mk_add(self.tc, lhs, d_e)?;
        let h_l0_lt_ld = self.apply_order_lemma(
            &[
                "add_lt_add_of_le_of_lt",
                "Nat.add_lt_add_of_le_of_lt",
                "Int.add_lt_add_of_le_of_lt",
            ],
            &[lhs, lhs, zero, d_e, refl_l, h_0_lt_d],
        )?;
        self.transport_ineq(IneqKind::Lt, l_0, l_d, h_l0_lt_ld, lhs, l_d)
    }

    fn prove_const_offset_le(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        delta: i128,
    ) -> Result<ExprId, SolveError> {
        if delta == 0 {
            let refl_l =
                self.apply_order_lemma(&["le_refl", "Nat.le_refl", "Int.le_refl"], &[lhs])?;
            return self.transport_ineq(IneqKind::Le, lhs, lhs, refl_l, lhs, rhs);
        }
        let zero = self.ctx.mk_int_const(self.tc, 0)?;
        let d_e = self.ctx.mk_int_const(self.tc, delta)?;
        let h_0_le_d = self.prove_zero_le_nonneg(delta)?;
        let refl_l = self.apply_order_lemma(&["le_refl", "Nat.le_refl", "Int.le_refl"], &[lhs])?;
        let l_0 = self.ctx.mk_add(self.tc, lhs, zero)?;
        let l_d = self.ctx.mk_add(self.tc, lhs, d_e)?;
        let sum_pf = self.apply_order_lemma(
            &["add_le_add", "Nat.add_le_add", "Int.add_le_add"],
            &[lhs, lhs, zero, d_e, refl_l, h_0_le_d],
        )?;
        self.transport_ineq(IneqKind::Le, l_0, l_d, sum_pf, lhs, rhs)
    }

    fn prove_zero_le_nonneg(&mut self, c: i128) -> Result<ExprId, SolveError> {
        let zero = self.ctx.mk_int_const(self.tc, 0)?;
        if c == 0 {
            return self.apply_order_lemma(&["le_refl", "Nat.le_refl", "Int.le_refl"], &[zero]);
        }
        if self.ctx.carrier_name.as_deref() == Some("Nat") {
            let target = self.ctx.mk_int_const(self.tc, c)?;
            if let Ok(pf) = self.apply_order_lemma(&["Nat.zero_le"], &[target]) {
                return Ok(pf);
            }
        }
        let h_lt = self.prove_zero_lt_pos(c)?;
        let target = self.ctx.mk_int_const(self.tc, c)?;
        self.apply_order_lemma(
            &["le_of_lt", "Nat.le_of_lt", "Int.le_of_lt"],
            &[zero, target, h_lt],
        )
    }

    fn build_nonneg_lin_expr(&mut self, coeffs: &[i128], cst: i128) -> Result<ExprId, SolveError> {
        if cst < 0 || coeffs.iter().any(|&c| c < 0) {
            return Err(SolveError::new(
                "negative excess on non-ring semiring carrier",
            ));
        }
        let mut acc: Option<ExprId> = None;
        for (i, &c) in coeffs.iter().enumerate() {
            if c == 0 {
                continue;
            }
            let v = self.vars[i];
            let term = if c == 1 {
                v
            } else {
                let ce = self.ctx.mk_int_const(self.tc, c)?;
                self.ctx.mk_mul(self.tc, ce, v)?
            };
            acc = Some(match acc {
                None => term,
                Some(prev) => self.ctx.mk_add(self.tc, prev, term)?,
            });
        }
        if cst > 0 || acc.is_none() {
            let ke = self.ctx.mk_int_const(self.tc, cst)?;
            acc = Some(match acc {
                None => ke,
                Some(prev) => self.ctx.mk_add(self.tc, prev, ke)?,
            });
        }
        Ok(acc.unwrap())
    }

    fn transport_ineq(
        &mut self,
        kind: IneqKind,
        src_l: ExprId,
        src_r: ExprId,
        src_pf: ExprId,
        dst_l: ExprId,
        dst_r: ExprId,
    ) -> Result<ExprId, SolveError> {
        if src_l == dst_l && src_r == dst_r {
            return Ok(src_pf);
        }
        let pred_fn = self.resolve_pred_fn(kind)?;
        let src_prop = self.tc.tc.exprs.mk_app_many(pred_fn, &[src_l, src_r]);
        let dst_prop = self.tc.tc.exprs.mk_app_many(pred_fn, &[dst_l, dst_r]);
        if self.tc.is_def_eq_open(src_prop, dst_prop).unwrap_or(false) {
            return Ok(src_pf);
        }
        let eq_l = self.prove_ring_eq_open(src_l, dst_l)?;
        let eq_r = self.prove_ring_eq_open(src_r, dst_r)?;
        let prop_sort = self
            .tc
            .tc
            .exprs
            .mk_sort(&self.tc.tc.levels, LevelArena::ZERO);
        let one = self.tc.tc.levels.mk_succ(LevelArena::ZERO);
        let fn_ty = self
            .tc
            .tc
            .exprs
            .mk_pi(0, BinderInfo::Default, self.ctx.ty, prop_sort);
        let u_fn = self
            .tc
            .ensure_sort_open(fn_ty)
            .map_err(|e| SolveError::new(format!("pred fn sort: {e}")))?;
        let sp_f = CongrSpec {
            u_a: self.eq_u,
            u_b: u_fn,
            ty_a: self.ctx.ty,
            ty_b: fn_ty,
        };
        let hf = mk_congr_arg(self.tc, &sp_f, src_l, dst_l, pred_fn, eq_l)?;
        let sp_p = CongrSpec {
            u_a: self.eq_u,
            u_b: one,
            ty_a: self.ctx.ty,
            ty_b: prop_sort,
        };
        let f_sl = self.tc.tc.exprs.mk_app(pred_fn, src_l);
        let f_dl = self.tc.tc.exprs.mk_app(pred_fn, dst_l);
        let prop_eq = mk_congr(self.tc, &sp_p, (f_sl, f_dl, hf), (src_r, dst_r, eq_r))?;
        mk_eq_mp(self.tc, src_prop, dst_prop, prop_eq, src_pf)
    }

    fn prove_ring_eq_open(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SolveError> {
        if a == b || self.tc.is_def_eq_open(a, b).unwrap_or(false) {
            return mk_eq_refl(self.tc, self.eq_u, self.ctx.ty, a);
        }
        let eq_c = mk_const_open(self.tc, "Eq", &[self.eq_u])?;
        let goal_open = self.tc.tc.exprs.mk_app_many(eq_c, &[self.ctx.ty, a, b]);
        let goal_bvar = self.tc.close_to_bvars(goal_open);
        let mut ring_hyps = Vec::new();
        if let Some(cr) = self.ctx.comm_ring_inst
            && let Ok(cr_ty) = self.tc.infer_open(cr)
        {
            ring_hyps.push(HypEntry {
                name: None,
                expr: self.tc.close_to_bvars(cr),
                ty: self.tc.close_to_bvars(cr_ty),
            });
        }
        let pf_bvar = prove_ring(self.tc, self.heap, goal_bvar, &ring_hyps)?;
        Ok(self.tc.open_bvars(pf_bvar))
    }

    fn resolve_pred_fn(&mut self, kind: IneqKind) -> Result<ExprId, SolveError> {
        match kind {
            IneqKind::Le => {
                if let Some(p) = self.le_pred {
                    return Ok(p);
                }
            }
            IneqKind::Lt => {
                if let Some(p) = self.lt_pred {
                    return Ok(p);
                }
            }
        }
        let (cls, op, prim_suffix) = match kind {
            IneqKind::Le => ("LE", "LE.le", "le"),
            IneqKind::Lt => ("LT", "LT.lt", "lt"),
        };
        if let Some(ref cn) = self.ctx.carrier_name {
            for inst_nm in [format!("{cn}.inst{cls}"), format!("inst{cls}{cn}")] {
                if let (Some(iid), Some(oid)) = (
                    lookup_const(self.tc.tc.env, &inst_nm),
                    lookup_const(self.tc.tc.env, op),
                ) {
                    let inst = self.tc.tc.exprs.mk_const(&self.tc.tc.levels, iid, &[]);
                    let f = self
                        .tc
                        .tc
                        .exprs
                        .mk_const(&self.tc.tc.levels, oid, &[self.ctx.u]);
                    return Ok(self.tc.tc.exprs.mk_app_many(f, &[self.ctx.ty, inst]));
                }
            }
            if let Some(pid) = lookup_const(self.tc.tc.env, &format!("{cn}.{prim_suffix}")) {
                return Ok(self.tc.tc.exprs.mk_const(&self.tc.tc.levels, pid, &[]));
            }
        }
        if let Some(lo) = self.ctx.linear_order_inst
            && let Some(oid) = lookup_const(self.tc.tc.env, op)
            && let Some(proj) = self.project_order_inst(lo, cls)
        {
            let f = self
                .tc
                .tc
                .exprs
                .mk_const(&self.tc.tc.levels, oid, &[self.ctx.u]);
            return Ok(self.tc.tc.exprs.mk_app_many(f, &[self.ctx.ty, proj]));
        }
        Err(SolveError::new("missing inequality predicate on carrier"))
    }

    fn project_order_inst(&mut self, lo: ExprId, dst_cls: &str) -> Option<ExprId> {
        let lo_ty = self.tc.infer_open(lo).ok()?;
        let mut a = Vec::new();
        let h = self.tc.tc.exprs.unfold_apps(lo_ty, &mut a);
        let ExprKind::Const(cid, _) = self.tc.tc.exprs.kind(h) else {
            return None;
        };
        let src = self.tc.tc.env.names.display(cid);
        if src == dst_cls {
            return Some(lo);
        }
        let chains: &[&[&str]] = &[
            &[
                "LinearOrderedRing.toLinearOrderedAddCommGroup",
                "LinearOrderedAddCommGroup.toLinearOrder",
                "LinearOrder.toPartialOrder",
                "PartialOrder.toPreorder",
                "Preorder.toLE",
            ],
            &[
                "LinearOrderedRing.toLinearOrderedAddCommGroup",
                "LinearOrderedAddCommGroup.toLinearOrder",
                "LinearOrder.toPartialOrder",
                "PartialOrder.toPreorder",
                "Preorder.toLT",
            ],
            &[
                "LinearOrder.toPartialOrder",
                "PartialOrder.toPreorder",
                "Preorder.toLE",
            ],
            &[
                "LinearOrder.toPartialOrder",
                "PartialOrder.toPreorder",
                "Preorder.toLT",
            ],
        ];
        let start_prefix = format!("{src}.");
        let end_suffix = format!(".to{dst_cls}");
        for ch in chains {
            if let Some(si) = ch.iter().position(|s| s.starts_with(&start_prefix))
                && let Some(ei) = ch.iter().position(|s| s.ends_with(&end_suffix))
                && si <= ei
            {
                let mut cur = lo;
                for &step in &ch[si..=ei] {
                    let id = lookup_const(self.tc.tc.env, step)?;
                    let f = self
                        .tc
                        .tc
                        .exprs
                        .mk_const(&self.tc.tc.levels, id, &[self.ctx.u]);
                    cur = self.tc.tc.exprs.mk_app_many(f, &[self.ctx.ty, cur]);
                }
                return Some(cur);
            }
        }
        let direct = format!("{src}.to{dst_cls}");
        let id = lookup_const(self.tc.tc.env, &direct)?;
        let f = self
            .tc
            .tc
            .exprs
            .mk_const(&self.tc.tc.levels, id, &[self.ctx.u]);
        Some(self.tc.tc.exprs.mk_app_many(f, &[self.ctx.ty, lo]))
    }

    fn apply_order_lemma(
        &mut self,
        names: &[&str],
        explicit_args: &[ExprId],
    ) -> Result<ExprId, SolveError> {
        for &name in names {
            if let Some(pf) = self.try_order_lemma_single(name, explicit_args) {
                return Ok(pf);
            }
        }
        Err(SolveError::new(format!(
            "missing order lemma among `{}`",
            names.join(", ")
        )))
    }

    fn try_order_lemma_single(&mut self, dotted: &str, explicit_args: &[ExprId]) -> Option<ExprId> {
        let id = lookup_const(self.tc.tc.env, dotted)?;
        let info = self.tc.tc.env.get(id)?.clone();
        let sig = self
            .tc
            .tc
            .env
            .get_sig_meta(id)
            .map(|m| m.params.clone())
            .unwrap_or_default();
        let us = vec![self.ctx.u; info.level_params.len()];
        let mut cur = self.tc.tc.exprs.mk_const(&self.tc.tc.levels, id, &us);
        let mut cur_ty = self.tc.infer_open(cur).ok()?;
        let mut idx = 0usize;
        let mut slot_idx = 0usize;
        while idx < explicit_args.len()
            || sig
                .get(slot_idx)
                .is_some_and(|p| p.bi != BinderInfo::Default)
            || matches!(self.tc.tc.exprs.kind(cur_ty), ExprKind::Pi(_, _, d, _) if matches!(self.tc.tc.exprs.kind(d), ExprKind::Sort(_)) || (d != self.ctx.ty && self.resolve_order_inst_arg(d).is_some()))
        {
            cur_ty = self.tc.whnf_open(cur_ty).ok()?;
            let ExprKind::Pi(_, raw_bi, dom, body) = self.tc.tc.exprs.kind(cur_ty) else {
                break;
            };
            let bi = sig.get(slot_idx).map_or(raw_bi, |p| p.bi);
            slot_idx += 1;
            let arg = match bi {
                BinderInfo::Implicit | BinderInfo::StrictImplicit => {
                    if matches!(self.tc.tc.exprs.kind(dom), ExprKind::Sort(_)) {
                        self.ctx.ty
                    } else if idx < explicit_args.len() {
                        let a = explicit_args[idx];
                        idx += 1;
                        a
                    } else {
                        break;
                    }
                }
                BinderInfo::InstImplicit => self.resolve_order_inst_arg(dom)?,
                BinderInfo::Default => {
                    if matches!(self.tc.tc.exprs.kind(dom), ExprKind::Sort(_)) {
                        self.ctx.ty
                    } else if dom != self.ctx.ty
                        && let Some(inst) = self.resolve_order_inst_arg(dom)
                    {
                        inst
                    } else if idx < explicit_args.len() {
                        let a = explicit_args[idx];
                        idx += 1;
                        a
                    } else {
                        break;
                    }
                }
            };
            cur = self.tc.tc.exprs.mk_app(cur, arg);
            let inst_ty = self.tc.tc.exprs.instantiate1(body, arg);
            cur_ty = self.tc.tc.exprs.materialize_subst(inst_ty);
        }
        (idx == explicit_args.len() && self.tc.infer_open(cur).is_ok()).then_some(cur)
    }

    fn resolve_order_inst_arg(&mut self, dom: ExprId) -> Option<ExprId> {
        let mut a = Vec::new();
        let h = self.tc.tc.exprs.unfold_apps(dom, &mut a);
        let ExprKind::Const(cid, _) = self.tc.tc.exprs.kind(h) else {
            return None;
        };
        let cls = self.tc.tc.env.names.display(cid);
        if let Some(lo) = self.ctx.linear_order_inst
            && let Some(p) = self.project_order_inst(lo, &cls)
            && self
                .tc
                .infer_open(p)
                .is_ok_and(|t| self.tc.is_def_eq_open(t, dom).unwrap_or(false))
        {
            return Some(p);
        }
        if let Some(ref cn) = self.ctx.carrier_name {
            for cand in [format!("{cn}.inst{cls}"), format!("inst{cls}{cn}")] {
                if let Some(id) = lookup_const(self.tc.tc.env, &cand) {
                    let e = self.tc.tc.exprs.mk_const(&self.tc.tc.levels, id, &[]);
                    if self
                        .tc
                        .infer_open(e)
                        .is_ok_and(|t| self.tc.is_def_eq_open(t, dom).unwrap_or(false))
                    {
                        return Some(e);
                    }
                }
            }
        }
        None
    }
}

fn prune_dominated_rows(mut rows: Vec<FmRow>) -> Vec<FmRow> {
    rows.sort_by_key(|r| r.origins.len());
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

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

fn match_ineq_open(
    tc: &mut ScopedTcSession<'_>,
    e_open: ExprId,
) -> Option<(IneqKind, ExprId, ExprId, ExprId)> {
    if let Some(m) = match_ineq_raw(tc, e_open) {
        return Some(m);
    }
    let w = tc.whnf_open(e_open).ok()?;
    match_ineq_raw(tc, w)
}

fn match_ineq_raw(
    tc: &mut ScopedTcSession<'_>,
    e: ExprId,
) -> Option<(IneqKind, ExprId, ExprId, ExprId)> {
    let mut args = Vec::new();
    let head = tc.tc.exprs.unfold_apps(e, &mut args);
    let ExprKind::Const(cname, _) = tc.tc.exprs.kind(head) else {
        return None;
    };
    let hstr = tc.tc.env.names.display(cname);
    match (hstr.as_str(), args.as_slice()) {
        ("LE.le", [ty, _, l, r]) => Some((IneqKind::Le, *ty, *l, *r)),
        ("LT.lt", [ty, _, l, r]) => Some((IneqKind::Lt, *ty, *l, *r)),
        ("GE.ge", [ty, _, l, r]) => Some((IneqKind::Le, *ty, *r, *l)),
        ("GT.gt", [ty, _, l, r]) => Some((IneqKind::Lt, *ty, *r, *l)),
        ("Nat.le", [l, r]) => {
            let ty = tc
                .tc
                .exprs
                .mk_const(&tc.tc.levels, lookup_const(tc.tc.env, "Nat")?, &[]);
            Some((IneqKind::Le, ty, *l, *r))
        }
        ("Nat.lt", [l, r]) => {
            let ty = tc
                .tc
                .exprs
                .mk_const(&tc.tc.levels, lookup_const(tc.tc.env, "Nat")?, &[]);
            Some((IneqKind::Lt, ty, *l, *r))
        }
        ("Int.le", [l, r]) => {
            let ty = tc
                .tc
                .exprs
                .mk_const(&tc.tc.levels, lookup_const(tc.tc.env, "Int")?, &[]);
            Some((IneqKind::Le, ty, *l, *r))
        }
        ("Int.lt", [l, r]) => {
            let ty = tc
                .tc
                .exprs
                .mk_const(&tc.tc.levels, lookup_const(tc.tc.env, "Int")?, &[]);
            Some((IneqKind::Lt, ty, *l, *r))
        }
        _ => None,
    }
}

fn detect_carrier_from_hyps(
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

fn mk_false_elim_goal(
    tc: &mut ScopedTcSession<'_>,
    goal: ExprId,
    false_pf: ExprId,
) -> Result<ExprId, SolveError> {
    let u = tc
        .ensure_sort_open(goal)
        .map_err(|e| SolveError::new(format!("False.elim goal sort: {e}")))?;
    if let Some(id) = lookup_const(tc.tc.env, "False.elim") {
        let c = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[goal, false_pf]));
    }
    let rec = mk_const_open(tc, "False.rec", &[u])?;
    let false_ty = mk_const_open(tc, "False", &[])?;
    let goal_1 = tc.tc.exprs.lift_loose_bvars(goal, 0, 1);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, false_ty, goal_1);
    Ok(tc.tc.exprs.mk_app_many(rec, &[motive, false_pf]))
}
