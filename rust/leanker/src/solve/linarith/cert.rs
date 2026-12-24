// SPDX-License-Identifier: BSD-2-Clause

//! Linear arithmetic proof-term synthesis and certification methods.

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::solve::{
    CongrSpec, HypEntry, SolveError, lookup_const, mk_congr, mk_congr_arg, mk_const_open, mk_eq_mp,
    mk_eq_refl, prove_ring,
};
use crate::syntax::{LEVEL_ONE, LEVEL_ZERO};

use super::engine::LinEngine;
use super::simplex::{FmRow, IneqKind};

impl<'a, 'env> LinEngine<'a, 'env> {
    pub(super) fn build_weighted_sum(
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

    pub(super) fn scale_ineq(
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

    pub(super) fn combine_two_ineqs(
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

    pub(super) fn certify_le_from_weights(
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

    pub(super) fn certify_lt_from_weights(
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

    pub(super) fn cancel_common_terms_le(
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

    pub(super) fn cancel_common_terms_lt(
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

    pub(super) fn certify_contradiction_row(&mut self, row: &FmRow) -> Result<ExprId, SolveError> {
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

    pub(super) fn prove_zero_lt_pos(&mut self, c: i128) -> Result<ExprId, SolveError> {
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

    pub(super) fn prove_lt_add_pos(
        &mut self,
        lhs: ExprId,
        delta: i128,
    ) -> Result<ExprId, SolveError> {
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

    pub(super) fn prove_const_offset_le(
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

    pub(super) fn prove_zero_le_nonneg(&mut self, c: i128) -> Result<ExprId, SolveError> {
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

    pub(super) fn build_nonneg_lin_expr(
        &mut self,
        coeffs: &[i128],
        cst: i128,
    ) -> Result<ExprId, SolveError> {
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

    pub(super) fn transport_ineq(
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
        let prop_sort = self.tc.tc.mk_sort(LEVEL_ZERO);
        let one = LEVEL_ONE;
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

    pub(super) fn prove_ring_eq_open(
        &mut self,
        a: ExprId,
        b: ExprId,
    ) -> Result<ExprId, SolveError> {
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
        let pf_bvar = prove_ring(self.tc, goal_bvar, &ring_hyps)?;
        Ok(self.tc.open_bvars(pf_bvar))
    }

    pub(super) fn resolve_pred_fn(&mut self, kind: IneqKind) -> Result<ExprId, SolveError> {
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
                    let inst = self.tc.tc.mk_const(iid, &[]);
                    let f = self.tc.tc.mk_const(oid, &[self.ctx.u]);
                    return Ok(self.tc.tc.exprs.mk_app_many(f, &[self.ctx.ty, inst]));
                }
            }
            if let Some(pid) = lookup_const(self.tc.tc.env, &format!("{cn}.{prim_suffix}")) {
                return Ok(self.tc.tc.mk_const(pid, &[]));
            }
        }
        if let Some(lo) = self.ctx.linear_order_inst
            && let Some(oid) = lookup_const(self.tc.tc.env, op)
            && let Some(proj) = self.project_order_inst(lo, cls)
        {
            let f = self.tc.tc.mk_const(oid, &[self.ctx.u]);
            return Ok(self.tc.tc.exprs.mk_app_many(f, &[self.ctx.ty, proj]));
        }
        Err(SolveError::new("missing inequality predicate on carrier"))
    }

    pub(super) fn project_order_inst(&mut self, lo: ExprId, dst_cls: &str) -> Option<ExprId> {
        let lo_ty = self.tc.infer_open(lo).ok()?;
        let mut a = Vec::new();
        let h = self.tc.tc.exprs.unfold_apps(lo_ty, &mut a);
        let ExprKind::Const(cid, _) = self.tc.tc.exprs.kind(h) else {
            return None;
        };
        let src = crate::syntax::format_name(&self.tc.tc.env.names, cid);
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
                    let f = self.tc.tc.mk_const(id, &[self.ctx.u]);
                    cur = self.tc.tc.exprs.mk_app_many(f, &[self.ctx.ty, cur]);
                }
                return Some(cur);
            }
        }
        let direct = format!("{src}.to{dst_cls}");
        let id = lookup_const(self.tc.tc.env, &direct)?;
        let f = self.tc.tc.mk_const(id, &[self.ctx.u]);
        Some(self.tc.tc.exprs.mk_app_many(f, &[self.ctx.ty, lo]))
    }

    pub(super) fn apply_order_lemma(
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

    pub(super) fn try_order_lemma_single(
        &mut self,
        dotted: &str,
        explicit_args: &[ExprId],
    ) -> Option<ExprId> {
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
        let mut cur = self.tc.tc.mk_const(id, &us);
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
            cur_ty = self.tc.tc.exprs.instantiate1(body, arg);
        }
        (idx == explicit_args.len() && self.tc.infer_open(cur).is_ok()).then_some(cur)
    }

    pub(super) fn resolve_order_inst_arg(&mut self, dom: ExprId) -> Option<ExprId> {
        let mut a = Vec::new();
        let h = self.tc.tc.exprs.unfold_apps(dom, &mut a);
        let ExprKind::Const(cid, _) = self.tc.tc.exprs.kind(h) else {
            return None;
        };
        let cls = crate::syntax::format_name(&self.tc.tc.env.names, cid);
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
                    let e = self.tc.tc.mk_const(id, &[]);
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
