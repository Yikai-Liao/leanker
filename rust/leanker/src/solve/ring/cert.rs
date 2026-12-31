// SPDX-License-Identifier: BSD-2-Clause

use super::engine::RingEngine;
use super::poly::{HPoly, PolyId};
use crate::solve::SolveError;
use crate::syntax::expr::ExprId;

impl RingEngine<'_, '_> {
    pub(super) fn prove_lit_eq_binary_const(
        &mut self,
        lit_e: ExprId,
        c: i128,
        bin_e: ExprId,
    ) -> Result<ExprId, SolveError> {
        if lit_e == bin_e || self.tc.is_def_eq_open(lit_e, bin_e).unwrap_or(false) {
            return self.refl(lit_e);
        }
        if c >= 2 {
            let one = self.const_expr(1)?;
            let prev_bin = self.const_expr(c - 1)?;
            let prev_plus_1 = self.ctx.mk_add(self.tc, prev_bin, one)?;
            if self.tc.is_def_eq_open(lit_e, prev_plus_1).unwrap_or(false) {
                let r = self.refl(lit_e)?;
                let (_, _, step) = self.const_add(c - 1, prev_bin, 1, one)?;
                return self.trans(lit_e, prev_plus_1, bin_e, r, step);
            }
        }
        Err(SolveError::new(format!(
            "cannot equate scalar literal `{c}` with binary ring constant"
        )))
    }

    pub(super) fn horner_add(
        &mut self,
        p1: PolyId,
        e1: ExprId,
        p2: PolyId,
        e2: ExprId,
    ) -> Result<(PolyId, ExprId, ExprId), SolveError> {
        let lhs = self.ctx.mk_add(self.tc, e1, e2)?;
        match (self.polys[p1 as usize], self.polys[p2 as usize]) {
            (HPoly::Const(0), _) => {
                let pf = self.lemma(&["zero_add", "Nat.zero_add", "Int.zero_add"], &[e2])?;
                Ok((p2, e2, pf))
            }
            (_, HPoly::Const(0)) => {
                let pf = self.lemma(&["add_zero", "Nat.add_zero", "Int.add_zero"], &[e1])?;
                Ok((p1, e1, pf))
            }
            (HPoly::Const(c1), HPoly::Const(c2)) => self.const_add(c1, e1, c2, e2),
            (
                HPoly::Horner {
                    p: a1_edge,
                    v: v1,
                    q: b1_edge,
                },
                HPoly::Horner {
                    p: a2_edge,
                    v: v2,
                    q: b2_edge,
                },
            ) if v1 == v2 => {
                let v = v1;
                let x = self.atoms[v];
                let a1 = self.load_poly(&a1_edge);
                let b1 = self.load_poly(&b1_edge);
                let a2 = self.load_poly(&a2_edge);
                let b2 = self.load_poly(&b2_edge);
                let a1e = self.poly_expr(a1)?;
                let b1e = self.poly_expr(b1)?;
                let a2e = self.poly_expr(a2)?;
                let b2e = self.poly_expr(b2)?;
                let a1x = self.ctx.mk_mul(self.tc, a1e, x)?;
                let a2x = self.ctx.mk_mul(self.tc, a2e, x)?;
                let rearrange = self.prove_add_add_comm(a1x, b1e, a2x, b2e)?;
                let a1_a2 = self.ctx.mk_add(self.tc, a1e, a2e)?;
                let b1_b2 = self.ctx.mk_add(self.tc, b1e, b2e)?;
                let a1a2_x = self.ctx.mk_mul(self.tc, a1_a2, x)?;
                let sum_ax = self.ctx.mk_add(self.tc, a1x, a2x)?;
                let mid1 = self.ctx.mk_add(self.tc, sum_ax, b1_b2)?;
                let mid2 = self.ctx.mk_add(self.tc, a1a2_x, b1_b2)?;
                let rd = self.lemma(
                    &[
                        "right_distrib",
                        "add_mul",
                        "Nat.right_distrib",
                        "Int.add_mul",
                    ],
                    &[a1e, a2e, x],
                )?;
                let rd_sym = self.symm(a1a2_x, sum_ax, rd)?;
                let add_fn = self.ctx.add_fn.unwrap();
                let refl_b = self.refl(b1_b2)?;
                let step2 =
                    self.congr_bin(add_fn, (sum_ax, a1a2_x, rd_sym), (b1_b2, b1_b2, refl_b))?;
                let p12 = self.trans(lhs, mid1, mid2, rearrange, step2)?;
                let (ap, ae, apf) = self.horner_add(a1, a1e, a2, a2e)?;
                let (bp, be, bpf) = self.horner_add(b1, b1e, b2, b2e)?;
                let mul_fn = self.ctx.mul_fn.unwrap();
                let refl_x = self.refl(x)?;
                let ax_pf = self.congr_bin(mul_fn, (a1_a2, ae, apf), (x, x, refl_x))?;
                let ae_x = self.ctx.mk_mul(self.tc, ae, x)?;
                let mid3 = self.ctx.mk_add(self.tc, ae_x, be)?;
                let step3 = self.congr_bin(add_fn, (a1a2_x, ae_x, ax_pf), (b1_b2, be, bpf))?;
                let p13 = self.trans(lhs, mid2, mid3, p12, step3)?;
                self.mk_horner_clean((ap, ae), v, (bp, be), (lhs, p13))
            }
            (
                HPoly::Horner {
                    p: a1_edge,
                    v: v1,
                    q: b1_edge,
                },
                _,
            ) if self.top_var(p2).is_none_or(|v2| v1 < v2) => {
                let x1 = self.atoms[v1];
                let a1 = self.load_poly(&a1_edge);
                let b1 = self.load_poly(&b1_edge);
                let a1e = self.poly_expr(a1)?;
                let b1e = self.poly_expr(b1)?;
                let a1x = self.ctx.mk_mul(self.tc, a1e, x1)?;
                let assoc = self.lemma(
                    &["add_assoc", "Nat.add_assoc", "Int.add_assoc"],
                    &[a1x, b1e, e2],
                )?;
                let b1_e2 = self.ctx.mk_add(self.tc, b1e, e2)?;
                let mid = self.ctx.mk_add(self.tc, a1x, b1_e2)?;
                let (bp, be, bpf) = self.horner_add(b1, b1e, p2, e2)?;
                let add_fn = self.ctx.add_fn.unwrap();
                let refl_ax = self.refl(a1x)?;
                let cong = self.congr_bin(add_fn, (a1x, a1x, refl_ax), (b1_e2, be, bpf))?;
                let out_e = self.ctx.mk_add(self.tc, a1x, be)?;
                let pf = self.trans(lhs, mid, out_e, assoc, cong)?;
                Ok((self.mk_horner_poly(a1, v1, bp), out_e, pf))
            }
            _ => {
                let comm = self.lemma(&["add_comm", "Nat.add_comm", "Int.add_comm"], &[e1, e2])?;
                let swapped = self.ctx.mk_add(self.tc, e2, e1)?;
                let (rp, re, rpf) = self.horner_add(p2, e2, p1, e1)?;
                let pf = self.trans(lhs, swapped, re, comm, rpf)?;
                Ok((rp, re, pf))
            }
        }
    }

    pub(super) fn mk_horner_clean(
        &mut self,
        (ap, ae): (PolyId, ExprId),
        v: usize,
        (bp, be): (PolyId, ExprId),
        (orig_lhs, pf_to_aex_be): (ExprId, ExprId),
    ) -> Result<(PolyId, ExprId, ExprId), SolveError> {
        let x = self.atoms[v];
        let aex = self.ctx.mk_mul(self.tc, ae, x)?;
        let cur = self.ctx.mk_add(self.tc, aex, be)?;
        if matches!(self.polys[ap as usize], HPoly::Const(0)) {
            let zm = self.lemma(&["zero_mul", "Nat.zero_mul", "Int.zero_mul"], &[x])?;
            let zero_e = self.const_expr(0)?;
            let add_fn = self.ctx.add_fn.unwrap();
            let refl_b = self.refl(be)?;
            let s1 = self.congr_bin(add_fn, (aex, zero_e, zm), (be, be, refl_b))?;
            let zero_be = self.ctx.mk_add(self.tc, zero_e, be)?;
            let za = self.lemma(&["zero_add", "Nat.zero_add", "Int.zero_add"], &[be])?;
            let collapse = self.trans(cur, zero_be, be, s1, za)?;
            let pf = self.trans(orig_lhs, cur, be, pf_to_aex_be, collapse)?;
            Ok((bp, be, pf))
        } else {
            Ok((self.mk_horner_poly(ap, v, bp), cur, pf_to_aex_be))
        }
    }

    pub(super) fn horner_neg(
        &mut self,
        p: PolyId,
        e: ExprId,
    ) -> Result<(PolyId, ExprId, ExprId), SolveError> {
        let lhs = self.ctx.mk_neg(self.tc, e)?;
        match self.polys[p as usize] {
            HPoly::Const(0) => {
                let z = self.const_expr(0)?;
                let pf = self.prove_neg_zero(z)?;
                Ok((self.zero_poly, z, pf))
            }
            HPoly::Const(cv) => {
                let neg_cv = cv
                    .checked_neg()
                    .ok_or_else(|| SolveError::new("ring i128 neg overflow"))?;
                let target = self.const_expr(neg_cv)?;
                let neg_p = self.mk_const_poly(neg_cv);
                if cv > 0 {
                    let r = self.refl(lhs)?;
                    Ok((neg_p, target, r))
                } else {
                    let nn = self.lemma(&["neg_neg", "Int.neg_neg"], &[target])?;
                    Ok((neg_p, target, nn))
                }
            }
            HPoly::Horner {
                p: a_edge,
                v,
                q: b_edge,
            } => {
                let x = self.atoms[v];
                let a = self.load_poly(&a_edge);
                let b = self.load_poly(&b_edge);
                let ae = self.poly_expr(a)?;
                let be = self.poly_expr(b)?;
                let ax = self.ctx.mk_mul(self.tc, ae, x)?;
                let na_nb = self.prove_neg_add(ax, be)?;
                let neg_ax = self.ctx.mk_neg(self.tc, ax)?;
                let neg_b = self.ctx.mk_neg(self.tc, be)?;
                let mid1 = self.ctx.mk_add(self.tc, neg_ax, neg_b)?;
                let neg_a = self.ctx.mk_neg(self.tc, ae)?;
                let neg_a_x = self.ctx.mk_mul(self.tc, neg_a, x)?;
                let nm = self.prove_neg_mul_left(ae, x)?;
                let add_fn = self.ctx.add_fn.unwrap();
                let refl_nb = self.refl(neg_b)?;
                let s2 = self.congr_bin(add_fn, (neg_ax, neg_a_x, nm), (neg_b, neg_b, refl_nb))?;
                let mid2 = self.ctx.mk_add(self.tc, neg_a_x, neg_b)?;
                let p12 = self.trans(lhs, mid1, mid2, na_nb, s2)?;
                let (ap, ane, apf) = self.horner_neg(a, ae)?;
                let (bp, bne, bpf) = self.horner_neg(b, be)?;
                let mul_fn = self.ctx.mul_fn.unwrap();
                let refl_x = self.refl(x)?;
                let ax_pf = self.congr_bin(mul_fn, (neg_a, ane, apf), (x, x, refl_x))?;
                let ane_x = self.ctx.mk_mul(self.tc, ane, x)?;
                let out_e = self.ctx.mk_add(self.tc, ane_x, bne)?;
                let s3 = self.congr_bin(add_fn, (neg_a_x, ane_x, ax_pf), (neg_b, bne, bpf))?;
                let pf = self.trans(lhs, mid2, out_e, p12, s3)?;
                Ok((self.mk_horner_poly(ap, v, bp), out_e, pf))
            }
        }
    }

    pub(super) fn horner_mul(
        &mut self,
        p1: PolyId,
        e1: ExprId,
        p2: PolyId,
        e2: ExprId,
    ) -> Result<(PolyId, ExprId, ExprId), SolveError> {
        let lhs = self.ctx.mk_mul(self.tc, e1, e2)?;
        match (self.polys[p1 as usize], self.polys[p2 as usize]) {
            (HPoly::Const(0), _) => {
                let z = self.const_expr(0)?;
                let pf = self.lemma(&["zero_mul", "Nat.zero_mul", "Int.zero_mul"], &[e2])?;
                Ok((self.zero_poly, z, pf))
            }
            (_, HPoly::Const(0)) => {
                let z = self.const_expr(0)?;
                let pf = self.lemma(&["mul_zero", "Nat.mul_zero", "Int.mul_zero"], &[e1])?;
                Ok((self.zero_poly, z, pf))
            }
            (HPoly::Const(1), _) => {
                let pf = self.lemma(&["one_mul", "Nat.one_mul", "Int.one_mul"], &[e2])?;
                Ok((p2, e2, pf))
            }
            (_, HPoly::Const(1)) => {
                let pf = self.lemma(&["mul_one", "Nat.mul_one", "Int.mul_one"], &[e1])?;
                Ok((p1, e1, pf))
            }
            (HPoly::Const(c1), HPoly::Const(c2)) => self.const_mul(c1, e1, c2, e2),
            (
                HPoly::Horner {
                    p: a1_edge,
                    v: v1,
                    q: b1_edge,
                },
                _,
            ) if self.top_var(p2).is_none_or(|v2| v1 <= v2) => {
                let v = v1;
                let x = self.atoms[v];
                let a1 = self.load_poly(&a1_edge);
                let b1 = self.load_poly(&b1_edge);
                let a1e = self.poly_expr(a1)?;
                let b1e = self.poly_expr(b1)?;
                let a1x = self.ctx.mk_mul(self.tc, a1e, x)?;
                let rd = self.lemma(
                    &[
                        "right_distrib",
                        "add_mul",
                        "Nat.right_distrib",
                        "Int.add_mul",
                    ],
                    &[a1x, b1e, e2],
                )?;
                let a1x_e2 = self.ctx.mk_mul(self.tc, a1x, e2)?;
                let b1_e2 = self.ctx.mk_mul(self.tc, b1e, e2)?;
                let mid1 = self.ctx.mk_add(self.tc, a1x_e2, b1_e2)?;
                let mrc = self.prove_mul_right_comm(a1e, x, e2)?;
                let a1_e2 = self.ctx.mk_mul(self.tc, a1e, e2)?;
                let a1e2_x = self.ctx.mk_mul(self.tc, a1_e2, x)?;
                let add_fn = self.ctx.add_fn.unwrap();
                let refl_b = self.refl(b1_e2)?;
                let s2 = self.congr_bin(add_fn, (a1x_e2, a1e2_x, mrc), (b1_e2, b1_e2, refl_b))?;
                let mid2 = self.ctx.mk_add(self.tc, a1e2_x, b1_e2)?;
                let p12 = self.trans(lhs, mid1, mid2, rd, s2)?;

                let (ap, ae, apf) = self.horner_mul(a1, a1e, p2, e2)?;
                let (bp, be, bpf) = self.horner_mul(b1, b1e, p2, e2)?;
                let mul_fn = self.ctx.mul_fn.unwrap();
                let refl_x = self.refl(x)?;
                let ax_pf = self.congr_bin(mul_fn, (a1_e2, ae, apf), (x, x, refl_x))?;
                let ae_x = self.ctx.mk_mul(self.tc, ae, x)?;
                let mid3 = self.ctx.mk_add(self.tc, ae_x, be)?;
                let s3 = self.congr_bin(add_fn, (a1e2_x, ae_x, ax_pf), (b1_e2, be, bpf))?;
                let p13 = self.trans(lhs, mid2, mid3, p12, s3)?;

                if self.top_var(bp).is_some_and(|vb| vb <= v) {
                    let zero_e = self.const_expr(0)?;
                    let aex_0 = self.ctx.mk_add(self.tc, ae_x, zero_e)?;
                    let az = self.lemma(&["add_zero", "Nat.add_zero", "Int.add_zero"], &[ae_x])?;
                    let az_sym = self.symm(aex_0, ae_x, az)?;
                    let refl_be = self.refl(be)?;
                    let lift_l =
                        self.congr_bin(add_fn, (ae_x, aex_0, az_sym), (be, be, refl_be))?;
                    let mid4 = self.ctx.mk_add(self.tc, aex_0, be)?;
                    let p14 = self.trans(lhs, mid3, mid4, p13, lift_l)?;
                    let r_aex0 = self.refl(aex_0)?;
                    let (ax0_p, ax0_e, ax0_pf) = self.mk_horner_clean(
                        (ap, ae),
                        v,
                        (self.zero_poly, zero_e),
                        (aex_0, r_aex0),
                    )?;
                    let s_clean =
                        self.congr_bin(add_fn, (aex_0, ax0_e, ax0_pf), (be, be, refl_be))?;
                    let mid5 = self.ctx.mk_add(self.tc, ax0_e, be)?;
                    let p15 = self.trans(lhs, mid4, mid5, p14, s_clean)?;
                    let (fp, fe, fpf) = self.horner_add(ax0_p, ax0_e, bp, be)?;
                    let pf = self.trans(lhs, mid5, fe, p15, fpf)?;
                    Ok((fp, fe, pf))
                } else {
                    self.mk_horner_clean((ap, ae), v, (bp, be), (lhs, p13))
                }
            }
            _ => {
                let comm = self.lemma(&["mul_comm", "Nat.mul_comm", "Int.mul_comm"], &[e1, e2])?;
                let swapped = self.ctx.mk_mul(self.tc, e2, e1)?;
                let (rp, re, rpf) = self.horner_mul(p2, e2, p1, e1)?;
                let pf = self.trans(lhs, swapped, re, comm, rpf)?;
                Ok((rp, re, pf))
            }
        }
    }
}
