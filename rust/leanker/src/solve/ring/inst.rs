// SPDX-License-Identifier: BSD-2-Clause

use super::engine::RingEngine;
use super::poly::PolyId;
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::solve::{SolveError, as_eq_open, lookup_const, project_ring_class};
use crate::syntax::LevelId;

impl RingEngine<'_, '_> {
    pub(super) fn const_add(
        &mut self,
        c1: i128,
        e1: ExprId,
        c2: i128,
        e2: ExprId,
    ) -> Result<(PolyId, ExprId, ExprId), SolveError> {
        let s = c1
            .checked_add(c2)
            .ok_or_else(|| SolveError::new("ring i128 add overflow"))?;
        let out_e = self.const_expr(s)?;
        let lhs = self.ctx.mk_add(self.tc, e1, e2)?;
        if lhs == out_e || self.tc.is_def_eq_open(lhs, out_e).unwrap_or(false) {
            let r = self.refl(lhs)?;
            return Ok((self.mk_const_poly(s), out_e, r));
        }
        let pf = self.prove_binary_const_add(c1, e1, c2, e2, out_e)?;
        Ok((self.mk_const_poly(s), out_e, pf))
    }

    pub(super) fn prove_binary_const_add(
        &mut self,
        c1: i128,
        e1: ExprId,
        c2: i128,
        e2: ExprId,
        out_e: ExprId,
    ) -> Result<ExprId, SolveError> {
        let lhs = self.ctx.mk_add(self.tc, e1, e2)?;
        if c1 == 0 {
            return self.lemma(&["zero_add", "Nat.zero_add", "Int.zero_add"], &[e2]);
        }
        if c2 == 0 {
            return self.lemma(&["add_zero", "Nat.add_zero", "Int.add_zero"], &[e1]);
        }
        if c1 == -c2 {
            if c1 > 0 {
                return self.lemma(
                    &["add_neg_cancel", "add_right_neg", "Int.add_right_neg"],
                    &[e1],
                );
            }
            return self.lemma(
                &["neg_add_cancel", "add_left_neg", "Int.add_left_neg"],
                &[e2],
            );
        }
        if c1 > 0 && c2 > 0 {
            return self.prove_pos_const_add(c1, e1, c2, e2);
        }
        if c1 < 0 && c2 < 0 {
            let a = -c1;
            let b = -c2;
            let ae = self.const_expr(a)?;
            let be = self.const_expr(b)?;
            let ab = self.ctx.mk_add(self.tc, ae, be)?;
            let neg_ab = self.ctx.mk_neg(self.tc, ab)?;
            let na_nb = self.prove_neg_add(ae, be)?;
            let sym_na = self.symm(neg_ab, lhs, na_nb)?;
            let pos_pf = self.prove_pos_const_add(a, ae, b, be)?;
            let neg_fn = self.ctx.neg_fn.unwrap();
            let ab_sum = self.const_expr(a + b)?;
            let cong = self.congr_un(neg_fn, ab, ab_sum, pos_pf)?;
            return self.trans(lhs, neg_ab, out_e, sym_na, cong);
        }
        if c1 > 0 && c2 < 0 {
            let b = -c2;
            let be = self.const_expr(b)?;
            if c1 > b {
                let split = self.prove_pos_const_add(c1 - b, out_e, b, be)?;
                let sum_sb = self.ctx.mk_add(self.tc, out_e, be)?;
                let sym_split = self.symm(sum_sb, e1, split)?;
                let add_fn = self.ctx.add_fn.unwrap();
                let refl_e2 = self.refl(e2)?;
                let s1 = self.congr_bin(add_fn, (e1, sum_sb, sym_split), (e2, e2, refl_e2))?;
                let mid1 = self.ctx.mk_add(self.tc, sum_sb, e2)?;
                let assoc = self.lemma(&["add_assoc", "Int.add_assoc"], &[out_e, be, e2])?;
                let be_e2 = self.ctx.mk_add(self.tc, be, e2)?;
                let mid2 = self.ctx.mk_add(self.tc, out_e, be_e2)?;
                let p12 = self.trans(lhs, mid1, mid2, s1, assoc)?;
                let canc = self.lemma(
                    &["add_neg_cancel", "add_right_neg", "Int.add_right_neg"],
                    &[be],
                )?;
                let z = self.const_expr(0)?;
                let refl_out = self.refl(out_e)?;
                let s3 = self.congr_bin(add_fn, (out_e, out_e, refl_out), (be_e2, z, canc))?;
                let mid3 = self.ctx.mk_add(self.tc, out_e, z)?;
                let p13 = self.trans(lhs, mid2, mid3, p12, s3)?;
                let az = self.lemma(&["add_zero", "Int.add_zero"], &[out_e])?;
                return self.trans(lhs, mid3, out_e, p13, az);
            }
            let d = b - c1;
            let de = self.const_expr(d)?;
            let split = self.prove_pos_const_add(c1, e1, d, de)?;
            let sum_cd = self.ctx.mk_add(self.tc, e1, de)?;
            let sym_split = self.symm(sum_cd, be, split)?;
            let neg_fn = self.ctx.neg_fn.unwrap();
            let neg_split = self.congr_un(neg_fn, be, sum_cd, sym_split)?;
            let neg_cd = self.ctx.mk_neg(self.tc, sum_cd)?;
            let na = self.prove_neg_add(e1, de)?;
            let neg_e1 = self.ctx.mk_neg(self.tc, e1)?;
            let neg_e2_rhs = self.ctx.mk_add(self.tc, neg_e1, out_e)?;
            let e2_eq = self.trans(e2, neg_cd, neg_e2_rhs, neg_split, na)?;
            let add_fn = self.ctx.add_fn.unwrap();
            let refl_e1 = self.refl(e1)?;
            let s1 = self.congr_bin(add_fn, (e1, e1, refl_e1), (e2, neg_e2_rhs, e2_eq))?;
            let mid1 = self.ctx.mk_add(self.tc, e1, neg_e2_rhs)?;
            let assoc = self.lemma(&["add_assoc", "Int.add_assoc"], &[e1, neg_e1, out_e])?;
            let e1_ne1 = self.ctx.mk_add(self.tc, e1, neg_e1)?;
            let mid2 = self.ctx.mk_add(self.tc, e1_ne1, out_e)?;
            let sym_assoc = self.symm(mid2, mid1, assoc)?;
            let p12 = self.trans(lhs, mid1, mid2, s1, sym_assoc)?;
            let canc = self.lemma(
                &["add_neg_cancel", "add_right_neg", "Int.add_right_neg"],
                &[e1],
            )?;
            let z = self.const_expr(0)?;
            let refl_out = self.refl(out_e)?;
            let s3 = self.congr_bin(add_fn, (e1_ne1, z, canc), (out_e, out_e, refl_out))?;
            let mid3 = self.ctx.mk_add(self.tc, z, out_e)?;
            let p13 = self.trans(lhs, mid2, mid3, p12, s3)?;
            let za = self.lemma(&["zero_add", "Int.zero_add"], &[out_e])?;
            return self.trans(lhs, mid3, out_e, p13, za);
        }
        let comm = self.lemma(&["add_comm", "Int.add_comm"], &[e1, e2])?;
        let swapped = self.ctx.mk_add(self.tc, e2, e1)?;
        let rpf = self.prove_binary_const_add(c2, e2, c1, e1, out_e)?;
        self.trans(lhs, swapped, out_e, comm, rpf)
    }

    pub(super) fn prove_pos_const_add(
        &mut self,
        c1: i128,
        e1: ExprId,
        c2: i128,
        e2: ExprId,
    ) -> Result<ExprId, SolveError> {
        let lhs = self.ctx.mk_add(self.tc, e1, e2)?;
        let out_e = self.const_expr(c1 + c2)?;
        if lhs == out_e || self.tc.is_def_eq_open(lhs, out_e).unwrap_or(false) {
            return self.refl(lhs);
        }
        if c1 == 1 && c2 == 1 {
            return self.refl(lhs);
        }
        if c2 == 1 {
            if (c1 % 2) == 0 {
                return self.refl(lhs);
            }
            let h = c1 / 2;
            let he = self.const_expr(h)?;
            let hh = self.ctx.mk_add(self.tc, he, he)?;
            let one = self.const_expr(1)?;
            let assoc = self.lemma(
                &["add_assoc", "Nat.add_assoc", "Int.add_assoc"],
                &[hh, one, one],
            )?;
            let rearrange = self.prove_add_add_comm(he, he, one, one)?;
            let two = self.const_expr(2)?;
            let mid1 = self.ctx.mk_add(self.tc, hh, two)?;
            let h_1 = self.ctx.mk_add(self.tc, he, one)?;
            let mid2 = self.ctx.mk_add(self.tc, h_1, h_1)?;
            let p12 = self.trans(lhs, mid1, mid2, assoc, rearrange)?;
            let hp1_pf = self.prove_pos_const_add(h, he, 1, one)?;
            let hp1_e = self.const_expr(h + 1)?;
            let add_fn = self.ctx.add_fn.unwrap();
            let s3 = self.congr_bin(add_fn, (h_1, hp1_e, hp1_pf), (h_1, hp1_e, hp1_pf))?;
            return self.trans(lhs, mid2, out_e, p12, s3);
        }
        if c1 == 1 {
            let comm = self.lemma(&["add_comm", "Nat.add_comm", "Int.add_comm"], &[e1, e2])?;
            let sw = self.ctx.mk_add(self.tc, e2, e1)?;
            let r = self.prove_pos_const_add(c2, e2, 1, e1)?;
            return self.trans(lhs, sw, out_e, comm, r);
        }
        if (c1 % 2) != 0 {
            let even1 = c1 - 1;
            let ev1_e = self.const_expr(even1)?;
            let one = self.const_expr(1)?;
            let assoc = self.lemma(
                &["add_assoc", "Nat.add_assoc", "Int.add_assoc"],
                &[ev1_e, one, e2],
            )?;
            let one_e2 = self.ctx.mk_add(self.tc, one, e2)?;
            let mid1 = self.ctx.mk_add(self.tc, ev1_e, one_e2)?;
            let p_inc = self.prove_pos_const_add(1, one, c2, e2)?;
            let c2p1_e = self.const_expr(c2 + 1)?;
            let add_fn = self.ctx.add_fn.unwrap();
            let refl_ev = self.refl(ev1_e)?;
            let s2 = self.congr_bin(add_fn, (ev1_e, ev1_e, refl_ev), (one_e2, c2p1_e, p_inc))?;
            let mid2 = self.ctx.mk_add(self.tc, ev1_e, c2p1_e)?;
            let p12 = self.trans(lhs, mid1, mid2, assoc, s2)?;
            let rest = self.prove_pos_const_add(even1, ev1_e, c2 + 1, c2p1_e)?;
            return self.trans(lhs, mid2, out_e, p12, rest);
        }
        if (c2 % 2) != 0 {
            let even2 = c2 - 1;
            let ev2_e = self.const_expr(even2)?;
            let one = self.const_expr(1)?;
            let assoc = self.lemma(
                &["add_assoc", "Nat.add_assoc", "Int.add_assoc"],
                &[e1, ev2_e, one],
            )?;
            let e1_ev2 = self.ctx.mk_add(self.tc, e1, ev2_e)?;
            let mid1 = self.ctx.mk_add(self.tc, e1_ev2, one)?;
            let sym_assoc = self.symm(mid1, lhs, assoc)?;
            let ev_pf = self.prove_pos_const_add(c1, e1, even2, ev2_e)?;
            let sum_ev_e = self.const_expr(c1 + even2)?;
            let add_fn = self.ctx.add_fn.unwrap();
            let refl_1 = self.refl(one)?;
            let s2 = self.congr_bin(add_fn, (e1_ev2, sum_ev_e, ev_pf), (one, one, refl_1))?;
            return self.trans(lhs, mid1, out_e, sym_assoc, s2);
        }
        let h1 = c1 / 2;
        let h2 = c2 / 2;
        let h1e = self.const_expr(h1)?;
        let h2e = self.const_expr(h2)?;
        let rearrange = self.prove_add_add_comm(h1e, h1e, h2e, h2e)?;
        let h1_h2 = self.ctx.mk_add(self.tc, h1e, h2e)?;
        let mid1 = self.ctx.mk_add(self.tc, h1_h2, h1_h2)?;
        let h_pf = self.prove_pos_const_add(h1, h1e, h2, h2e)?;
        let h_out = self.const_expr(h1 + h2)?;
        let add_fn = self.ctx.add_fn.unwrap();
        let s2 = self.congr_bin(add_fn, (h1_h2, h_out, h_pf), (h1_h2, h_out, h_pf))?;
        self.trans(lhs, mid1, out_e, rearrange, s2)
    }

    pub(super) fn const_mul(
        &mut self,
        c1: i128,
        e1: ExprId,
        c2: i128,
        e2: ExprId,
    ) -> Result<(PolyId, ExprId, ExprId), SolveError> {
        let prod = c1
            .checked_mul(c2)
            .ok_or_else(|| SolveError::new("ring i128 mul overflow"))?;
        let out_e = self.const_expr(prod)?;
        let lhs = self.ctx.mk_mul(self.tc, e1, e2)?;
        if lhs == out_e || self.tc.is_def_eq_open(lhs, out_e).unwrap_or(false) {
            let r = self.refl(lhs)?;
            return Ok((self.mk_const_poly(prod), out_e, r));
        }
        let pf = self.prove_binary_const_mul(c1, e1, c2, e2, out_e)?;
        Ok((self.mk_const_poly(prod), out_e, pf))
    }

    pub(super) fn prove_binary_const_mul(
        &mut self,
        c1: i128,
        e1: ExprId,
        c2: i128,
        e2: ExprId,
        out_e: ExprId,
    ) -> Result<ExprId, SolveError> {
        let lhs = self.ctx.mk_mul(self.tc, e1, e2)?;
        if c1 == 0 {
            return self.lemma(&["zero_mul", "Nat.zero_mul", "Int.zero_mul"], &[e2]);
        }
        if c2 == 0 {
            return self.lemma(&["mul_zero", "Nat.mul_zero", "Int.mul_zero"], &[e1]);
        }
        if c1 == 1 {
            return self.lemma(&["one_mul", "Nat.one_mul", "Int.one_mul"], &[e2]);
        }
        if c2 == 1 {
            return self.lemma(&["mul_one", "Nat.mul_one", "Int.mul_one"], &[e1]);
        }
        if c1 < 0 {
            let a = -c1;
            let ae = self.const_expr(a)?;
            let nm_sym = self.prove_neg_mul_left(ae, e2)?;
            let a_e2 = self.ctx.mk_mul(self.tc, ae, e2)?;
            let neg_ae2 = self.ctx.mk_neg(self.tc, a_e2)?;
            let nm = self.symm(neg_ae2, lhs, nm_sym)?;
            let inner_out = self.const_expr(a * c2)?;
            let inner_pf = self.prove_binary_const_mul(a, ae, c2, e2, inner_out)?;
            let neg_fn = self.ctx.neg_fn.unwrap();
            let cong = self.congr_un(neg_fn, a_e2, inner_out, inner_pf)?;
            let neg_inner = self.ctx.mk_neg(self.tc, inner_out)?;
            let p12 = self.trans(lhs, neg_ae2, neg_inner, nm, cong)?;
            let inner_p = self.mk_const_poly(a * c2);
            let (_, _, npf) = self.horner_neg(inner_p, inner_out)?;
            return self.trans(lhs, neg_inner, out_e, p12, npf);
        }
        if c2 < 0 {
            let comm = self.lemma(&["mul_comm", "Int.mul_comm"], &[e1, e2])?;
            let sw = self.ctx.mk_mul(self.tc, e2, e1)?;
            let r = self.prove_binary_const_mul(c2, e2, c1, e1, out_e)?;
            return self.trans(lhs, sw, out_e, comm, r);
        }
        if (c1 % 2) == 0 {
            let h = c1 / 2;
            let he = self.const_expr(h)?;
            let rd = self.lemma(
                &[
                    "right_distrib",
                    "add_mul",
                    "Nat.right_distrib",
                    "Int.add_mul",
                ],
                &[he, he, e2],
            )?;
            let h_e2 = self.ctx.mk_mul(self.tc, he, e2)?;
            let mid1 = self.ctx.mk_add(self.tc, h_e2, h_e2)?;
            let h_out = self.const_expr(h * c2)?;
            let h_pf = self.prove_binary_const_mul(h, he, c2, e2, h_out)?;
            let add_fn = self.ctx.add_fn.unwrap();
            let s2 = self.congr_bin(add_fn, (h_e2, h_out, h_pf), (h_e2, h_out, h_pf))?;
            return self.trans(lhs, mid1, out_e, rd, s2);
        }
        let even1 = c1 - 1;
        let ev1_e = self.const_expr(even1)?;
        let one = self.const_expr(1)?;
        let rd = self.lemma(
            &[
                "right_distrib",
                "add_mul",
                "Nat.right_distrib",
                "Int.add_mul",
            ],
            &[ev1_e, one, e2],
        )?;
        let ev_e2 = self.ctx.mk_mul(self.tc, ev1_e, e2)?;
        let one_e2 = self.ctx.mk_mul(self.tc, one, e2)?;
        let mid1 = self.ctx.mk_add(self.tc, ev_e2, one_e2)?;
        let ev_out = self.const_expr(even1 * c2)?;
        let ev_pf = self.prove_binary_const_mul(even1, ev1_e, c2, e2, ev_out)?;
        let om = self.lemma(&["one_mul", "Nat.one_mul", "Int.one_mul"], &[e2])?;
        let add_fn = self.ctx.add_fn.unwrap();
        let s2 = self.congr_bin(add_fn, (ev_e2, ev_out, ev_pf), (one_e2, e2, om))?;
        let mid2 = self.ctx.mk_add(self.tc, ev_out, e2)?;
        let p12 = self.trans(lhs, mid1, mid2, rd, s2)?;
        let add_pf = self.prove_pos_const_add(even1 * c2, ev_out, c2, e2)?;
        self.trans(lhs, mid2, out_e, p12, add_pf)
    }

    pub(super) fn prove_add_add_comm(
        &mut self,
        a: ExprId,
        b: ExprId,
        c: ExprId,
        d: ExprId,
    ) -> Result<ExprId, SolveError> {
        if let Ok(pf) = self.lemma(&["add_add_add_comm"], &[a, b, c, d]) {
            return Ok(pf);
        }
        let add_fn = self.ctx.add_fn.unwrap();
        let ab = self.ctx.mk_add(self.tc, a, b)?;
        let cd = self.ctx.mk_add(self.tc, c, d)?;
        let ac = self.ctx.mk_add(self.tc, a, c)?;
        let bd = self.ctx.mk_add(self.tc, b, d)?;
        let lhs = self.ctx.mk_add(self.tc, ab, cd)?;
        let rhs = self.ctx.mk_add(self.tc, ac, bd)?;
        let s1 = self.lemma(
            &["add_assoc", "Nat.add_assoc", "Int.add_assoc"],
            &[a, b, cd],
        )?;
        let b_cd = self.ctx.mk_add(self.tc, b, cd)?;
        let m1 = self.ctx.mk_add(self.tc, a, b_cd)?;
        let bc = self.ctx.mk_add(self.tc, b, c)?;
        let cb = self.ctx.mk_add(self.tc, c, b)?;
        let bc_d = self.ctx.mk_add(self.tc, bc, d)?;
        let cb_d = self.ctx.mk_add(self.tc, cb, d)?;
        let c_bd = self.ctx.mk_add(self.tc, c, bd)?;
        let a_bcd = self.lemma(&["add_assoc", "Nat.add_assoc", "Int.add_assoc"], &[b, c, d])?;
        let sym_bcd = self.symm(bc_d, b_cd, a_bcd)?;
        let comm_bc = self.lemma(&["add_comm", "Nat.add_comm", "Int.add_comm"], &[b, c])?;
        let refl_d = self.refl(d)?;
        let c_bcd = self.congr_bin(add_fn, (bc, cb, comm_bc), (d, d, refl_d))?;
        let a_cbd = self.lemma(&["add_assoc", "Nat.add_assoc", "Int.add_assoc"], &[c, b, d])?;
        let sub_1 = self.trans(b_cd, bc_d, cb_d, sym_bcd, c_bcd)?;
        let sub_2 = self.trans(b_cd, cb_d, c_bd, sub_1, a_cbd)?;
        let refl_a = self.refl(a)?;
        let s2 = self.congr_bin(add_fn, (a, a, refl_a), (b_cd, c_bd, sub_2))?;
        let m2 = self.ctx.mk_add(self.tc, a, c_bd)?;
        let p12 = self.trans(lhs, m1, m2, s1, s2)?;
        let s3_rev = self.lemma(
            &["add_assoc", "Nat.add_assoc", "Int.add_assoc"],
            &[a, c, bd],
        )?;
        let s3 = self.symm(rhs, m2, s3_rev)?;
        self.trans(lhs, m2, rhs, p12, s3)
    }

    pub(super) fn prove_mul_right_comm(
        &mut self,
        a: ExprId,
        b: ExprId,
        c: ExprId,
    ) -> Result<ExprId, SolveError> {
        if let Ok(pf) = self.lemma(
            &["mul_right_comm", "Nat.mul_right_comm", "Int.mul_right_comm"],
            &[a, b, c],
        ) {
            return Ok(pf);
        }
        let mul_fn = self.ctx.mul_fn.unwrap();
        let ab = self.ctx.mk_mul(self.tc, a, b)?;
        let ac = self.ctx.mk_mul(self.tc, a, c)?;
        let bc = self.ctx.mk_mul(self.tc, b, c)?;
        let cb = self.ctx.mk_mul(self.tc, c, b)?;
        let lhs = self.ctx.mk_mul(self.tc, ab, c)?;
        let rhs = self.ctx.mk_mul(self.tc, ac, b)?;
        let s1 = self.lemma(&["mul_assoc", "Nat.mul_assoc", "Int.mul_assoc"], &[a, b, c])?;
        let m1 = self.ctx.mk_mul(self.tc, a, bc)?;
        let comm = self.lemma(&["mul_comm", "Nat.mul_comm", "Int.mul_comm"], &[b, c])?;
        let refl_a = self.refl(a)?;
        let s2 = self.congr_bin(mul_fn, (a, a, refl_a), (bc, cb, comm))?;
        let m2 = self.ctx.mk_mul(self.tc, a, cb)?;
        let p12 = self.trans(lhs, m1, m2, s1, s2)?;
        let s3_rev = self.lemma(&["mul_assoc", "Nat.mul_assoc", "Int.mul_assoc"], &[a, c, b])?;
        let s3 = self.symm(rhs, m2, s3_rev)?;
        self.trans(lhs, m2, rhs, p12, s3)
    }

    pub(super) fn prove_neg_zero(&mut self, z: ExprId) -> Result<ExprId, SolveError> {
        let neg_z = self.ctx.mk_neg(self.tc, z)?;
        if self.tc.is_def_eq_open(neg_z, z).unwrap_or(false) {
            return self.refl(neg_z);
        }
        if let Ok(pf) = self.lemma(&["neg_zero", "Int.neg_zero"], &[]) {
            return Ok(pf);
        }
        let nz_z = self.ctx.mk_add(self.tc, neg_z, z)?;
        let z_nz = self.ctx.mk_add(self.tc, z, neg_z)?;
        let az = self.lemma(&["add_zero"], &[neg_z])?;
        let sym_az = self.symm(nz_z, neg_z, az)?;
        let comm = self.lemma(&["add_comm"], &[neg_z, z])?;
        let canc = self.lemma(&["add_neg_cancel", "add_right_neg"], &[z])?;
        let p12 = self.trans(neg_z, nz_z, z_nz, sym_az, comm)?;
        self.trans(neg_z, z_nz, z, p12, canc)
    }

    pub(super) fn prove_neg_add(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SolveError> {
        let ab = self.ctx.mk_add(self.tc, a, b)?;
        let lhs = self.ctx.mk_neg(self.tc, ab)?;
        let na = self.ctx.mk_neg(self.tc, a)?;
        let nb = self.ctx.mk_neg(self.tc, b)?;
        let rhs = self.ctx.mk_add(self.tc, na, nb)?;
        if let Ok(pf) = self.lemma(&["neg_add", "Int.neg_add"], &[a, b])
            && let Ok(pty) = self.tc.infer_open(pf)
            && let Some((_, _, _, r)) = as_eq_open(self.tc, pty)
            && self.tc.is_def_eq_open(r, rhs).unwrap_or(false)
        {
            return Ok(pf);
        }
        if let Ok(pf_rev) = self.lemma(&["neg_add_rev"], &[a, b]) {
            let nb_na = self.ctx.mk_add(self.tc, nb, na)?;
            let comm = self.lemma(&["add_comm"], &[nb, na])?;
            return self.trans(lhs, nb_na, rhs, pf_rev, comm);
        }
        Err(SolveError::new(
            "missing `neg_add` / `neg_add_rev` lemma on ring",
        ))
    }

    pub(super) fn prove_neg_mul_left(
        &mut self,
        a: ExprId,
        b: ExprId,
    ) -> Result<ExprId, SolveError> {
        let ab = self.ctx.mk_mul(self.tc, a, b)?;
        let neg_ab = self.ctx.mk_neg(self.tc, ab)?;
        let neg_a = self.ctx.mk_neg(self.tc, a)?;
        let neg_a_b = self.ctx.mk_mul(self.tc, neg_a, b)?;
        let pf = self.lemma(&["neg_mul", "Int.neg_mul"], &[a, b])?;
        if let Ok(pty) = self.tc.infer_open(pf)
            && let Some((_, _, l, r)) = as_eq_open(self.tc, pty)
        {
            if self.tc.is_def_eq_open(l, neg_ab).unwrap_or(false) {
                return Ok(pf);
            }
            if self.tc.is_def_eq_open(r, neg_ab).unwrap_or(false) {
                return self.symm(neg_a_b, neg_ab, pf);
            }
        }
        Ok(pf)
    }

    pub(super) fn lemma(
        &mut self,
        names: &[&str],
        explicit_args: &[ExprId],
    ) -> Result<ExprId, SolveError> {
        for &name in names {
            if let Some(pf) = self.try_apply_lemma(name, explicit_args) {
                return Ok(pf);
            }
        }
        Err(SolveError::new(format!(
            "missing ring lemma among `{}`",
            names.join(", ")
        )))
    }

    pub(super) fn try_apply_lemma(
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
        let us: Vec<LevelId> = vec![self.ctx.u; info.level_params.len()];
        let mut cur = self.tc.tc.mk_const(id, &us);
        let mut cur_ty = self.tc.infer_open(cur).ok()?;
        let mut exp_idx = 0usize;
        let mut slot_idx = 0usize;

        while exp_idx < explicit_args.len()
            || sig
                .get(slot_idx)
                .is_some_and(|p| p.bi != BinderInfo::Default)
            || matches!(self.tc.tc.exprs.kind(cur_ty), ExprKind::Pi(_, _, d, _) if matches!(self.tc.tc.exprs.kind(d), ExprKind::Sort(_)) || (d != self.ctx.ty && self.resolve_lemma_inst(d).is_some()))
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
                    } else if exp_idx < explicit_args.len() {
                        let a = explicit_args[exp_idx];
                        exp_idx += 1;
                        a
                    } else {
                        break;
                    }
                }
                BinderInfo::InstImplicit => self.resolve_lemma_inst(dom)?,
                BinderInfo::Default => {
                    if matches!(self.tc.tc.exprs.kind(dom), ExprKind::Sort(_)) {
                        self.ctx.ty
                    } else if dom != self.ctx.ty
                        && let Some(inst) = self.resolve_lemma_inst(dom)
                    {
                        inst
                    } else if exp_idx < explicit_args.len() {
                        let a = explicit_args[exp_idx];
                        exp_idx += 1;
                        a
                    } else {
                        break;
                    }
                }
            };
            cur = self.tc.tc.exprs.mk_app(cur, arg);
            cur_ty = self.tc.tc.exprs.instantiate1(body, arg);
        }
        (exp_idx == explicit_args.len() && self.tc.infer_open(cur).is_ok()).then_some(cur)
    }

    pub(super) fn resolve_lemma_inst(&mut self, dom: ExprId) -> Option<ExprId> {
        let mut args = Vec::new();
        let head = self.tc.tc.exprs.unfold_apps(dom, &mut args);
        let ExprKind::Const(cid, _) = self.tc.tc.exprs.kind(head) else {
            return None;
        };
        let cls = crate::syntax::format_name(&self.tc.tc.env.names, cid);
        if let Some(cr) = self.ctx.comm_ring_inst
            && let Some(inst) =
                project_ring_class(self.tc, self.ctx.ty, self.ctx.u, "CommRing", cr, &cls)
            && self
                .tc
                .infer_open(inst)
                .is_ok_and(|t| self.tc.is_def_eq_open(t, dom).unwrap_or(false))
        {
            return Some(inst);
        }
        if let Some(csr) = self.ctx.comm_semiring_inst
            && let Some(inst) =
                project_ring_class(self.tc, self.ctx.ty, self.ctx.u, "CommSemiring", csr, &cls)
            && self
                .tc
                .infer_open(inst)
                .is_ok_and(|t| self.tc.is_def_eq_open(t, dom).unwrap_or(false))
        {
            return Some(inst);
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
