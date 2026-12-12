// SPDX-License-Identifier: BSD-2-Clause

//! Certifying multivariate Horner polynomial normalizer (`lk.ring`).
//!
//! Normalizes polynomial expressions over concrete (`Nat`, `Int`) and abstract
//! (`[CommRing R]`, `[CommSemiring R]`) carriers into canonical recursive Horner form
//! `H ::= Const(c) | Horner(p, x, q)` (`p * x + q` with `p != 0`, `var(p) >= x`, `var(q) > x`)
//! using DAG memoization (`norm_dag: HashMap<ExprId, NormTerm>`) and `O(log |c|)` binary-digit
//! scalar arithmetic so `2^35`-scale shared-`let` DAGs certify in linear `O(D)` steps.

use std::collections::HashMap;

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::level::LevelId;
use crate::solve::{
    AlgNode, AlgebraicCtx, CongrSpec, HypEntry, SolveError, as_eq_open, lookup_const, mk_congr,
    mk_congr_arg, mk_eq_refl, mk_eq_symm, mk_eq_trans, open_hyps,
};
use crate::tc::ScopedTcSession;

type PolyId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HPoly {
    Const(i128),
    /// Canonical `p * var(v) + q` with `p != Const(0)`, `min_var(p) >= v`, `min_var(q) > v`.
    Horner {
        p: PolyId,
        v: usize,
        q: PolyId,
    },
}

#[derive(Clone, Copy)]
struct NormTerm {
    poly: PolyId,
    expr: ExprId,
    proof: ExprId,
}

struct RingEngine<'a, 'env> {
    tc: &'a mut ScopedTcSession<'env>,
    polys: Vec<HPoly>,
    zero_poly: PolyId,
    one_poly: PolyId,
    ctx: AlgebraicCtx,
    eq_u: LevelId,
    atoms: Vec<ExprId>,
    norm_dag: HashMap<ExprId, NormTerm>,
    const_expr_cache: HashMap<i128, ExprId>,
}

/// Certifies polynomial equality `lhs == rhs` over concrete or abstract commutative (semi)rings.
pub fn prove_ring(
    tc: &mut ScopedTcSession<'_>,
    goal_bvar: ExprId,
    hyps: &[HypEntry],
) -> Result<ExprId, SolveError> {
    let goal_open = tc.open_bvars(goal_bvar);
    let (eq_u, ty, lhs, rhs) = as_eq_open(tc, goal_open)
        .ok_or_else(|| SolveError::new("`lk.ring()` requires an equality goal `lhs == rhs`"))?;
    if tc.is_def_eq_open(lhs, rhs).unwrap_or(false) {
        let pf = mk_eq_refl(tc, eq_u, ty, lhs)?;
        return Ok(tc.close_to_bvars(pf));
    }
    let hyps_open = open_hyps(tc, hyps);
    let ctx = AlgebraicCtx::discover(tc, ty, &hyps_open)?;
    {
        let mut eng = RingEngine {
            tc,
            polys: vec![HPoly::Const(0), HPoly::Const(1)],
            zero_poly: 0,
            one_poly: 1,
            ctx,
            eq_u,
            atoms: Vec::new(),
            norm_dag: HashMap::new(),
            const_expr_cache: HashMap::new(),
        };
        let pf_open = eng.prove_eq_cancelled(lhs, rhs, ty)?;
        Ok(eng.tc.close_to_bvars(pf_open))
    }
}

impl RingEngine<'_, '_> {
    fn prove_eq_cancelled(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        ty: ExprId,
    ) -> Result<ExprId, SolveError> {
        if lhs == rhs || self.tc.is_def_eq_open(lhs, rhs).unwrap_or(false) {
            return self.refl(lhs);
        }
        if let Some(add_fn) = self.ctx.add_fn
            && let (AlgNode::Add(l1, r1), AlgNode::Add(l2, r2)) = (
                self.ctx.classify(self.tc, lhs),
                self.ctx.classify(self.tc, rhs),
            )
        {
            let pair = if (r1 == r2 || self.tc.tc.exprs.struct_eq(r1, r2))
                && (r1 == r2 || self.tc.is_def_eq_open(r1, r2).unwrap_or(false))
            {
                self.prove_eq_cancelled(l1, l2, ty)
                    .ok()
                    .and_then(|hl| Some((hl, self.refl(r1).ok()?)))
            } else if (l1 == l2 || self.tc.tc.exprs.struct_eq(l1, l2))
                && (l1 == l2 || self.tc.is_def_eq_open(l1, l2).unwrap_or(false))
            {
                self.prove_eq_cancelled(r1, r2, ty)
                    .ok()
                    .and_then(|hr| Some((self.refl(l1).ok()?, hr)))
            } else {
                None
            };
            if let Some((hl, hr)) = pair
                && let (Ok(can_l), Ok(can_r)) = (
                    self.ctx.mk_add(self.tc, l1, r1),
                    self.ctx.mk_add(self.tc, l2, r2),
                )
                && (lhs == can_l || self.tc.is_def_eq_open(lhs, can_l).unwrap_or(false))
                && (rhs == can_r || self.tc.is_def_eq_open(can_r, rhs).unwrap_or(false))
                && let Ok(mut pf) = self.congr_bin(add_fn, (l1, l2, hl), (r1, r2, hr))
            {
                if lhs != can_l {
                    let rl = self.refl(lhs)?;
                    pf = self.trans(lhs, can_l, can_r, rl, pf)?;
                }
                if can_r != rhs {
                    let rr = self.refl(can_r)?;
                    pf = self.trans(lhs, can_r, rhs, pf, rr)?;
                }
                return Ok(pf);
            }
        }
        let nl = self.eval_dag(lhs)?;
        let nr = self.eval_dag(rhs)?;
        if !self.poly_eq(nl.poly, nr.poly) {
            return Err(SolveError::new(
                "`lk.ring()` failed: normalized polynomials are not algebraically equal",
            ));
        }
        if nl.expr == nr.expr {
            let sym_r = mk_eq_symm(self.tc, self.eq_u, ty, rhs, nr.expr, nr.proof)?;
            mk_eq_trans(self.tc, self.eq_u, ty, (lhs, nl.expr, rhs), nl.proof, sym_r)
        } else if self.tc.is_def_eq_open(nl.expr, nr.expr).unwrap_or(false) {
            let bridge = mk_eq_refl(self.tc, self.eq_u, ty, nl.expr)?;
            let sym_r = mk_eq_symm(self.tc, self.eq_u, ty, rhs, nr.expr, nr.proof)?;
            let mid = mk_eq_trans(
                self.tc,
                self.eq_u,
                ty,
                (nl.expr, nr.expr, rhs),
                bridge,
                sym_r,
            )?;
            mk_eq_trans(self.tc, self.eq_u, ty, (lhs, nl.expr, rhs), nl.proof, mid)
        } else {
            Err(SolveError::new(
                "`lk.ring()` internal canonical mismatch on identical Horner polynomials",
            ))
        }
    }
    #[inline]
    fn alloc_poly(&mut self, p: HPoly) -> PolyId {
        let id = self.polys.len() as PolyId;
        self.polys.push(p);
        id
    }

    #[inline]
    fn mk_const_poly(&mut self, c: i128) -> PolyId {
        match c {
            0 => self.zero_poly,
            1 => self.one_poly,
            _ => self.alloc_poly(HPoly::Const(c)),
        }
    }

    #[inline]
    fn mk_horner_poly(&mut self, p: PolyId, v: usize, q: PolyId) -> PolyId {
        self.alloc_poly(HPoly::Horner { p, v, q })
    }

    #[inline]
    fn load_poly(&self, edge: &PolyId) -> PolyId {
        *edge
    }

    #[inline]
    fn top_var(&self, p: PolyId) -> Option<usize> {
        match self.polys[p as usize] {
            HPoly::Const(_) => None,
            HPoly::Horner { v, .. } => Some(v),
        }
    }

    fn poly_eq(&self, a: PolyId, b: PolyId) -> bool {
        if a == b {
            return true;
        }
        match (self.polys[a as usize], self.polys[b as usize]) {
            (HPoly::Const(c1), HPoly::Const(c2)) => c1 == c2,
            (
                HPoly::Horner {
                    p: p1,
                    v: v1,
                    q: q1,
                },
                HPoly::Horner {
                    p: p2,
                    v: v2,
                    q: q2,
                },
            ) => {
                if v1 != v2 {
                    return false;
                }
                let lp1 = self.load_poly(&p1);
                let lp2 = self.load_poly(&p2);
                if !self.poly_eq(lp1, lp2) {
                    return false;
                }
                let lq1 = self.load_poly(&q1);
                let lq2 = self.load_poly(&q2);
                self.poly_eq(lq1, lq2)
            }
            _ => false,
        }
    }

    fn sp(&self) -> CongrSpec {
        CongrSpec {
            u_a: self.eq_u,
            u_b: self.eq_u,
            ty_a: self.ctx.ty,
            ty_b: self.ctx.ty,
        }
    }

    fn refl(&mut self, a: ExprId) -> Result<ExprId, SolveError> {
        mk_eq_refl(self.tc, self.eq_u, self.ctx.ty, a)
    }

    fn symm(&mut self, a: ExprId, b: ExprId, h: ExprId) -> Result<ExprId, SolveError> {
        mk_eq_symm(self.tc, self.eq_u, self.ctx.ty, a, b, h)
    }

    fn trans(
        &mut self,
        a: ExprId,
        b: ExprId,
        c: ExprId,
        hab: ExprId,
        hbc: ExprId,
    ) -> Result<ExprId, SolveError> {
        mk_eq_trans(self.tc, self.eq_u, self.ctx.ty, (a, b, c), hab, hbc)
    }

    fn congr_bin(
        &mut self,
        op_fn: ExprId,
        (a1, a2, ha): (ExprId, ExprId, ExprId),
        (b1, b2, hb): (ExprId, ExprId, ExprId),
    ) -> Result<ExprId, SolveError> {
        let sp = self.sp();
        let fa1 = self.tc.tc.exprs.mk_app(op_fn, a1);
        let fa2 = self.tc.tc.exprs.mk_app(op_fn, a2);
        let cod = self.tc.tc.exprs.lift_loose_bvars(self.ctx.ty, 0, 1);
        let fn_ty = self
            .tc
            .tc
            .exprs
            .mk_pi(0, BinderInfo::Default, self.ctx.ty, cod);
        let sp_f = CongrSpec {
            u_a: self.eq_u,
            u_b: self.eq_u,
            ty_a: self.ctx.ty,
            ty_b: fn_ty,
        };
        let hf = mk_congr_arg(self.tc, &sp_f, a1, a2, op_fn, ha)?;
        mk_congr(self.tc, &sp, (fa1, fa2, hf), (b1, b2, hb))
    }

    fn congr_un(
        &mut self,
        op_fn: ExprId,
        a1: ExprId,
        a2: ExprId,
        ha: ExprId,
    ) -> Result<ExprId, SolveError> {
        let sp = self.sp();
        mk_congr_arg(self.tc, &sp, a1, a2, op_fn, ha)
    }

    fn const_expr(&mut self, c: i128) -> Result<ExprId, SolveError> {
        if let Some(&e) = self.const_expr_cache.get(&c) {
            return Ok(e);
        }
        let e = self.build_binary_const(c)?;
        self.const_expr_cache.insert(c, e);
        Ok(e)
    }

    fn build_binary_const(&mut self, c: i128) -> Result<ExprId, SolveError> {
        if c == 0 {
            return self
                .ctx
                .zero_e
                .ok_or_else(|| SolveError::new("missing `0` on ring carrier"));
        }
        if c == 1 {
            return self
                .ctx
                .one_e
                .ok_or_else(|| SolveError::new("missing `1` on ring carrier"));
        }
        if c < 0 {
            let neg_c = c
                .checked_neg()
                .ok_or_else(|| SolveError::new("ring i128 neg overflow"))?;
            let pos = self.const_expr(neg_c)?;
            return self.ctx.mk_neg(self.tc, pos);
        }
        let half = self.const_expr(c >> 1)?;
        let dbl = self.ctx.mk_add(self.tc, half, half)?;
        if (c & 1) == 1 {
            let one = self.const_expr(1)?;
            self.ctx.mk_add(self.tc, dbl, one)
        } else {
            Ok(dbl)
        }
    }

    fn poly_expr(&mut self, p: PolyId) -> Result<ExprId, SolveError> {
        match self.polys[p as usize] {
            HPoly::Const(c) => self.const_expr(c),
            HPoly::Horner { p: coeff, v, q } => {
                let cp = self.load_poly(&coeff);
                let pe = self.poly_expr(cp)?;
                let xe = self.atoms[v];
                let px = self.ctx.mk_mul(self.tc, pe, xe)?;
                let qp = self.load_poly(&q);
                let qe = self.poly_expr(qp)?;
                self.ctx.mk_add(self.tc, px, qe)
            }
        }
    }

    fn intern_atom(&mut self, e: ExprId) -> Result<usize, SolveError> {
        for (idx, &existing) in self.atoms.iter().enumerate() {
            if existing == e || self.tc.is_def_eq_open(existing, e).unwrap_or(false) {
                return Ok(idx);
            }
        }
        let idx = self.atoms.len();
        self.atoms.push(e);
        Ok(idx)
    }

    fn eval_dag(&mut self, e: ExprId) -> Result<NormTerm, SolveError> {
        if let Some(&res) = self.norm_dag.get(&e) {
            return Ok(res);
        }
        let node = self.ctx.classify(self.tc, e);
        let res = match node {
            AlgNode::Let(unfolded) => {
                let inner = self.eval_dag(unfolded)?;
                let zeta_pf = self.refl(e)?;
                let pf = self.trans(e, unfolded, inner.expr, zeta_pf, inner.proof)?;
                NormTerm {
                    poly: inner.poly,
                    expr: inner.expr,
                    proof: pf,
                }
            }
            AlgNode::Const(c) => {
                let ce = self.const_expr(c)?;
                let pf = self.prove_lit_eq_binary_const(e, c, ce)?;
                NormTerm {
                    poly: self.mk_const_poly(c),
                    expr: ce,
                    proof: pf,
                }
            }
            AlgNode::Add(a, b) => {
                let na = self.eval_dag(a)?;
                let nb = self.eval_dag(b)?;
                let add_fn = self
                    .ctx
                    .add_fn
                    .ok_or_else(|| SolveError::new("missing `+` on carrier"))?;
                let norm_in = self.ctx.mk_add(self.tc, na.expr, nb.expr)?;
                let cong =
                    self.congr_bin(add_fn, (a, na.expr, na.proof), (b, nb.expr, nb.proof))?;
                let (sum_p, sum_e, sum_pf) = self.horner_add(na.poly, na.expr, nb.poly, nb.expr)?;
                let pf = if e == norm_in {
                    sum_pf
                } else if self.tc.is_def_eq_open(e, norm_in).unwrap_or(false) {
                    let r = self.refl(e)?;
                    self.trans(e, norm_in, sum_e, r, sum_pf)?
                } else {
                    self.trans(e, norm_in, sum_e, cong, sum_pf)?
                };
                NormTerm {
                    poly: sum_p,
                    expr: sum_e,
                    proof: pf,
                }
            }
            AlgNode::Sub(a, b) => {
                let sub_fn = self
                    .ctx
                    .sub_fn
                    .ok_or_else(|| SolveError::new("`-` requires a ring carrier"))?;
                let neg_b = self.ctx.mk_neg(self.tc, b)?;
                let a_plus_neg_b = self.ctx.mk_add(self.tc, a, neg_b)?;
                let sub_to_add = self.lemma(&["sub_eq_add_neg", "Int.sub_eq_add_neg"], &[a, b])?;
                let inner = self.eval_dag(a_plus_neg_b)?;
                let lhs_sub = self.tc.tc.exprs.mk_app_many(sub_fn, &[a, b]);
                let start_pf = if e == lhs_sub {
                    sub_to_add
                } else {
                    let r = self.refl(e)?;
                    self.trans(e, lhs_sub, a_plus_neg_b, r, sub_to_add)?
                };
                let pf = self.trans(e, a_plus_neg_b, inner.expr, start_pf, inner.proof)?;
                NormTerm {
                    poly: inner.poly,
                    expr: inner.expr,
                    proof: pf,
                }
            }
            AlgNode::Neg(a) => {
                let na = self.eval_dag(a)?;
                let neg_fn = self
                    .ctx
                    .neg_fn
                    .ok_or_else(|| SolveError::new("unary `-` requires a ring carrier"))?;
                let neg_na = self.ctx.mk_neg(self.tc, na.expr)?;
                let cong = self.congr_un(neg_fn, a, na.expr, na.proof)?;
                let (np, ne, npf) = self.horner_neg(na.poly, na.expr)?;
                let lhs_neg = self.tc.tc.exprs.mk_app(neg_fn, a);
                let start = if e == lhs_neg {
                    cong
                } else {
                    let r = self.refl(e)?;
                    self.trans(e, lhs_neg, neg_na, r, cong)?
                };
                let pf = self.trans(e, neg_na, ne, start, npf)?;
                NormTerm {
                    poly: np,
                    expr: ne,
                    proof: pf,
                }
            }
            AlgNode::Mul(a, b) => {
                let na = self.eval_dag(a)?;
                let nb = self.eval_dag(b)?;
                let mul_fn = self
                    .ctx
                    .mul_fn
                    .ok_or_else(|| SolveError::new("missing `*` on carrier"))?;
                let norm_in = self.ctx.mk_mul(self.tc, na.expr, nb.expr)?;
                let cong =
                    self.congr_bin(mul_fn, (a, na.expr, na.proof), (b, nb.expr, nb.proof))?;
                let (mp, me, mpf) = self.horner_mul(na.poly, na.expr, nb.poly, nb.expr)?;
                let pf = if e == norm_in {
                    mpf
                } else if self.tc.is_def_eq_open(e, norm_in).unwrap_or(false) {
                    let r = self.refl(e)?;
                    self.trans(e, norm_in, me, r, mpf)?
                } else {
                    self.trans(e, norm_in, me, cong, mpf)?
                };
                NormTerm {
                    poly: mp,
                    expr: me,
                    proof: pf,
                }
            }
            AlgNode::PowConst(base, exp) => {
                if exp == 0 {
                    let one_e = self.const_expr(1)?;
                    let pf = if self.tc.is_def_eq_open(e, one_e).unwrap_or(false) {
                        self.refl(e)?
                    } else {
                        self.lemma(&["pow_zero", "Nat.pow_zero"], &[base])?
                    };
                    NormTerm {
                        poly: self.one_poly,
                        expr: one_e,
                        proof: pf,
                    }
                } else {
                    let mut prod = base;
                    for _ in 1..exp {
                        prod = self.ctx.mk_mul(self.tc, prod, base)?;
                    }
                    let np = self.eval_dag(prod)?;
                    if !self.tc.is_def_eq_open(e, prod).unwrap_or(false) {
                        return Err(SolveError::new("non-definitional `pow` expansion"));
                    }
                    let r = self.refl(e)?;
                    let pf = self.trans(e, prod, np.expr, r, np.proof)?;
                    NormTerm {
                        poly: np.poly,
                        expr: np.expr,
                        proof: pf,
                    }
                }
            }
            AlgNode::Atom(atom_e) => {
                let v = self.intern_atom(atom_e)?;
                let canon_atom = self.atoms[v];
                let one_e = self.const_expr(1)?;
                let zero_e = self.const_expr(0)?;
                let one_x = self.ctx.mk_mul(self.tc, one_e, canon_atom)?;
                let horner_e = self.ctx.mk_add(self.tc, one_x, zero_e)?;
                let p_om = self.lemma(&["one_mul", "Nat.one_mul", "Int.one_mul"], &[canon_atom])?;
                let p_az = self.lemma(&["add_zero", "Nat.add_zero", "Int.add_zero"], &[one_x])?;
                let p_hz_to_atom = self.trans(horner_e, one_x, canon_atom, p_az, p_om)?;
                let p_atom_to_hz = self.symm(horner_e, canon_atom, p_hz_to_atom)?;
                let pf = if atom_e == canon_atom {
                    p_atom_to_hz
                } else {
                    let r = self.refl(atom_e)?;
                    self.trans(atom_e, canon_atom, horner_e, r, p_atom_to_hz)?
                };
                NormTerm {
                    poly: self.mk_horner_poly(self.one_poly, v, self.zero_poly),
                    expr: horner_e,
                    proof: pf,
                }
            }
        };
        self.norm_dag.insert(e, res);
        Ok(res)
    }

    fn prove_lit_eq_binary_const(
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

    fn horner_add(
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

    fn mk_horner_clean(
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

    fn horner_neg(&mut self, p: PolyId, e: ExprId) -> Result<(PolyId, ExprId, ExprId), SolveError> {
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

    fn horner_mul(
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

    fn const_add(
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

    fn prove_binary_const_add(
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

    fn prove_pos_const_add(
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

    fn const_mul(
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

    fn prove_binary_const_mul(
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

    fn prove_add_add_comm(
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

    fn prove_mul_right_comm(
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

    fn prove_neg_zero(&mut self, z: ExprId) -> Result<ExprId, SolveError> {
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

    fn prove_neg_add(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SolveError> {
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

    fn prove_neg_mul_left(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SolveError> {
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

    fn lemma(&mut self, names: &[&str], explicit_args: &[ExprId]) -> Result<ExprId, SolveError> {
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

    fn try_apply_lemma(&mut self, dotted: &str, explicit_args: &[ExprId]) -> Option<ExprId> {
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
        let mut cur = self.tc.tc.exprs.mk_const(&self.tc.tc.levels, id, &us);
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
            let inst_ty = self.tc.tc.exprs.instantiate1(body, arg);
            cur_ty = self.tc.tc.exprs.materialize_subst(inst_ty);
        }
        (exp_idx == explicit_args.len() && self.tc.infer_open(cur).is_ok()).then_some(cur)
    }

    fn resolve_lemma_inst(&mut self, dom: ExprId) -> Option<ExprId> {
        let mut args = Vec::new();
        let head = self.tc.tc.exprs.unfold_apps(dom, &mut args);
        let ExprKind::Const(cid, _) = self.tc.tc.exprs.kind(head) else {
            return None;
        };
        let cls = self.tc.tc.env.names.display(cid);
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

fn project_ring_class(
    tc: &mut ScopedTcSession<'_>,
    ty: ExprId,
    u: LevelId,
    src: &str,
    inst: ExprId,
    dst: &str,
) -> Option<ExprId> {
    if src == dst {
        return Some(inst);
    }
    let chains: &[&[&str]] = match src {
        "CommRing" => &[
            &[
                "CommRing.toRing",
                "Ring.toAddCommGroup",
                "AddCommGroup.toAddGroup",
                "AddGroup.toSubNegMonoid",
                "SubNegMonoid.toAddMonoid",
                "AddMonoid.toAddZeroClass",
                "AddZeroClass.toAdd",
            ],
            &[
                "CommRing.toRing",
                "Ring.toAddCommGroup",
                "AddCommGroup.toAddCommMonoid",
                "AddCommMonoid.toAddCommSemigroup",
                "AddCommSemigroup.toAddCommMagma",
            ],
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toNonUnitalNonAssocSemiring",
                "NonUnitalNonAssocSemiring.toDistrib",
            ],
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toMulZeroClass",
            ],
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toCommMonoidWithZero",
                "CommMonoidWithZero.toMulZeroOneClass",
                "MulZeroOneClass.toMulOneClass",
            ],
            &[
                "CommRing.toCommMonoid",
                "CommMonoid.toCommSemigroup",
                "CommSemigroup.toCommMagma",
            ],
            &[
                "CommRing.toCommMonoid",
                "CommMonoid.toMonoid",
                "Monoid.toSemigroup",
            ],
        ],
        "CommSemiring" => &[
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toAddCommMonoid",
                "AddCommMonoid.toAddMonoid",
                "AddMonoid.toAddZeroClass",
            ],
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toAddCommMonoid",
                "AddCommMonoid.toAddCommSemigroup",
                "AddCommSemigroup.toAddCommMagma",
            ],
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toNonUnitalNonAssocSemiring",
                "NonUnitalNonAssocSemiring.toDistrib",
            ],
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toMulZeroClass",
            ],
            &[
                "CommSemiring.toCommMonoidWithZero",
                "CommMonoidWithZero.toMulZeroOneClass",
                "MulZeroOneClass.toMulOneClass",
            ],
            &[
                "CommSemiring.toCommMonoid",
                "CommMonoid.toCommSemigroup",
                "CommSemigroup.toCommMagma",
            ],
            &[
                "CommSemiring.toCommMonoid",
                "CommMonoid.toMonoid",
                "Monoid.toSemigroup",
            ],
        ],
        _ => &[],
    };
    let suffix = format!(".to{dst}");
    for chain in chains {
        for (i, step) in chain.iter().enumerate() {
            if step.ends_with(&suffix) {
                let mut cur = inst;
                for &p in &chain[..=i] {
                    let id = lookup_const(tc.tc.env, p)?;
                    let f = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
                    cur = tc.tc.exprs.mk_app_many(f, &[ty, cur]);
                }
                return Some(cur);
            }
        }
    }
    let direct = format!("{src}.to{dst}");
    let id = lookup_const(tc.tc.env, &direct)?;
    let f = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
    Some(tc.tc.exprs.mk_app_many(f, &[ty, inst]))
}
