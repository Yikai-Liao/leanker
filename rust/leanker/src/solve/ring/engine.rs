// SPDX-License-Identifier: BSD-2-Clause

use std::collections::HashMap;

use super::poly::{HPoly, NormTerm, PolyId};
use crate::check::checker::ScopedTcSession;
use crate::solve::{
    AlgNode, AlgebraicCtx, CongrSpec, HypEntry, SolveError, as_eq_open, mk_congr, mk_congr_arg,
    mk_eq_refl, mk_eq_symm, mk_eq_trans, open_hyps,
};
use crate::syntax::LevelId;
use crate::syntax::expr::{BinderInfo, ExprId};

pub(super) struct RingEngine<'a, 'env> {
    pub(super) tc: &'a mut ScopedTcSession<'env>,
    pub(super) polys: Vec<HPoly>,
    pub(super) zero_poly: PolyId,
    pub(super) one_poly: PolyId,
    pub(super) ctx: AlgebraicCtx,
    pub(super) eq_u: LevelId,
    pub(super) atoms: Vec<ExprId>,
    pub(super) norm_dag: HashMap<ExprId, NormTerm>,
    pub(super) const_expr_cache: HashMap<i128, ExprId>,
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
    pub(super) fn prove_eq_cancelled(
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
    pub(super) fn sp(&self) -> CongrSpec {
        CongrSpec {
            u_a: self.eq_u,
            u_b: self.eq_u,
            ty_a: self.ctx.ty,
            ty_b: self.ctx.ty,
        }
    }

    pub(super) fn refl(&mut self, a: ExprId) -> Result<ExprId, SolveError> {
        mk_eq_refl(self.tc, self.eq_u, self.ctx.ty, a)
    }

    pub(super) fn symm(&mut self, a: ExprId, b: ExprId, h: ExprId) -> Result<ExprId, SolveError> {
        mk_eq_symm(self.tc, self.eq_u, self.ctx.ty, a, b, h)
    }

    pub(super) fn trans(
        &mut self,
        a: ExprId,
        b: ExprId,
        c: ExprId,
        hab: ExprId,
        hbc: ExprId,
    ) -> Result<ExprId, SolveError> {
        mk_eq_trans(self.tc, self.eq_u, self.ctx.ty, (a, b, c), hab, hbc)
    }

    pub(super) fn congr_bin(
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

    pub(super) fn congr_un(
        &mut self,
        op_fn: ExprId,
        a1: ExprId,
        a2: ExprId,
        ha: ExprId,
    ) -> Result<ExprId, SolveError> {
        let sp = self.sp();
        mk_congr_arg(self.tc, &sp, a1, a2, op_fn, ha)
    }

    pub(super) fn const_expr(&mut self, c: i128) -> Result<ExprId, SolveError> {
        if let Some(&e) = self.const_expr_cache.get(&c) {
            return Ok(e);
        }
        let e = self.build_binary_const(c)?;
        self.const_expr_cache.insert(c, e);
        Ok(e)
    }

    pub(super) fn build_binary_const(&mut self, c: i128) -> Result<ExprId, SolveError> {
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

    pub(super) fn poly_expr(&mut self, p: PolyId) -> Result<ExprId, SolveError> {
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

    pub(super) fn intern_atom(&mut self, e: ExprId) -> Result<usize, SolveError> {
        for (idx, &existing) in self.atoms.iter().enumerate() {
            if existing == e || self.tc.is_def_eq_open(existing, e).unwrap_or(false) {
                return Ok(idx);
            }
        }
        let idx = self.atoms.len();
        self.atoms.push(e);
        Ok(idx)
    }

    pub(super) fn eval_dag(&mut self, e: ExprId) -> Result<NormTerm, SolveError> {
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
}
