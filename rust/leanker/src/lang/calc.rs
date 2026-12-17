// SPDX-License-Identifier: BSD-2-Clause

//! Equality-chain lowering for `lk.calc`.

use crate::expr::{ExprId, ExprKind};
use crate::lang::lower::LowerCtx;
use crate::lang::parser::Expr;
use crate::lang::{CompileError, Span};
use crate::syntax::LEVEL_ZERO;

impl<'a> LowerCtx<'a> {
    pub(super) fn lower_calc(
        &mut self,
        pos: &[&Expr],
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        if pos.len() < 2 {
            return Err(CompileError::new(
                Some(sp),
                "`lk.calc` requires a start expression and at least one equality step",
            ));
        }
        let first = self.lower_expr_expected(pos[0], None)?;
        let first_ty = self.infer_type_bvar(first, sp)?;
        let (ty, u) = if let Some(goal) = expected_ty {
            let mut spine = Vec::new();
            let mut head = goal;
            while let ExprKind::App(f, a) = self.env.exprs.kind(head) {
                spine.push(a);
                head = f;
            }
            spine.reverse();
            let eq0 = self.mk_const_dotted("Eq", &[LEVEL_ZERO])?;
            if spine.len() == 3 && self.env.exprs.kind(head) == self.env.exprs.kind(eq0) {
                (spine[0], self.infer_sort_bvar(spine[0], sp)?)
            } else {
                (first_ty, self.infer_sort_bvar(first_ty, sp)?)
            }
        } else {
            (first_ty, self.infer_sort_bvar(first_ty, sp)?)
        };
        let eq = self.mk_const_dotted("Eq", &[u])?;
        let mut prev = first;
        let mut proof = None;
        for step in &pos[1..] {
            let Expr::Tuple(items, step_sp) = step else {
                return Err(CompileError::new(
                    Some(sp),
                    "calc step must be a 3-item tuple",
                ));
            };
            let [Expr::StrLit(op, _), rhs_ast, proof_ast] = items.as_slice() else {
                return Err(CompileError::new(
                    Some(*step_sp),
                    "calc step must be (operator, expression, proof)",
                ));
            };
            if op != "==" {
                return Err(CompileError::new(
                    Some(*step_sp),
                    "calc only supports `==` steps",
                ));
            }
            let rhs = self.lower_expr_expected(rhs_ast, Some(ty))?;
            let goal = self.env.exprs.mk_app_many(eq, &[ty, prev, rhs]);
            let this_proof = self.lower_expr_expected(proof_ast, Some(goal))?;
            proof = Some(if let Some(acc) = proof {
                self.run_in_open_tc(|sess, _, _| {
                    let ty_open = sess.open_bvars(ty);
                    let first_open = sess.open_bvars(first);
                    let prev_open = sess.open_bvars(prev);
                    let rhs_open = sess.open_bvars(rhs);
                    let acc_open = sess.open_bvars(acc);
                    let this_open = sess.open_bvars(this_proof);
                    let chained = crate::solve::mk_eq_trans(
                        sess,
                        u,
                        ty_open,
                        (first_open, prev_open, rhs_open),
                        acc_open,
                        this_open,
                    )
                    .map_err(|e| CompileError::new(Some(sp), e.to_string()))?;
                    Ok(sess.close_to_bvars(chained))
                })?
            } else {
                this_proof
            });
            prev = rhs;
        }
        proof.ok_or_else(|| CompileError::new(Some(sp), "empty calc chain"))
    }
}
