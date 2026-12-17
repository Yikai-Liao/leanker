// SPDX-License-Identifier: BSD-2-Clause

//! Equality and inequality-chain lowering for `lk.calc`.

use crate::expr::{ExprId, ExprKind};
use crate::lang::lower::LowerCtx;
use crate::lang::parser::Expr;
use crate::lang::{CompileError, Span};
impl<'a> LowerCtx<'a> {
    fn mk_calc_rel(
        &mut self,
        eq: ExprId,
        ty: ExprId,
        op: &str,
        lhs: ExprId,
        rhs: ExprId,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        if op == "==" {
            Ok(self.env.exprs.mk_app_many(eq, &[ty, lhs, rhs]))
        } else {
            self.try_carrier_prim(ty, if op == "<=" { "le" } else { "lt" }, &[lhs, rhs])
                .ok_or_else(|| CompileError::new(Some(sp), "missing ordering on calc carrier"))
        }
    }

    pub(super) fn lower_calc(
        &mut self,
        pos: &[&Expr],
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        if pos.len() < 2 {
            return Err(CompileError::new(
                Some(sp),
                "`lk.calc` requires a start expression and at least one step",
            ));
        }
        let first = self.lower_expr_expected(pos[0], None)?;
        let first_ty = self.infer_type_bvar(first, sp)?;
        let ty = expected_ty
            .and_then(|goal| {
                let mut spine = Vec::new();
                let mut head = goal;
                while let ExprKind::App(f, a) = self.env.exprs.kind(head) {
                    spine.push(a);
                    head = f;
                }
                spine.reverse();
                (spine.len() == 3).then_some(spine[0])
            })
            .unwrap_or(first_ty);
        let u = self.infer_sort_bvar(ty, sp)?;
        let eq = self.mk_const_dotted("Eq", &[u])?;
        let mut prev = first;
        let mut acc: Option<(String, ExprId, ExprId)> = None;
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
            if !matches!(op.as_str(), "==" | "<=" | "<") {
                return Err(CompileError::new(
                    Some(*step_sp),
                    "calc supports `==`, `<=`, and `<` steps",
                ));
            }
            let rhs = self.lower_expr_expected(rhs_ast, Some(ty))?;
            let goal = self.mk_calc_rel(eq, ty, op, prev, rhs, *step_sp)?;
            let this_proof = self.lower_expr_expected(proof_ast, Some(goal))?;
            acc = Some(if let Some((acc_op, acc_goal, acc_pf)) = acc {
                let combined_op = match (acc_op.as_str(), op.as_str()) {
                    ("==", x) | (x, "==") => x,
                    ("<=", "<=") => "<=",
                    _ => "<",
                };
                let combined_goal = self.mk_calc_rel(eq, ty, combined_op, first, rhs, *step_sp)?;
                let combined_pf = self.run_in_open_tc(|sess, _, _| {
                    let hyps = [
                        crate::solve::HypEntry {
                            name: None,
                            expr: acc_pf,
                            ty: acc_goal,
                        },
                        crate::solve::HypEntry {
                            name: None,
                            expr: this_proof,
                            ty: goal,
                        },
                    ];
                    crate::solve::simp::prove_simp(sess, combined_goal, &hyps, &[])
                        .or_else(|_| crate::solve::prove_omega(sess, combined_goal, &hyps))
                        .map_err(|e| CompileError::new(Some(sp), e.to_string()))
                })?;
                (combined_op.to_string(), combined_goal, combined_pf)
            } else {
                (op.clone(), goal, this_proof)
            });
            prev = rhs;
        }
        acc.map(|(_, _, proof)| proof)
            .ok_or_else(|| CompileError::new(Some(sp), "empty calc chain"))
    }
}
