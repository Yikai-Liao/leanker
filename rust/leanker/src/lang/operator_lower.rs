// SPDX-License-Identifier: BSD-2-Clause

//! Unary, binary, and comparison expression lowering.

use crate::expr::{ExprId, ExprKind};
use crate::lang::lower::LowerCtx;
use crate::lang::parser::{BinOp, Expr, UnaryOp};
use crate::lang::synth::{is_pure_numeric_ast, pred_level, resolve_instance_open};
use crate::lang::{CompileError, Span};
use crate::syntax::LEVEL_ZERO;

impl<'a> LowerCtx<'a> {
    pub(super) fn lower_unary(
        &mut self,
        op: UnaryOp,
        operand_ast: &Expr,
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        match op {
            UnaryOp::Pos => self.lower_expr_expected(operand_ast, expected_ty),
            UnaryOp::Not => {
                let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
                let e = self.lower_expr_expected(operand_ast, Some(prop_sort))?;
                let not_c = self.mk_const_dotted("Not", &[])?;
                Ok(self.env.exprs.mk_app(not_c, e))
            }
            UnaryOp::BitNot => {
                let e = self.lower_expr_expected(operand_ast, expected_ty)?;
                let ty = self.infer_type_bvar(e, sp)?;
                if let Some(app) = self
                    .try_carrier_prim(ty, "complement", &[e])
                    .or_else(|| self.try_carrier_prim(ty, "not", &[e]))
                {
                    return Ok(app);
                }
                let u_sort = self.infer_sort_bvar(ty, sp)?;
                let u_ty = pred_level(&self.env.levels, u_sort);
                let inst = self.resolve_named_class_bvar("Complement", ty, u_ty, sp)?;
                let f = self.mk_const_dotted("Complement.complement", &[u_ty])?;
                Ok(self.env.exprs.mk_app_many(f, &[ty, inst, e]))
            }
            UnaryOp::Neg => {
                let e = self.lower_expr_expected(operand_ast, expected_ty)?;
                let ty = match expected_ty {
                    Some(t) if !matches!(self.env.exprs.kind(t), ExprKind::Sort(_)) => t,
                    _ => self.infer_type_bvar(e, sp)?,
                };
                let u_sort = self.infer_sort_bvar(ty, sp)?;
                let u_ty = pred_level(&self.env.levels, u_sort);
                let inst = self.resolve_named_class_bvar("Neg", ty, u_ty, sp)?;
                let neg_fn = self.mk_const_dotted("Neg.neg", &[u_ty])?;
                Ok(self.env.exprs.mk_app_many(neg_fn, &[ty, inst, e]))
            }
        }
    }

    fn lower_binary_operands_bidir(
        &mut self,
        lhs_ast: &Expr,
        rhs_ast: &Expr,
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<(ExprId, ExprId, ExprId), CompileError> {
        let l_num = is_pure_numeric_ast(lhs_ast);
        let r_num = is_pure_numeric_ast(rhs_ast);
        if !l_num && r_num {
            let lhs = self.lower_expr_expected(lhs_ast, expected_ty)?;
            let ty = self.infer_type_bvar(lhs, sp)?;
            let rhs = self.lower_expr_expected(rhs_ast, Some(ty))?;
            Ok((lhs, rhs, ty))
        } else if l_num && !r_num {
            let rhs = self.lower_expr_expected(rhs_ast, expected_ty)?;
            let ty = self.infer_type_bvar(rhs, sp)?;
            let lhs = self.lower_expr_expected(lhs_ast, Some(ty))?;
            Ok((lhs, rhs, ty))
        } else {
            let hint =
                expected_ty.filter(|&t| !matches!(self.env.exprs.kind(t), ExprKind::Sort(_)));
            let lhs = self.lower_expr_expected(lhs_ast, hint)?;
            let ty = match hint {
                Some(t) => t,
                None => self.infer_type_bvar(lhs, sp)?,
            };
            let rhs = self.lower_expr_expected(rhs_ast, Some(ty))?;
            Ok((lhs, rhs, ty))
        }
    }

    pub(super) fn lower_binary(
        &mut self,
        op: BinOp,
        lhs_ast: &Expr,
        rhs_ast: &Expr,
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        match op {
            BinOp::Or | BinOp::And => {
                let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
                let lhs = self.lower_expr_expected(lhs_ast, Some(prop_sort))?;
                let rhs = self.lower_expr_expected(rhs_ast, Some(prop_sort))?;
                let cname = if op == BinOp::Or { "Or" } else { "And" };
                let c = self.mk_const_dotted(cname, &[])?;
                Ok(self.env.exprs.mk_app_many(c, &[lhs, rhs]))
            }
            BinOp::BitAnd | BinOp::BitOr => {
                let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
                let is_prop_hint = expected_ty == Some(prop_sort);
                let lhs = self.lower_expr_expected(lhs_ast, None)?;
                let lhs_ty = self.infer_type_bvar(lhs, sp)?;
                let is_prop_lhs =
                    matches!(self.env.exprs.kind(lhs_ty), ExprKind::Sort(l) if l == LEVEL_ZERO);
                if is_prop_hint || is_prop_lhs {
                    let lhs = self.lower_expr_expected(lhs_ast, Some(prop_sort))?;
                    let rhs = self.lower_expr_expected(rhs_ast, Some(prop_sort))?;
                    let c =
                        self.mk_const_dotted(if op == BinOp::BitAnd { "And" } else { "Or" }, &[])?;
                    return Ok(self.env.exprs.mk_app_many(c, &[lhs, rhs]));
                }
                let (lhs, rhs, ty) =
                    self.lower_binary_operands_bidir(lhs_ast, rhs_ast, expected_ty, sp)?;
                let (cls, method, prim) = if op == BinOp::BitAnd {
                    ("And", "HAnd.hAnd", "land")
                } else {
                    ("Or", "HOr.hOr", "lor")
                };
                if let Some(app) = self.try_carrier_prim(ty, prim, &[lhs, rhs]) {
                    return Ok(app);
                }
                let u_sort = self.infer_sort_bvar(ty, sp)?;
                let u_ty = pred_level(&self.env.levels, u_sort);
                let inst = self.resolve_named_class_bvar(cls, ty, u_ty, sp);
                if let (Ok(f), Ok(i)) = (self.mk_const_dotted(method, &[u_ty, u_ty, u_ty]), inst) {
                    return Ok(self.env.exprs.mk_app_many(f, &[ty, ty, ty, i, lhs, rhs]));
                }
                self.try_carrier_prim(ty, prim, &[lhs, rhs]).ok_or_else(|| {
                    CompileError::new(
                        Some(sp),
                        format!("missing `{cls}` bitwise operation on carrier"),
                    )
                })
            }
            BinOp::Eq | BinOp::Ne => {
                let (lhs, rhs, ty) =
                    self.lower_binary_operands_bidir(lhs_ast, rhs_ast, None, sp)?;
                let u = self.infer_sort_bvar(ty, sp)?;
                let head = if op == BinOp::Eq { "Eq" } else { "Ne" };
                if let Ok(c) = self.mk_const_dotted(head, &[u]) {
                    Ok(self.env.exprs.mk_app_many(c, &[ty, lhs, rhs]))
                } else {
                    let eq_c = self.mk_const_dotted("Eq", &[u])?;
                    let eq_e = self.env.exprs.mk_app_many(eq_c, &[ty, lhs, rhs]);
                    let not_c = self.mk_const_dotted("Not", &[])?;
                    Ok(self.env.exprs.mk_app(not_c, eq_e))
                }
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let (lhs, rhs, ty) =
                    self.lower_binary_operands_bidir(lhs_ast, rhs_ast, None, sp)?;
                let (l, r, is_lt) = match op {
                    BinOp::Lt => (lhs, rhs, true),
                    BinOp::Le => (lhs, rhs, false),
                    BinOp::Gt => (rhs, lhs, true),
                    BinOp::Ge => (rhs, lhs, false),
                    _ => unreachable!(),
                };
                let u_sort = self.infer_sort_bvar(ty, sp)?;
                let u_ty = pred_level(&self.env.levels, u_sort);
                let (cls, op_nm, prim_sfx) = if is_lt {
                    ("LT", "LT.lt", "lt")
                } else {
                    ("LE", "LE.le", "le")
                };
                if let (Ok(f), Ok(inst)) = (
                    self.mk_const_dotted(op_nm, &[u_ty]),
                    self.resolve_named_class_bvar(cls, ty, u_ty, sp),
                ) {
                    return Ok(self.env.exprs.mk_app_many(f, &[ty, inst, l, r]));
                }
                if let Some(app) = self.try_carrier_prim(ty, prim_sfx, &[l, r]) {
                    return Ok(app);
                }
                Err(CompileError::new(
                    Some(sp),
                    format!("missing `{cls}` instance on comparison carrier"),
                ))
            }
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::FloorDiv
            | BinOp::Mod
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr => {
                let (lhs, rhs, ty) =
                    self.lower_binary_operands_bidir(lhs_ast, rhs_ast, expected_ty, sp)?;
                let u_sort = self.infer_sort_bvar(ty, sp)?;
                let u_ty = pred_level(&self.env.levels, u_sort);
                let (base_cls, h_inst_nm, h_op_nm, prim_sfx) = match op {
                    BinOp::Add => ("Add", "instHAdd", "HAdd.hAdd", "add"),
                    BinOp::Sub => ("Sub", "instHSub", "HSub.hSub", "sub"),
                    BinOp::Mul => ("Mul", "instHMul", "HMul.hMul", "mul"),
                    BinOp::Div | BinOp::FloorDiv => ("Div", "instHDiv", "HDiv.hDiv", "div"),
                    BinOp::Mod => ("Mod", "instHMod", "HMod.hMod", "mod"),
                    BinOp::BitXor => ("Xor", "instHXor", "HXor.hXor", "xor"),
                    BinOp::Shl => (
                        "ShiftLeft",
                        "instHShiftLeft",
                        "HShiftLeft.hShiftLeft",
                        "shiftLeft",
                    ),
                    BinOp::Shr => (
                        "ShiftRight",
                        "instHShiftRight",
                        "HShiftRight.hShiftRight",
                        "shiftRight",
                    ),
                    _ => unreachable!(),
                };
                if let (Ok(hop), Ok(ih), Ok(binst)) = (
                    self.mk_const_dotted(h_op_nm, &[u_ty, u_ty, u_ty]),
                    self.mk_const_dotted(h_inst_nm, &[u_ty]),
                    self.resolve_named_class_bvar(base_cls, ty, u_ty, sp),
                ) {
                    let hinst = self.env.exprs.mk_app_many(ih, &[ty, binst]);
                    return Ok(self
                        .env
                        .exprs
                        .mk_app_many(hop, &[ty, ty, ty, hinst, lhs, rhs]));
                }
                if let Some(app) = self.try_carrier_prim(ty, prim_sfx, &[lhs, rhs]) {
                    return Ok(app);
                }
                Err(CompileError::new(
                    Some(sp),
                    format!("missing `{base_cls}` operator on arithmetic carrier"),
                ))
            }
            BinOp::Pow => {
                let hint =
                    expected_ty.filter(|&t| !matches!(self.env.exprs.kind(t), ExprKind::Sort(_)));
                let lhs = self.lower_expr_expected(lhs_ast, hint)?;
                let ty = match hint {
                    Some(t) => t,
                    None => self.infer_type_bvar(lhs, sp)?,
                };
                let nat_ty = self.mk_const_dotted("Nat", &[])?;
                let rhs = self.lower_expr_expected(rhs_ast, Some(nat_ty))?;
                let u_sort = self.infer_sort_bvar(ty, sp)?;
                let u_ty = pred_level(&self.env.levels, u_sort);
                if let (Ok(pow_cls), Ok(hpow), Ok(ih)) = (
                    self.mk_const_dotted("Pow", &[u_ty, LEVEL_ZERO]),
                    self.mk_const_dotted("HPow.hPow", &[u_ty, LEVEL_ZERO, u_ty]),
                    self.mk_const_dotted("instHPow", &[u_ty, LEVEL_ZERO]),
                ) && let Ok(pinst) = self.run_in_open_tc(|sess, using_dicts, cur_depth| {
                    let pow_target = sess.tc.exprs.mk_app_many(pow_cls, &[ty, nat_ty]);
                    let t_open = sess.open_bvars(pow_target);
                    let io = resolve_instance_open(sess, using_dicts, cur_depth, t_open, sp)?;
                    Ok::<_, CompileError>(sess.close_to_bvars(io))
                }) {
                    let hinst = self.env.exprs.mk_app_many(ih, &[ty, nat_ty, pinst]);
                    return Ok(self
                        .env
                        .exprs
                        .mk_app_many(hpow, &[ty, nat_ty, ty, hinst, lhs, rhs]));
                }
                if let Some(app) = self.try_carrier_prim(ty, "pow", &[lhs, rhs]) {
                    return Ok(app);
                }
                Err(CompileError::new(Some(sp), "missing `Pow` instance"))
            }
        }
    }
}
