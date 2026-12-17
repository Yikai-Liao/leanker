// SPDX-License-Identifier: BSD-2-Clause

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::lang::CompileError;
use crate::lang::Span;
use crate::lang::lower::{BodyAcc, FnDeclKind, LowerCtx, lk_attr_name, span_err};
use crate::lang::parser::{CallArg, Expr, Stmt};
use crate::syntax::{LEVEL_ZERO, intern_dotted_name, intern_name_str};

#[allow(
    clippy::too_many_arguments,
    reason = "the lowering operation needs its explicit lexical context"
)]
pub(super) fn lower_obtain(
    ctx: &mut LowerCtx<'_>,
    stmts: &[Stmt],
    idx: usize,
    decl_kind: FnDeclKind,
    implements_closed: Option<ExprId>,
    formal_ret: (Option<ExprId>, u32),
    witness: &str,
    hyp: &str,
    value: &Expr,
    span: Span,
    acc: &BodyAcc,
) -> Result<ExprId, crate::lang::CompileError> {
    let base_depth = ctx.depth;
    let base_locals = ctx.locals.len();
    let Expr::Call {
        func,
        args,
        span: call_span,
    } = value
    else {
        return Err(span_err(
            span,
            "obtain destructuring requires a call to lk.obtain",
        ));
    };
    if lk_attr_name(func) != Some("obtain") {
        return Err(span_err(
            *call_span,
            "obtain destructuring requires lk.obtain(exists)",
        ));
    }
    let [CallArg::Pos(hex_ast)] = args.as_slice() else {
        return Err(span_err(
            *call_span,
            "lk.obtain expects exactly 1 positional argument",
        ));
    };
    let hex = ctx.lower_expr_expected(hex_ast, None)?;
    let hex_ty = ctx.infer_type_bvar(hex, span)?;
    let exists_id = intern_dotted_name(&mut ctx.env.names, "Exists");
    let (levels, dom, pred) = ctx.run_in_open_tc(|sess, _, _| {
        let open_ty = sess.open_bvars(hex_ty);
        let whnf_ty = sess
            .whnf_open(open_ty)
            .map_err(|e| span_err(span, format!("cannot reduce existential type: {e}")))?;
        let mut args = Vec::new();
        let head = sess.tc.exprs.unfold_apps(whnf_ty, &mut args);
        let ExprKind::Const(cid, sl) = sess.tc.exprs.kind(head) else {
            return Err(span_err(span, "lk.obtain argument is not an Exists proof"));
        };
        if cid != exists_id || args.len() != 2 {
            return Err(span_err(span, "lk.obtain argument is not an Exists proof"));
        }
        Ok((
            sess.tc.exprs.level_slice(sl).to_vec(),
            sess.close_to_bvars(args[0]),
            sess.close_to_bvars(args[1]),
        ))
    })?;
    if levels.len() != 1 {
        return Err(span_err(span, "unexpected Exists universe arity"));
    }
    let goal_ty = ctx
        .expected_goal_bvar(
            decl_kind,
            implements_closed,
            formal_ret,
            acc.in_body_goal_ty,
            span,
        )
        .ok_or_else(|| {
            span_err(
                span,
                "lk.obtain requires an expected proposition for the remaining body",
            )
        })?;
    let lifted_goal = ctx.env.exprs.lift_loose_bvars(goal_ty, 0, 2);
    let witness_id = intern_name_str(&mut ctx.env.names, 0, witness);
    let hyp_id = intern_name_str(&mut ctx.env.names, 0, hyp);
    ctx.push_binder(witness.to_owned(), witness_id, BinderInfo::Default, dom);
    let pred_for_hyp = ctx.env.exprs.lift_loose_bvars(pred, 0, 1);
    let witness_bvar = ctx.env.exprs.mk_bvar(0);
    let hyp_ty = ctx.env.exprs.mk_app(pred_for_hyp, witness_bvar);
    ctx.push_binder(hyp.to_owned(), hyp_id, BinderInfo::Default, hyp_ty);

    let mut cont_acc = BodyAcc {
        in_body_goal_ty: Some(lifted_goal),
        ..BodyAcc::default()
    };
    ctx.lower_stmts(
        &stmts[idx + 1..],
        decl_kind,
        implements_closed,
        formal_ret,
        &mut cont_acc,
    )?;
    let mut cont_proof = cont_acc
        .final_val
        .ok_or_else(|| span_err(span, "lk.obtain body lacks a concluding proof"))?;
    for (lid, lty, lval) in cont_acc.let_wrappers.into_iter().rev() {
        cont_proof = ctx.env.exprs.mk_let(lid, lty, lval, cont_proof);
    }
    while ctx.depth > base_depth + 2 {
        ctx.pop_binder(base_locals);
    }
    ctx.pop_binder(base_locals);
    ctx.pop_binder(base_locals);

    let minor_body = ctx
        .env
        .exprs
        .mk_lam(hyp_id, BinderInfo::Default, hyp_ty, cont_proof);
    let goal_in_motive = ctx.env.exprs.lift_loose_bvars(goal_ty, 0, 1);
    let minor = ctx
        .env
        .exprs
        .mk_lam(witness_id, BinderInfo::Default, dom, minor_body);
    let motive = ctx
        .env
        .exprs
        .mk_lam(0, BinderInfo::Default, hex_ty, goal_in_motive);
    let rec = ctx.mk_const_dotted("Exists.rec", &levels)?;
    let elim = ctx
        .env
        .exprs
        .mk_app_many(rec, &[dom, pred, motive, minor, hex]);
    Ok(elim)
}

impl<'a> LowerCtx<'a> {
    pub(super) fn expected_goal_bvar(
        &mut self,
        decl_kind: FnDeclKind,
        implements_closed: Option<ExprId>,
        (formal_ret_ty, formal_param_count): (Option<ExprId>, u32),
        in_body_goal_ty: Option<ExprId>,
        sp: Span,
    ) -> Option<ExprId> {
        if decl_kind == FnDeclKind::Prop {
            return Some(self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO));
        }
        if let Some(g) = in_body_goal_ty {
            return Some(g);
        }
        if let Some(imp) = implements_closed {
            return self.peel_closed_pi_to_current_depth(imp, sp).ok();
        }
        formal_ret_ty.map(|rt| {
            let extra = self.depth - formal_param_count;
            if extra > 0 {
                self.env.exprs.lift_loose_bvars(rt, 0, extra)
            } else {
                rt
            }
        })
    }

    fn peel_closed_pi_to_current_depth(
        &mut self,
        closed_ty: ExprId,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        let frames = self.binder_frames.clone();
        self.env
            .with_scoped_tc(|sess| -> Result<ExprId, CompileError> {
                let mut cur_open = closed_ty;
                for frame in &frames {
                    let dom_open = sess.open_bvars(frame.ty);
                    let (_fv, fv_e) = {
                        let val_open = frame.let_val.map(|v| sess.open_bvars(v));
                        sess.push_binder_open(dom_open, val_open)
                    };
                    cur_open = sess
                        .whnf_open(cur_open)
                        .map_err(|e| span_err(sp, format!("WHNF error: {e}")))?;
                    let ExprKind::Pi(_, _, _, body) = sess.tc.exprs.kind(cur_open) else {
                        return Err(span_err(
                            sp,
                            "too many telescope binders for `implements=...` target type",
                        ));
                    };
                    cur_open = sess.tc.exprs.instantiate1(body, fv_e);
                }
                Ok(sess.close_to_bvars(cur_open))
            })
    }
}
