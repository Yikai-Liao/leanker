// SPDX-License-Identifier: BSD-2-Clause

//! Dependent match motives and recursor minor-premise lowering.

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::lang::inductive::prepare_rec_match_plan;
use crate::lang::lower::{BodyAcc, FnDeclKind, LowerCtx, span_err};
use crate::lang::parser::{Expr, MatchArm, Stmt};
use crate::lang::{CompileError, Span};
use crate::syntax::{format_name, intern_name_str};

fn abstract_subject(ctx: &mut LowerCtx<'_>, target: ExprId, subject: ExprId, depth: u32) -> ExprId {
    if target == subject {
        return ctx.env.exprs.mk_bvar(depth);
    }
    match ctx.env.exprs.kind(target) {
        ExprKind::App(f, a) => {
            let f = abstract_subject(ctx, f, subject, depth);
            let a = abstract_subject(ctx, a, subject, depth);
            ctx.env.exprs.mk_app(f, a)
        }
        ExprKind::Lam(n, bi, ty, body) => {
            let ty = abstract_subject(ctx, ty, subject, depth);
            let body = abstract_subject(ctx, body, subject, depth + 1);
            ctx.env.exprs.mk_lam(n, bi, ty, body)
        }
        ExprKind::Pi(n, bi, ty, body) => {
            let ty = abstract_subject(ctx, ty, subject, depth);
            let body = abstract_subject(ctx, body, subject, depth + 1);
            ctx.env.exprs.mk_pi(n, bi, ty, body)
        }
        ExprKind::Let(n, ty, val, body) => {
            let ty = abstract_subject(ctx, ty, subject, depth);
            let val = abstract_subject(ctx, val, subject, depth);
            let body = abstract_subject(ctx, body, subject, depth + 1);
            ctx.env.exprs.mk_let(n, ty, val, body)
        }
        ExprKind::Proj(n, i, e) => {
            let e = abstract_subject(ctx, e, subject, depth);
            ctx.env.exprs.mk_proj(n, i, e)
        }
        _ => target,
    }
}

impl<'a> LowerCtx<'a> {
    pub(super) fn lower_match_stmt(
        &mut self,
        subject: &Expr,
        arms: &[MatchArm],
        expected_goal: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        if arms.is_empty() {
            return Err(span_err(sp, "`match` must have at least 1 `case` arm"));
        }
        for arm in arms {
            if arm.is_wildcard {
                return Err(span_err(
                    arm.span,
                    "wildcard `case _:` is forbidden; `match` must exhaustively cover every constructor",
                ));
            }
        }
        let subj_e = self.lower_expr_expected(subject, None)?;
        let subj_ty = self.infer_type_bvar(subj_e, sp)?;
        let target_ty = expected_goal.ok_or_else(|| {
            span_err(
                sp,
                "functions using `match` must declare a return type annotation",
            )
        })?;
        let motive_sort = self.infer_sort_bvar(target_ty, sp)?;
        let plan = prepare_rec_match_plan(self.env, subj_ty, motive_sort, sp)?;
        if !plan.index_args.is_empty() {
            return Err(span_err(
                sp,
                "surface `match` supports uniform-parameter inductive types (`num_indices == 0`)",
            ));
        }

        let mut ordered_arms: Vec<Option<&MatchArm>> = vec![None; plan.ctors.len()];
        for arm in arms {
            let cand_id = if arm.ctor_path.len() == 1 {
                let direct = intern_name_str(&mut self.env.names, plan.ind_name, &arm.ctor_path[0]);
                if self.env.contains(direct) {
                    direct
                } else {
                    self.lookup_const_by_ident(&arm.ctor_path[0]).unwrap_or(0)
                }
            } else {
                let joined = arm.ctor_path.join(".");
                self.lookup_const_by_ident(&joined).unwrap_or(0)
            };
            let arm_err = |msg| Err(span_err(arm.span, msg));
            let Some(cidx) = plan.ctors.iter().position(|&(cid, _)| cid == cand_id) else {
                let ind_s = format_name(&self.env.names, plan.ind_name);
                return arm_err(format!(
                    "`{}` is not a constructor of `{ind_s}`",
                    arm.ctor_path.join(".")
                ));
            };
            if ordered_arms[cidx].is_some() {
                let cand_s = format_name(&self.env.names, cand_id);
                return arm_err(format!("duplicate `case` arm for `{cand_s}`"));
            }
            let expected_fields = plan.ctors[cidx].1 as usize;
            if arm.binders.len() != expected_fields {
                let cand_s = format_name(&self.env.names, cand_id);
                return arm_err(format!(
                    "constructor `{cand_s}` expects {expected_fields} field binder(s), got {}",
                    arm.binders.len()
                ));
            }
            ordered_arms[cidx] = Some(arm);
        }

        let mut missing = Vec::new();
        for (cidx, &(cid, _)) in plan.ctors.iter().enumerate() {
            if ordered_arms[cidx].is_none() {
                missing.push(format_name(&self.env.names, cid));
            }
        }
        if !missing.is_empty() {
            return Err(span_err(
                sp,
                format!(
                    "non-exhaustive `match`: missing constructor(s) {}",
                    missing.join(", ")
                ),
            ));
        }

        let abstracted_target = abstract_subject(self, target_ty, subj_e, 0);
        let motive_body = self.env.exprs.lift_loose_bvars(abstracted_target, 0, 1);
        let motive = self
            .env
            .exprs
            .mk_lam(0, BinderInfo::Default, subj_ty, motive_body);

        let matched_param_depth = match self.env.exprs.kind(subj_e) {
            ExprKind::BVar(i) if i < self.depth => Some(self.depth - 1 - i),
            _ => None,
        };
        let mut rec_app = plan.rec_const;
        for &p in &plan.param_args {
            rec_app = self.env.exprs.mk_app(rec_app, p);
        }
        rec_app = self.env.exprs.mk_app(rec_app, motive);

        for (cidx, &(_cid, nf_u32)) in plan.ctors.iter().enumerate() {
            let arm = ordered_arms[cidx].unwrap();
            let rec_ty = self.infer_type_bvar(rec_app, arm.span)?;
            let minor_ty = self.extract_pi_domain_bvar(rec_ty, arm.span)?;
            let nf = nf_u32 as usize;

            let saved_locals = self.locals.len();
            let base_frames = self.binder_frames.len();
            let saved_ihs = self.rec_ih_bindings.len();
            let mut recursive_fields = Vec::new();
            let mut cur_mty = minor_ty;
            let mut step = 0usize;
            while let Some((dom_bvar, next_body_bvar)) = self.try_peel_pi_bvar(cur_mty) {
                let bname = if step < nf {
                    arm.binders[step].clone()
                } else {
                    format!("_ih_{step}")
                };
                let def_depth = self.depth;
                let mut app_args = Vec::new();
                let head = self.env.exprs.unfold_apps(dom_bvar, &mut app_args);
                if step < nf
                    && matches!(self.env.exprs.kind(head), ExprKind::Const(cid, _) if cid == plan.ind_name)
                {
                    recursive_fields.push(def_depth);
                }
                let bid = intern_name_str(&mut self.env.names, 0, &bname);
                self.push_binder(bname, bid, BinderInfo::Default, dom_bvar);
                if step >= nf
                    && let (Some(mp), Some(&rf)) =
                        (matched_param_depth, recursive_fields.get(step - nf))
                {
                    self.rec_ih_bindings.push((mp, rf, def_depth));
                }
                cur_mty = next_body_bvar;
                step += 1;
            }
            if step < nf {
                while self.binder_frames.len() > base_frames {
                    self.pop_binder(saved_locals);
                }
                self.rec_ih_bindings.truncate(saved_ihs);
                return Err(span_err(
                    arm.span,
                    "recursor minor premise has fewer binders than constructor fields",
                ));
            }

            let arm_target = self.env.exprs.lift_loose_bvars(target_ty, 0, step as u32);
            let mut arm_acc = BodyAcc::default();
            if let Err(e) = self.lower_stmts(
                &arm.body,
                FnDeclKind::Def,
                None,
                (Some(arm_target), self.depth),
                &mut arm_acc,
            ) {
                self.rec_ih_bindings.truncate(saved_ihs);
                return Err(e);
            }
            let mut arm_val = if let Some(v) = arm_acc.final_val {
                v
            } else if let [Stmt::Expr { expr }] = arm.body.as_slice() {
                self.lower_expr_expected(expr, Some(arm_target))?
            } else {
                while self.binder_frames.len() > base_frames {
                    self.pop_binder(saved_locals);
                }
                return Err(span_err(
                    arm.span,
                    "`case` arm must conclude with `return <expr>`",
                ));
            };
            for (lid, lty, lval) in arm_acc.let_wrappers.into_iter().rev() {
                arm_val = self.env.exprs.mk_let(lid, lty, lval, arm_val);
                self.binder_frames.pop();
                self.depth -= 1;
            }
            while self.binder_frames.len() > base_frames {
                let fr = self.binder_frames.pop().unwrap();
                self.depth -= 1;
                arm_val = self.env.exprs.mk_lam(fr.name_id, fr.bi, fr.ty, arm_val);
            }
            self.locals.truncate(saved_locals);
            self.rec_ih_bindings.truncate(saved_ihs);
            rec_app = self.env.exprs.mk_app(rec_app, arm_val);
        }

        rec_app = self.env.exprs.mk_app(rec_app, subj_e);
        Ok(rec_app)
    }
}
