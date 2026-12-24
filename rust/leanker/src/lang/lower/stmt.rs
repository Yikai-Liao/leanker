// SPDX-License-Identifier: BSD-2-Clause

use crate::check::checker::ScopedTcSession;
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::io::mangle::decode_name;
use crate::lang::parser::{CallArg, Expr, Stmt};
use crate::lang::{CompileError, Span};
use crate::syntax::{
    LEVEL_ZERO, LevelId, NameId, format_name, intern_name_str, lookup_dotted_name,
};

use super::ctx::*;
use super::{BodyAcc, is_lk_call, parse_param_call_args};

impl<'a> LowerCtx<'a> {
    pub(crate) fn push_binder(
        &mut self,
        name: String,
        name_id: NameId,
        bi: BinderInfo,
        ty: ExprId,
    ) {
        let d = self.depth;
        self.locals.push(LocalSlot::Binder { name, def_depth: d });
        self.binder_frames.push(BinderFrame {
            name_id,
            bi,
            ty,
            let_val: None,
        });
        self.depth += 1;
    }

    pub(crate) fn pop_binder(&mut self, saved_locals_len: usize) {
        self.locals.truncate(saved_locals_len);
        self.binder_frames.pop();
        self.depth -= 1;
    }

    pub(crate) fn lower_stmts(
        &mut self,
        stmts: &[Stmt],
        decl_kind: FnDeclKind,
        implements_closed: Option<ExprId>,
        formal_ret: (Option<ExprId>, u32),
        acc: &mut BodyAcc,
    ) -> Result<(), CompileError> {
        for (idx, stmt) in stmts.iter().enumerate() {
            match stmt {
                Stmt::Pass => {}
                Stmt::Ellipsis => {
                    acc.saw_ellipsis = true;
                }
                Stmt::With { items, body, span } => {
                    let saved_using = self.using_dicts.len();
                    for item in items {
                        if is_lk_call(item, "using") {
                            let Expr::Call { args, .. } = item else {
                                unreachable!()
                            };
                            for arg in args {
                                let CallArg::Pos(d_ast) = arg else {
                                    return Err(span_err(
                                        *span,
                                        "`lk.using(...)` accepts only positional dictionaries",
                                    ));
                                };
                                let d_e = self.lower_expr_expected(d_ast, None)?;
                                self.using_dicts.push(UsingDict {
                                    expr: d_e,
                                    def_depth: self.depth,
                                });
                            }
                        } else {
                            return Err(span_err(
                                *span,
                                "only `with lk.using(...):` is supported in `lk`",
                            ));
                        }
                    }
                    self.lower_stmts(body, decl_kind, implements_closed, formal_ret, acc)?;
                    self.using_dicts.truncate(saved_using);
                }
                Stmt::Expr { expr } => {
                    if is_lk_call(expr, "have") {
                        self.lower_have(expr, "_have", acc)?;
                        continue;
                    }
                    if matches!(expr, Expr::StrLit(_, _) | Expr::Ellipsis(_)) {
                        if matches!(expr, Expr::Ellipsis(_)) {
                            acc.saw_ellipsis = true;
                        }
                        continue;
                    }
                    if is_lk_call(expr, "requires") || is_lk_call(expr, "given") {
                        let strict_spec_zone = is_lk_call(expr, "given");
                        if (strict_spec_zone
                            && (acc.saw_let_binding
                                || !acc.let_wrappers.is_empty()
                                || acc.in_body_goal_ty.is_some()))
                            || (!strict_spec_zone && !acc.let_wrappers.is_empty())
                        {
                            return Err(CompileError::new(
                                Some(expr.span()),
                                if strict_spec_zone {
                                    "`lk.given(...)` must precede `lk.ensures(...)` and local `let` bindings"
                                } else {
                                    "`lk.requires(...)` must precede local `let` bindings"
                                },
                            ));
                        }
                        let Expr::Call { args, .. } = expr else {
                            unreachable!()
                        };
                        for arg in args {
                            let (hname, hexpr) = match arg {
                                CallArg::Pos(e) => ("_h".to_owned(), e),
                                CallArg::Kw { name, value } => (name.clone(), value),
                            };
                            let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
                            let dom = self.lower_expr_expected(hexpr, Some(prop_sort))?;
                            let h_id = intern_name_str(&mut self.env.names, 0, &hname);
                            self.push_binder(hname, h_id, BinderInfo::Default, dom);
                        }
                    } else if is_lk_call(expr, "goal_type") || is_lk_call(expr, "ensures") {
                        if is_lk_call(expr, "ensures")
                            && (acc.saw_let_binding || !acc.let_wrappers.is_empty())
                        {
                            return Err(CompileError::new(
                                Some(expr.span()),
                                "`lk.ensures(...)` must precede local `let` bindings",
                            ));
                        }
                        let Expr::Call { args, span, .. } = expr else {
                            unreachable!()
                        };
                        let [CallArg::Pos(g_ast)] = args.as_slice() else {
                            return Err(span_err(
                                *span,
                                "`lk.goal_type` / `lk.ensures` expects 1 positional type expression",
                            ));
                        };
                        acc.in_body_goal_ty = Some(self.lower_expr_expected(g_ast, None)?);
                    } else {
                        return Err(CompileError::new(
                            Some(expr.span()),
                            "unsupported standalone expression statement in `lk` body",
                        ));
                    }
                }
                Stmt::Obtain {
                    witness,
                    hyp,
                    value,
                    span,
                } => {
                    acc.final_val = Some(crate::lang::obtain::lower_obtain(
                        self,
                        stmts,
                        idx,
                        decl_kind,
                        implements_closed,
                        formal_ret,
                        witness,
                        hyp,
                        value,
                        *span,
                        acc,
                    )?);
                    break;
                }
                Stmt::Assign {
                    target,
                    ty: None,
                    value,
                } => {
                    if is_lk_call(value, "param") {
                        if !acc.let_wrappers.is_empty() {
                            return Err(CompileError::new(
                                Some(value.span()),
                                "`lk.param(...)` must precede local `let` bindings",
                            ));
                        }
                        let Expr::Call { args, span, .. } = value else {
                            unreachable!()
                        };
                        let (ty_ast, bi) = parse_param_call_args(args, *span)?;
                        let dom = self.lower_expr_expected(ty_ast, None)?;
                        let pid = intern_name_str(&mut self.env.names, 0, target);
                        self.push_binder(target.clone(), pid, bi, dom);
                    } else if is_lk_call(value, "have") {
                        self.lower_have(value, target, acc)?;
                        if !target.starts_with('_') {
                            acc.checked_have_indices.push((
                                acc.let_wrappers.len() - 1,
                                target.clone(),
                                value.span(),
                            ));
                        }
                    } else {
                        acc.saw_let_binding = true;
                        let e = self.lower_expr_expected(value, None)?;
                        self.locals.push(LocalSlot::DagAlias {
                            name: target.clone(),
                            expr: e,
                            def_depth: self.depth,
                        });
                    }
                }
                Stmt::Assign {
                    target,
                    ty: Some(ty_ast),
                    value,
                } => {
                    let lty = self.lower_expr_expected(ty_ast, None)?;
                    let lval = self.lower_expr_expected(value, Some(lty))?;
                    let lid = intern_name_str(&mut self.env.names, 0, target);
                    acc.let_wrappers.push((lid, lty, lval));
                    acc.saw_let_binding = true;
                    self.push_binder(target.clone(), lid, BinderInfo::Default, lty);
                    if let Some(last) = self.binder_frames.last_mut() {
                        last.let_val = Some(lval);
                    }
                }
                Stmt::Assert { test, proof, span } => {
                    let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
                    let p_ty = self.lower_expr_expected(test, Some(prop_sort))?;
                    let Some(pr_ast) = proof else {
                        return Err(span_err(
                            *span,
                            "`assert` requires an explicit proof expression (`assert Goal, proof`)",
                        ));
                    };
                    let pr_val = self.lower_expr_expected(pr_ast, Some(p_ty))?;
                    if idx + 1 < stmts.len() {
                        let hid = intern_name_str(&mut self.env.names, 0, "_have");
                        acc.let_wrappers.push((hid, p_ty, pr_val));
                        acc.saw_let_binding = true;
                        self.push_binder("_have".to_owned(), hid, BinderInfo::Default, p_ty);
                    } else {
                        acc.final_assert_ty = Some(p_ty);
                        acc.final_val = Some(pr_val);
                    }
                }
                Stmt::Return { value, span } => {
                    let Some(v_ast) = value else {
                        return Err(span_err(
                            *span,
                            "empty `return` is not permitted in `lk` declarations",
                        ));
                    };
                    let mut exp = self.expected_goal_bvar(
                        decl_kind,
                        implements_closed,
                        formal_ret,
                        acc.in_body_goal_ty,
                        *span,
                    );
                    if is_lk_call(v_ast, "qed")
                        && let Expr::Call { args, .. } = v_ast
                        && let Some(goal) = args.iter().find_map(|a| {
                            if let CallArg::Pos(g) = a {
                                Some(g)
                            } else {
                                None
                            }
                        })
                        && exp.is_none_or(|ty| matches!(self.env.exprs.kind(ty), ExprKind::Sort(_)))
                    {
                        let sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
                        let goal_e = self.lower_expr_expected(goal, Some(sort))?;
                        acc.final_assert_ty = Some(goal_e);
                        exp = Some(goal_e);
                    }
                    acc.final_val = Some(self.lower_expr_expected(v_ast, exp)?);
                }
                Stmt::Match {
                    subject,
                    arms,
                    span,
                } => {
                    let exp = self.expected_goal_bvar(
                        decl_kind,
                        implements_closed,
                        formal_ret,
                        acc.in_body_goal_ty,
                        *span,
                    );
                    acc.final_val = Some(self.lower_match_stmt(subject, arms, exp, *span)?);
                }
            }
        }
        Ok(())
    }

    fn lower_have(
        &mut self,
        call: &Expr,
        target: &str,
        acc: &mut BodyAcc,
    ) -> Result<(), CompileError> {
        let Expr::Call { args, span, .. } = call else {
            unreachable!()
        };
        let prop = args
            .iter()
            .find_map(|a| {
                if let CallArg::Pos(e) = a {
                    Some(e)
                } else {
                    None
                }
            })
            .ok_or_else(|| span_err(*span, "`lk.have` expects a proposition"))?;
        let sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
        let prop_e = self.lower_expr_expected(prop, Some(sort))?;
        let proof = args
            .iter()
            .find_map(|a| match a {
                CallArg::Kw { name, value } if name == "by" => Some(value),
                _ => None,
            })
            .or_else(|| {
                args.iter()
                    .filter_map(|a| {
                        if let CallArg::Pos(e) = a {
                            Some(e)
                        } else {
                            None
                        }
                    })
                    .nth(1)
            });
        let pf_e = if let Some(p) = proof {
            self.lower_expr_expected(p, Some(prop_e))?
        } else {
            let mut result = None;
            for solver in ["refl", "decide", "simp", "ring", "omega"] {
                if let Ok(p) = self.invoke_solver(solver, &[], Some(prop_e), *span) {
                    result = Some(p);
                    break;
                }
            }
            result.ok_or_else(|| {
                span_err(*span, "no certifying solver proved `lk.have` proposition")
            })?
        };
        let hid = intern_name_str(&mut self.env.names, 0, target);
        acc.let_wrappers.push((hid, prop_e, pf_e));
        acc.saw_let_binding = true;
        self.push_binder(target.to_owned(), hid, BinderInfo::Default, prop_e);
        self.using_dicts.push(UsingDict {
            expr: self.env.exprs.mk_bvar(0),
            def_depth: self.depth,
        });
        if let Some(frame) = self.binder_frames.last_mut() {
            frame.let_val = Some(pf_e);
        }
        Ok(())
    }

    pub(crate) fn run_in_open_tc<R>(
        &mut self,
        f: impl FnOnce(&mut ScopedTcSession<'_>, &[UsingDict], u32) -> R,
    ) -> R {
        let frames = self.binder_frames.clone();
        let using = self.using_dicts.clone();
        let cur_depth = self.depth;
        self.env.with_scoped_tc(|sess| {
            for frame in &frames {
                let dom_open = sess.open_bvars(frame.ty);
                let _ = {
                    let val_open = frame.let_val.map(|v| sess.open_bvars(v));
                    sess.push_binder_open(dom_open, val_open)
                };
            }
            f(sess, &using, cur_depth)
        })
    }

    pub(crate) fn infer_type_bvar(
        &mut self,
        e_bvar: ExprId,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        if let ExprKind::Const(cid, sl) = self.env.exprs.kind(e_bvar)
            && let Some(info) = self.env.get(cid)
        {
            if info.level_params.is_empty() {
                return Ok(info.ty);
            }
            let lparams = info.level_params.clone();
            let raw_ty = info.ty;
            let us = self.env.exprs.level_slice(sl).to_vec();
            if lparams.len() == us.len() {
                return Ok(self.env.exprs.subst_levels(
                    &mut self.env.levels,
                    raw_ty,
                    &lparams,
                    &us,
                ));
            }
        }
        self.run_in_open_tc(|sess, _, _| {
            let e_open = sess.open_bvars(e_bvar);
            let ty_open = sess
                .infer_open(e_open)
                .map_err(|ke| span_err(sp, format!("cannot infer expression type: {ke}")))?;
            Ok(sess.close_to_bvars(ty_open))
        })
    }

    pub(crate) fn infer_sort_bvar(
        &mut self,
        ty_bvar: ExprId,
        sp: Span,
    ) -> Result<LevelId, CompileError> {
        self.run_in_open_tc(|sess, _, _| {
            let ty_open = sess.open_bvars(ty_bvar);
            sess.ensure_sort_open(ty_open)
                .map_err(|ke| span_err(sp, format!("expected Sort/Type: {ke}")))
        })
    }

    pub(crate) fn extract_pi_domain_bvar(
        &mut self,
        ty_bvar: ExprId,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        self.run_in_open_tc(|sess, _, _| {
            let open = sess.open_bvars(ty_bvar);
            let w = sess
                .whnf_open(open)
                .map_err(|ke| span_err(sp, format!("WHNF failed: {ke}")))?;
            let ExprKind::Pi(_, _, dom, _) = sess.tc.exprs.kind(w) else {
                return Err(span_err(sp, "expected function Pi type"));
            };
            Ok(sess.close_to_bvars(dom))
        })
    }

    pub(crate) fn try_peel_pi_bvar(&mut self, ty_bvar: ExprId) -> Option<(ExprId, ExprId)> {
        if let ExprKind::Pi(_, _, dom, body) = self.env.exprs.kind(ty_bvar) {
            return Some((dom, body));
        }
        self.run_in_open_tc(|sess, _, _| {
            let open = sess.open_bvars(ty_bvar);
            let w = sess.whnf_open(open).ok()?;
            let ExprKind::Pi(_, _, dom_open, body_bvar1) = sess.tc.exprs.kind(w) else {
                return None;
            };
            let dom_closed = sess.close_to_bvars(dom_open);
            let (_fv, fv_e) = sess.push_binder_open(dom_open, None);
            let body_open = sess.tc.exprs.instantiate1(body_bvar1, fv_e);
            let body_closed = sess.close_to_bvars(body_open);
            sess.pop_binder();
            Some((dom_closed, body_closed))
        })
    }

    pub(crate) fn mk_const_dotted(
        &mut self,
        dotted: &str,
        us: &[LevelId],
    ) -> Result<ExprId, CompileError> {
        let Some(nid) = lookup_dotted_name(&self.env.names, dotted) else {
            return Err(CompileError::new(
                None,
                format!("unknown kernel constant `{dotted}`"),
            ));
        };
        if !self.env.contains(nid) {
            return Err(CompileError::new(
                None,
                format!("unknown kernel constant `{dotted}`"),
            ));
        }
        Ok(self.env.exprs.mk_const(&self.env.levels, nid, us))
    }

    pub(crate) fn is_local_name(&self, ident: &str) -> bool {
        self.locals.iter().any(|sl| match sl {
            LocalSlot::Binder { name, .. } | LocalSlot::DagAlias { name, .. } => name == ident,
        })
    }

    fn try_dotted_chain(&self, ast: &Expr) -> Option<String> {
        match ast {
            Expr::Ident(s, _) => {
                if self.is_local_name(s) || s == "lk" {
                    return None;
                }
                if let Some(mapped) = self.mstate.imports.get(s) {
                    Some(mapped.clone())
                } else {
                    Some(s.clone())
                }
            }
            Expr::Attr { base, attr, .. } => {
                let pre = self.try_dotted_chain(base)?;
                Some(format!("{pre}.{attr}"))
            }
            _ => None,
        }
    }

    pub(crate) fn try_static_const_id(&mut self, ast: &Expr) -> Option<NameId> {
        if let Expr::Ident(s, _) = ast
            && !self.is_local_name(s)
        {
            if let Some((self_id, _)) = self.self_ind_type
                && format_name(&self.env.names, self_id) == *s
            {
                return Some(self_id);
            }
            if let Some(cid) = self.mstate.ind_reg.lookup_ctor_alias(s)
                && self.env.contains(cid)
            {
                return Some(cid);
            }
        }
        let dotted = self.try_dotted_chain(ast)?;
        self.lookup_const_by_ident(&dotted)
    }

    pub(crate) fn lookup_const_by_ident(&mut self, ident: &str) -> Option<NameId> {
        if let Some(mapped) = self.mstate.imports.get(ident).cloned()
            && let Some(nid) = lookup_dotted_name(&self.env.names, &mapped)
            && self.env.contains(nid)
        {
            return Some(nid);
        }
        if let Some(nid) = lookup_dotted_name(&self.env.names, ident)
            && self.env.contains(nid)
        {
            return Some(nid);
        }
        if let Ok(decoded) = decode_name(&mut self.env.names, ident)
            && self.env.contains(decoded)
        {
            return Some(decoded);
        }
        if let Some(cid) = self.mstate.ind_reg.lookup_ctor_alias(ident)
            && self.env.contains(cid)
        {
            return Some(cid);
        }
        None
    }
}
