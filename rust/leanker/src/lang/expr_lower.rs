// SPDX-License-Identifier: BSD-2-Clause

//! Bidirectional expression, operator, HOAS binder, and certifying solver lowering for `lk`.

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::lang::lower::{LocalSlot, LowerCtx, lk_attr_name};
use crate::lang::parser::{CallArg, Expr};
use crate::lang::synth::{
    is_pure_numeric_ast, parse_bi_str, pred_level, reorder_struct_call_args, resolve_instance_open,
};
use crate::lang::{CompileError, CompileMode, Span, TODO_HOLE_BIT};
use crate::solve::{
    HypEntry, linarith::prove_linarith, prove_omega, prove_refl, ring::prove_ring, simp::prove_simp,
};
use crate::syntax::theory::{ConstantInfo, DeclKind, Safety};
use crate::syntax::{
    LEVEL_ONE, LEVEL_ZERO, LevelId, NameId, NatLit, format_name, intern_dotted_name,
    intern_level_imax, intern_level_max, intern_level_param, intern_level_succ, intern_name_str,
    lookup_dotted_name, parse_decimal_nat,
};

impl<'a> LowerCtx<'a> {
    pub(super) fn try_carrier_prim(
        &mut self,
        ty: ExprId,
        sfx: &str,
        args: &[ExprId],
    ) -> Option<ExprId> {
        let ExprKind::Const(cid, _) = self.env.exprs.kind(ty) else {
            return None;
        };
        let prim = format!("{}.{sfx}", format_name(&self.env.names, cid));
        let f = self.mk_const_dotted(&prim, &[]).ok()?;
        Some(self.env.exprs.mk_app_many(f, args))
    }

    fn is_universe_level_expr(&self, ast: &Expr) -> bool {
        match ast {
            Expr::IntLit(s, _) => matches!(s.as_str(), "0" | "1"),
            Expr::Ident(name, _) => self.level_params.iter().any(|(n, _)| n == name),
            _ => false,
        }
    }

    pub(super) fn lower_level(&mut self, ast: &Expr) -> Result<LevelId, CompileError> {
        match ast {
            Expr::IntLit(s, sp) => {
                let k = s
                    .parse::<u32>()
                    .map_err(|_| CompileError::new(Some(*sp), "level integer overflow"))?;
                Ok((0..k).fold(LEVEL_ZERO, |l, _| {
                    intern_level_succ(&mut self.env.levels, l)
                }))
            }
            Expr::StrLit(s, _) | Expr::Ident(s, _) => {
                if let Some(&(_, pid)) = self.level_params.iter().find(|(n, _)| n == s) {
                    Ok(intern_level_param(&mut self.env.levels, pid))
                } else {
                    let pid = intern_dotted_name(&mut self.env.names, s);
                    Ok(intern_level_param(&mut self.env.levels, pid))
                }
            }
            Expr::Call { func, args, span } => match lk_attr_name(func) {
                Some("lsucc" | "level_succ") => match args.as_slice() {
                    [CallArg::Pos(base)] => {
                        let b = self.lower_level(base)?;
                        Ok(intern_level_succ(&mut self.env.levels, b))
                    }
                    [CallArg::Pos(base), CallArg::Pos(Expr::IntLit(ks, _))] => {
                        let mut l = self.lower_level(base)?;
                        for _ in 0..ks.parse::<u32>().unwrap_or(1) {
                            l = intern_level_succ(&mut self.env.levels, l);
                        }
                        Ok(l)
                    }
                    _ => Err(CompileError::new(Some(*span), "bad `lk.lsucc` args")),
                },
                Some("lmax" | "level_max") => {
                    let [CallArg::Pos(a), CallArg::Pos(b)] = args.as_slice() else {
                        return Err(CompileError::new(Some(*span), "bad `lk.lmax` args"));
                    };
                    let la = self.lower_level(a)?;
                    let lb = self.lower_level(b)?;
                    Ok(intern_level_max(&mut self.env.levels, la, lb))
                }
                Some("limax" | "level_imax") => {
                    let [CallArg::Pos(a), CallArg::Pos(b)] = args.as_slice() else {
                        return Err(CompileError::new(Some(*span), "bad `lk.limax` args"));
                    };
                    let la = self.lower_level(a)?;
                    let lb = self.lower_level(b)?;
                    Ok(intern_level_imax(&mut self.env.levels, la, lb))
                }
                _ => Err(CompileError::new(
                    Some(*span),
                    "unsupported universe level expression",
                )),
            },
            _ => Err(CompileError::new(
                Some(ast.span()),
                "invalid universe level AST",
            )),
        }
    }

    pub(super) fn const_default_levels(&mut self, cid: NameId) -> ExprId {
        if let Some((self_id, _)) = self.self_ind_type
            && cid == self_id
        {
            return self.env.exprs.mk_const(&self.env.levels, cid, &[]);
        }
        let n = self.env.get(cid).map_or(0, |i| i.level_params.len());
        let zeros = vec![LEVEL_ZERO; n];
        self.env.exprs.mk_const(&self.env.levels, cid, &zeros)
    }

    pub(super) fn resolve_head_method(
        &mut self,
        base_ty_bvar: ExprId,
        attr: &str,
        sp: Span,
    ) -> Result<NameId, CompileError> {
        let mut tmp = Vec::new();
        let syn_head = self.env.exprs.unfold_apps(base_ty_bvar, &mut tmp);
        if let ExprKind::Const(hcid, _) = self.env.exprs.kind(syn_head) {
            let cand = intern_name_str(&mut self.env.names, hcid, attr);
            if self.env.contains(cand) {
                return Ok(cand);
            }
        }
        let whnf_head_opt = self.run_in_open_tc(|sess, _, _| {
            let open = sess.open_bvars(base_ty_bvar);
            let w = sess.whnf_open(open).ok()?;
            let mut a = Vec::new();
            let h = sess.tc.exprs.unfold_apps(w, &mut a);
            if let ExprKind::Const(hcid, _) = sess.tc.exprs.kind(h) {
                Some(hcid)
            } else {
                None
            }
        });
        if let Some(whcid) = whnf_head_opt {
            let cand = intern_name_str(&mut self.env.names, whcid, attr);
            if self.env.contains(cand) {
                return Ok(cand);
            }
        }
        Err(CompileError::new(
            Some(sp),
            format!("unknown field or method `.{attr}` on receiver expression"),
        ))
    }

    pub(super) fn lower_expr_expected(
        &mut self,
        ast: &Expr,
        expected_ty: Option<ExprId>,
    ) -> Result<ExprId, CompileError> {
        match ast {
            Expr::Ident(name, sp) => {
                if name == "Proof" {
                    Ok(self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO))
                } else if name == "bool" {
                    self.mk_const_dotted("Bool", &[])
                } else {
                    self.resolve_ident(name, *sp)
                }
            }
            Expr::BoolLit(b, _) => {
                let cname = if *b { "Bool.true" } else { "Bool.false" };
                self.mk_const_dotted(cname, &[])
            }
            Expr::IntLit(dec, sp) => {
                if let Some(exp) = expected_ty
                    && !matches!(self.env.exprs.kind(exp), ExprKind::Sort(_))
                {
                    let nat_opt = lookup_dotted_name(&self.env.names, "Nat");
                    if !matches!(self.env.exprs.kind(exp), ExprKind::Const(c, _) if Some(c) == nat_opt)
                    {
                        return self.build_ofnat_for_type(exp, dec, *sp);
                    }
                }
                self.build_nat_ofnat(dec, *sp)
            }
            Expr::StrLit(s, _) => Ok(self.env.exprs.intern_str(s)),
            Expr::Attr { base, attr, span } => {
                if let Some(tag) = lk_attr_name(ast) {
                    return match tag {
                        "prop" | "Prop" | "Proof" => {
                            Ok(self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO))
                        }
                        "Type" | "type_" => Ok(self.env.exprs.mk_sort(&self.env.levels, LEVEL_ONE)),
                        "nat" | "Nat" => self.mk_const_dotted("Nat", &[]),
                        "bool" | "Bool" => self.mk_const_dotted("Bool", &[]),
                        "int" | "Int" | "int_" => self.mk_const_dotted("Int", &[]),
                        other => Err(CompileError::new(
                            Some(*span),
                            format!("unknown `lk.{other}` carrier"),
                        )),
                    };
                }
                if let Some(cid) = self.try_static_const_id(ast) {
                    return Ok(self.const_default_levels(cid));
                }
                let base_e = self.lower_expr_expected(base, None)?;
                let base_ty = self.infer_type_bvar(base_e, *span)?;
                let mut targs = Vec::new();
                let syn_head = self.env.exprs.unfold_apps(base_ty, &mut targs);
                if let ExprKind::Const(scid, _) = self.env.exprs.kind(syn_head)
                    && let Some((_, _, fnames)) = self.mstate.ind_reg.structs.get(&scid)
                    && let Some(fidx) = fnames.iter().position(|n| n == attr)
                {
                    return Ok(self.env.exprs.mk_proj(scid, fidx as u32, base_e));
                }
                let mcid = self.resolve_head_method(base_ty, attr, *span)?;
                self.apply_const_callable(mcid, None, &[base_e], &[], *span)
            }
            Expr::Subscript {
                base,
                indices,
                span,
            } => {
                if let Some(cid) = self.try_static_const_id(base) {
                    let lp_len = self.env.get(cid).map_or(0, |i| i.level_params.len());
                    if lp_len > 0
                        && lp_len == indices.len()
                        && indices.iter().all(|idx| self.is_universe_level_expr(idx))
                    {
                        let mut lvls = Vec::with_capacity(indices.len());
                        for idx in indices {
                            lvls.push(self.lower_level(idx)?);
                        }
                        return Ok(self.env.exprs.mk_const(&self.env.levels, cid, &lvls));
                    }
                    let mut c = self.const_default_levels(cid);
                    for idx in indices {
                        let a = self.lower_expr_expected(idx, None)?;
                        c = self.env.exprs.mk_app(c, a);
                    }
                    return Ok(c);
                }
                Err(CompileError::new(
                    Some(*span),
                    "unsupported subscript expression",
                ))
            }
            Expr::IfExpr {
                cond,
                then_branch,
                else_branch,
                span,
            } => {
                let bool_ty = self.mk_const_dotted("Bool", &[])?;
                let cond_e = self.lower_expr_expected(cond, Some(bool_ty))?;
                let then_e = self.lower_expr_expected(then_branch, expected_ty)?;
                let res_ty = match expected_ty {
                    Some(ty) if !matches!(self.env.exprs.kind(ty), ExprKind::Sort(_)) => ty,
                    _ => self.infer_type_bvar(then_e, *span)?,
                };
                let else_e = self.lower_expr_expected(else_branch, Some(res_ty))?;
                let u = self.infer_sort_bvar(res_ty, *span)?;
                let motive_body = self.env.exprs.lift_loose_bvars(res_ty, 0, 1);
                let motive = self
                    .env
                    .exprs
                    .mk_lam(0, BinderInfo::Default, bool_ty, motive_body);
                let rec = self.mk_const_dotted("Bool.rec", &[u])?;
                Ok(self
                    .env
                    .exprs
                    .mk_app_many(rec, &[motive, else_e, then_e, cond_e]))
            }
            Expr::Call { func, args, span } => self.lower_call(func, args, expected_ty, *span),
            Expr::Unary { op, operand, span } => self.lower_unary(*op, operand, expected_ty, *span),
            Expr::Binary { op, lhs, rhs, span } => {
                self.lower_binary(*op, lhs, rhs, expected_ty, *span)
            }
            Expr::Lambda { params, body, span } => {
                if let Some(exp) = expected_ty
                    && params.len() == 1
                    && let Some((dom, cod)) = self.try_peel_pi_bvar(exp)
                {
                    let nid = intern_name_str(&mut self.env.names, 0, &params[0]);
                    let saved = self.locals.len();
                    self.push_binder(params[0].clone(), nid, BinderInfo::Default, dom);
                    let b_e = self.lower_expr_expected(body, Some(cod))?;
                    self.pop_binder(saved);
                    return Ok(self.env.exprs.mk_lam(nid, BinderInfo::Default, dom, b_e));
                }
                Err(CompileError::new(
                    Some(*span),
                    "bare `lambda` requires an expected Pi type or `lk.forall`/`lk.exists`/`lk.lam`",
                ))
            }
            _ => Err(CompileError::new(
                Some(ast.span()),
                "unsupported expression form in `lk`",
            )),
        }
    }

    fn resolve_ident(&mut self, name: &str, sp: Span) -> Result<ExprId, CompileError> {
        for slot in self.locals.iter().rev() {
            match slot {
                LocalSlot::Binder {
                    name: bname,
                    def_depth,
                } if bname == name => {
                    let idx = self.depth - 1 - *def_depth;
                    return Ok(self.env.exprs.mk_bvar(idx));
                }
                LocalSlot::DagAlias {
                    name: aname,
                    expr,
                    def_depth,
                } if aname == name => {
                    let e = *expr;
                    let dd = *def_depth;
                    return Ok(
                        if self.depth > dd && self.env.exprs.loose_bvar_range(e) > 0 {
                            self.env.exprs.lift_loose_bvars(e, 0, self.depth - dd)
                        } else {
                            e
                        },
                    );
                }
                _ => {}
            }
        }
        if let Some((self_id, _)) = self.self_ind_type
            && format_name(&self.env.names, self_id) == name
        {
            return Ok(self.env.exprs.mk_const(&self.env.levels, self_id, &[]));
        }
        match name {
            "bool" => return self.mk_const_dotted("Bool", &[]),
            "str" => return self.mk_const_dotted("String", &[]),
            "int" => return self.mk_const_dotted("Int", &[]),
            _ => {}
        }
        if let Some(nid) = self.lookup_const_by_ident(name) {
            return Ok(self.const_default_levels(nid));
        }
        Err(CompileError::new(
            Some(sp),
            format!("unbound identifier `{name}`"),
        ))
    }

    fn lower_call(
        &mut self,
        func: &Expr,
        args: &[CallArg],
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        if let Expr::Ident(fname, _) = func
            && let Some((cur_nm, param_depths)) = self.cur_fn_sig.clone()
            && fname == &cur_nm
            && args.len() == param_depths.len()
            && args.iter().all(|a| matches!(a, CallArg::Pos(_)))
        {
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                let CallArg::Pos(ast) = arg else {
                    unreachable!()
                };
                values.push(self.lower_expr_expected(ast, None)?);
            }
            for &(mp_depth, rf_depth, ih_depth) in self.rec_ih_bindings.iter().rev() {
                if let Some(mp_idx) = param_depths.iter().position(|&d| d == mp_depth)
                    && values.get(mp_idx)
                        == Some(&self.env.exprs.mk_bvar(self.depth - 1 - rf_depth))
                    && values.iter().enumerate().all(|(i, &v)| {
                        i == mp_idx || v == self.env.exprs.mk_bvar(self.depth - 1 - param_depths[i])
                    })
                {
                    return Ok(self.env.exprs.mk_bvar(self.depth - 1 - ih_depth));
                }
            }
        }
        if let Some(lk_fn) = lk_attr_name(func) {
            return self.lower_lk_call(lk_fn, args, expected_ty, sp);
        }

        if let Some(cid) = self.try_static_const_id(func) {
            if let Some((self_id, _)) = self.self_ind_type
                && cid == self_id
            {
                let mut cur = self.env.exprs.mk_const(&self.env.levels, cid, &[]);
                for a in args {
                    let CallArg::Pos(ae) = a else {
                        return Err(CompileError::new(Some(sp), "unexpected keyword arg"));
                    };
                    let v = self.lower_expr_expected(ae, None)?;
                    cur = self.env.exprs.mk_app(cur, v);
                }
                return Ok(cur);
            }

            // 1. Check `Struct` constructor call `S(f0, f1)` or `S(b=f1, a=f0)`.
            if let Some((mk_id, num_params, fnames)) =
                self.mstate.ind_reg.structs.get(&cid).cloned()
            {
                let has_kw = args.iter().any(|a| matches!(a, CallArg::Kw { .. }));
                let is_ctor_call = if has_kw
                    || num_params == 0
                    || (args.len() == fnames.len() && args.len() != num_params)
                {
                    true
                } else if args.len() == fnames.len() && !args.is_empty() {
                    if let CallArg::Pos(first) = &args[0]
                        && let Ok(fe) = self.lower_expr_expected(first, None)
                    {
                        self.infer_sort_bvar(fe, sp).is_err()
                    } else {
                        false
                    }
                } else {
                    false
                };
                if is_ctor_call {
                    let ordered = reorder_struct_call_args(args, &fnames, sp)?;
                    return self.apply_const_callable(mk_id, None, &[], &ordered, sp);
                }
            }

            // 2. Check scalar carrier conversion `T(n)` via `@Nat.cast`.
            if let [CallArg::Pos(arg_ast)] = args
                && let Some(info) = self.env.get(cid).cloned()
                && !matches!(self.env.exprs.kind(info.ty), ExprKind::Pi(_, _, _, _))
                && info.level_params.is_empty()
            {
                let ty_e = self.const_default_levels(cid);
                if let Ok(u_sort) = self.infer_sort_bvar(ty_e, sp)
                    && u_sort != LEVEL_ZERO
                {
                    if is_pure_numeric_ast(arg_ast) {
                        return self.lower_expr_expected(arg_ast, Some(ty_e));
                    }
                    let val_e = self.lower_expr_expected(arg_ast, None)?;
                    let u_ty = pred_level(&self.env.levels, u_sort);
                    let ncast = self.resolve_named_class_bvar("NatCast", ty_e, u_ty, sp)?;
                    let cast_fn = self.mk_const_dotted("Nat.cast", &[u_ty])?;
                    return Ok(self.env.exprs.mk_app_many(cast_fn, &[ty_e, ncast, val_e]));
                }
            }

            if args.is_empty() {
                return Ok(self.const_default_levels(cid));
            }
            return self.apply_const_callable(cid, None, &[], args, sp);
        }

        // 3. Subscripted constant call `Pair[lk.Nat](10, 20)` or `Const[u](a, b)`.
        if let Expr::Subscript { base, indices, .. } = func
            && let Some(cid) = self.try_static_const_id(base)
        {
            if let Some((mk_id, num_params, fnames)) =
                self.mstate.ind_reg.structs.get(&cid).cloned()
                && indices.len() == num_params
            {
                let mut pre = Vec::with_capacity(indices.len());
                for idx in indices {
                    pre.push(self.lower_expr_expected(idx, None)?);
                }
                let ordered = reorder_struct_call_args(args, &fnames, sp)?;
                return self.apply_const_callable(mk_id, None, &pre, &ordered, sp);
            }
            let lp_len = self.env.get(cid).map_or(0, |i| i.level_params.len());
            if lp_len > 0 && lp_len == indices.len() {
                let mut lvls = Vec::with_capacity(indices.len());
                for idx in indices {
                    lvls.push(self.lower_level(idx)?);
                }
                return self.apply_const_callable(cid, Some(lvls), &[], args, sp);
            }
        }

        // 4. Generalized `<HeadTy>.<method>(args...)` receiver-first dot call.
        if let Expr::Attr {
            base,
            attr,
            span: asp,
        } = func
        {
            let base_e = self.lower_expr_expected(base, None)?;
            let base_ty = self.infer_type_bvar(base_e, *asp)?;
            let mcid = self.resolve_head_method(base_ty, attr, *asp)?;
            return self.apply_const_callable(mcid, None, &[base_e], args, sp);
        }

        // 5. Local function / expression call `f(a, b)`.
        let mut cur = self.lower_expr_expected(func, None)?;
        for arg in args {
            let CallArg::Pos(a_ast) = arg else {
                return Err(CompileError::new(
                    Some(sp),
                    "unexpected keyword argument on local call",
                ));
            };
            let cur_ty = self.infer_type_bvar(cur, sp)?;
            let dom_opt = self.extract_pi_domain_bvar(cur_ty, sp).ok();
            let a_e = self.lower_expr_expected(a_ast, dom_opt)?;
            cur = self.env.exprs.mk_app(cur, a_e);
        }
        Ok(cur)
    }

    pub(super) fn invoke_solver(
        &mut self,
        solver: &str,
        extra_args: &[&Expr],
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        let goal_bvar = expected_ty.ok_or_else(|| {
            CompileError::new(
                Some(sp),
                format!("`lk.{solver}(...)` requires a known target proposition goal"),
            )
        })?;
        let mut extra_hyps_bvar = Vec::with_capacity(extra_args.len());
        for &a in extra_args {
            let e = self.lower_expr_expected(a, None)?;
            let ty = self.infer_type_bvar(e, sp)?;
            extra_hyps_bvar.push((e, ty));
        }

        let frames = self.binder_frames.clone();
        let using = self.using_dicts.clone();
        let cur_depth = self.depth;
        self.env.with_scoped_tc(|sess| {
            let mut hyps_bvar: Vec<HypEntry> = Vec::new();
            for (idx, frame) in frames.iter().enumerate() {
                let dom_open = sess.open_bvars(frame.ty);
                let _ = {
                    let val_open = frame.let_val.map(|v| sess.open_bvars(v));
                    sess.push_binder_open(dom_open, val_open)
                };
                let rel = cur_depth - 1 - (idx as u32);
                let b_e = sess.tc.exprs.mk_bvar(rel);
                let lifted_ty = sess.tc.exprs.lift_loose_bvars(frame.ty, 0, rel + 1);
                hyps_bvar.push(HypEntry {
                    name: Some(frame.name_id),
                    expr: b_e,
                    ty: lifted_ty,
                });
            }
            for ud in &using {
                let e = if cur_depth > ud.def_depth && sess.tc.exprs.loose_bvar_range(ud.expr) > 0 {
                    sess.tc
                        .exprs
                        .lift_loose_bvars(ud.expr, 0, cur_depth - ud.def_depth)
                } else {
                    ud.expr
                };
                let eo = sess.open_bvars(e);
                if let Ok(to) = sess.infer_open(eo) {
                    let tb = sess.close_to_bvars(to);
                    hyps_bvar.push(HypEntry {
                        name: None,
                        expr: e,
                        ty: tb,
                    });
                }
            }
            for (e, ty) in extra_hyps_bvar {
                hyps_bvar.push(HypEntry {
                    name: None,
                    expr: e,
                    ty,
                });
            }

            let res = match solver {
                "refl" => prove_refl(sess, goal_bvar),
                "simp" => prove_simp(sess, goal_bvar, &hyps_bvar, &[]),
                "ring" => prove_ring(sess, goal_bvar, &hyps_bvar),
                "linarith" => prove_linarith(sess, goal_bvar, &hyps_bvar),
                "decide" => crate::solve::decide::prove_decide(sess, &hyps_bvar, goal_bvar),
                "omega" => prove_omega(sess, goal_bvar, &hyps_bvar),
                "linear" => prove_omega(sess, goal_bvar, &hyps_bvar)
                    .or_else(|_| prove_linarith(sess, goal_bvar, &hyps_bvar)),
                _ => unreachable!(),
            };
            res.map_err(|se| CompileError::new(Some(sp), se.to_string()))
        })
    }

    fn lower_todo_hole(
        &mut self,
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        if self.mode == CompileMode::Verify {
            return Err(CompileError::new(
                Some(sp),
                "`lk.todo()` proof holes are rejected in `lk.verify` mode",
            ));
        }
        let goal_ty = expected_ty.ok_or_else(|| {
            CompileError::new(Some(sp), "`lk.todo()` requires an expected target type")
        })?;
        let u_sort = self.infer_sort_bvar(goal_ty, sp)?;
        let todo_id = intern_dotted_name(&mut self.env.names, "__lk.todoAx");
        if !self.env.contains(todo_id) {
            let u_nm = intern_name_str(&mut self.env.names, 0, "u");
            let u_lvl = intern_level_param(&mut self.env.levels, u_nm);
            let sort_u = self.env.exprs.mk_sort(&self.env.levels, u_lvl);
            let b0 = self.env.exprs.mk_bvar(0);
            let ty = self.env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, b0);
            self.env
                .insert(ConstantInfo {
                    name: todo_id,
                    level_params: vec![u_nm],
                    ty,
                    safety: Safety::Safe,
                    order_id: 0,
                    kind: DeclKind::Axiom,
                })
                .map_err(|e| CompileError::new(Some(sp), e.to_string()))?;
            self.const_masks.insert(todo_id, TODO_HOLE_BIT);
        }
        self.mstate.has_todo_holes = true;
        let c = self
            .env
            .exprs
            .mk_const(&self.env.levels, todo_id, &[u_sort]);
        Ok(self.env.exprs.mk_app(c, goal_ty))
    }

    fn lower_lk_call(
        &mut self,
        method: &str,
        args: &[CallArg],
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        let pos: Vec<&Expr> = args
            .iter()
            .filter_map(|a| match a {
                CallArg::Pos(e) => Some(e),
                CallArg::Kw { .. } => None,
            })
            .collect();

        match method {
            "calc" => self.lower_calc(&pos, expected_ty, sp),
            "refl" | "simp" | "ring" | "linarith" | "decide" | "omega" | "linear" => {
                self.invoke_solver(method, &pos, expected_ty, sp)
            }
            "todo" => self.lower_todo_hole(expected_ty, sp),
            "qed" => {
                let sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
                let target = if let Some(goal) = pos.first() {
                    self.lower_expr_expected(goal, Some(sort))?
                } else {
                    expected_ty.ok_or_else(|| {
                        CompileError::new(Some(sp), "`lk.qed()` requires a target proposition")
                    })?
                };
                if let Some(proof) = args.iter().find_map(|a| match a {
                    CallArg::Kw { name, value } if name == "by" => Some(value),
                    _ => None,
                }) {
                    self.lower_expr_expected(proof, Some(target))
                } else {
                    let mut last = None;
                    for solver in ["refl", "decide", "simp", "ring", "omega"] {
                        match self.invoke_solver(solver, &[], Some(target), sp) {
                            Ok(p) => return Ok(p),
                            Err(e) => last = Some(e),
                        }
                    }
                    Err(last.unwrap_or_else(|| {
                        CompileError::new(Some(sp), "no certifying solver proved `lk.qed` goal")
                    }))
                }
            }
            "bvar" => {
                let [Expr::IntLit(s, _)] = pos.as_slice() else {
                    return Err(CompileError::new(
                        Some(sp),
                        "`lk._raw.bvar(idx)` expects int",
                    ));
                };
                let idx = s
                    .parse::<u32>()
                    .map_err(|_| CompileError::new(Some(sp), "bvar overflow"))?;
                Ok(self.env.exprs.mk_bvar(idx))
            }
            "fvar" => {
                let [Expr::IntLit(s, _)] = pos.as_slice() else {
                    return Err(CompileError::new(
                        Some(sp),
                        "`lk._raw.fvar(id)` expects int",
                    ));
                };
                let id = s
                    .parse::<u32>()
                    .map_err(|_| CompileError::new(Some(sp), "fvar overflow"))?;
                Ok(self.env.exprs.mk_fvar(id))
            }
            "sort" => {
                let [lvl_ast] = pos.as_slice() else {
                    return Err(CompileError::new(
                        Some(sp),
                        "`lk._raw.sort(lvl)` expects 1 arg",
                    ));
                };
                let lid = self.lower_level(lvl_ast)?;
                Ok(self.env.exprs.mk_sort(&self.env.levels, lid))
            }
            "nat_lit" => {
                let dec = match pos.as_slice() {
                    [Expr::IntLit(s, _)] | [Expr::StrLit(s, _)] => s.as_str(),
                    _ => return Err(CompileError::new(Some(sp), "bad `nat_lit` arg")),
                };
                let nl = parse_decimal_nat(dec)
                    .ok_or_else(|| CompileError::new(Some(sp), "invalid decimal nat_lit"))?;
                Ok(self.env.exprs.intern_nat(nl))
            }
            "str_lit" => {
                let [Expr::StrLit(s, _)] = pos.as_slice() else {
                    return Err(CompileError::new(Some(sp), "bad `str_lit` arg"));
                };
                Ok(self.env.exprs.intern_str(s))
            }
            "const" => {
                let (cname, lvls_ast) = match pos.as_slice() {
                    [Expr::StrLit(s, _)] => (s.as_str(), None),
                    [Expr::StrLit(s, _), Expr::List(ls, _)] => (s.as_str(), Some(ls.as_slice())),
                    _ => return Err(CompileError::new(Some(sp), "bad `const` args")),
                };
                let Some(nid) = lookup_dotted_name(&self.env.names, cname) else {
                    return Err(CompileError::new(
                        Some(sp),
                        format!("unknown constant `{cname}`"),
                    ));
                };
                if !self.env.contains(nid) {
                    return Err(CompileError::new(
                        Some(sp),
                        format!("unknown constant `{cname}`"),
                    ));
                }
                let mut lvec = Vec::new();
                if let Some(ls) = lvls_ast {
                    for l_ast in ls {
                        lvec.push(self.lower_level(l_ast)?);
                    }
                }
                Ok(self.env.exprs.mk_const(&self.env.levels, nid, &lvec))
            }
            "app" | "apply" => {
                if pos.len() < 2 {
                    return Err(CompileError::new(
                        Some(sp),
                        "`app(f, a, ...)` requires >= 2 args",
                    ));
                }
                let mut cur = self.lower_expr_expected(pos[0], None)?;
                for a_ast in &pos[1..] {
                    let a = self.lower_expr_expected(a_ast, None)?;
                    cur = self.env.exprs.mk_app(cur, a);
                }
                Ok(cur)
            }
            "proj" => {
                let [Expr::StrLit(sname, _), Expr::IntLit(idxs, _), s_ast] = pos.as_slice() else {
                    return Err(CompileError::new(Some(sp), "bad `proj` args"));
                };
                let idx = idxs
                    .parse::<u32>()
                    .map_err(|_| CompileError::new(Some(sp), "proj idx overflow"))?;
                let nid = intern_dotted_name(&mut self.env.names, sname);
                let se = self.lower_expr_expected(s_ast, None)?;
                Ok(self.env.exprs.mk_proj(nid, idx, se))
            }
            "raw_lam" | "raw_pi" => {
                let is_pi = method == "raw_pi";
                let [
                    Expr::StrLit(bname, _),
                    Expr::StrLit(bi_s, _),
                    dom_ast,
                    body_ast,
                ] = pos.as_slice()
                else {
                    return Err(CompileError::new(Some(sp), "bad `raw_lam`/`raw_pi` args"));
                };
                let bi = parse_bi_str(bi_s, sp)?;
                let nid = if bname == "[anonymous]" {
                    0
                } else {
                    intern_dotted_name(&mut self.env.names, bname)
                };
                let dom = self.lower_expr_expected(dom_ast, None)?;
                let body = self.lower_expr_expected(body_ast, None)?;
                Ok(if is_pi {
                    self.env.exprs.mk_pi(nid, bi, dom, body)
                } else {
                    self.env.exprs.mk_lam(nid, bi, dom, body)
                })
            }
            "raw_let" => {
                let [Expr::StrLit(bname, _), ty_ast, val_ast, body_ast] = pos.as_slice() else {
                    return Err(CompileError::new(Some(sp), "bad `raw_let` args"));
                };
                let nid = if bname == "[anonymous]" {
                    0
                } else {
                    intern_dotted_name(&mut self.env.names, bname)
                };
                let ty = self.lower_expr_expected(ty_ast, None)?;
                let val = self.lower_expr_expected(val_ast, None)?;
                let body = self.lower_expr_expected(body_ast, None)?;
                Ok(self.env.exprs.mk_let(nid, ty, val, body))
            }
            "forall" | "forall_implicit" | "forall_inst" => {
                if method == "forall"
                    && let [
                        Expr::GenComp {
                            body,
                            var,
                            domain,
                            guard,
                            span,
                        },
                    ] = pos.as_slice()
                {
                    return self.lower_gen_comp_quantifier(
                        method,
                        body,
                        var,
                        domain,
                        guard.as_deref(),
                        *span,
                    );
                }
                let mut bi = match method {
                    "forall_implicit" => BinderInfo::Implicit,
                    "forall_inst" => BinderInfo::InstImplicit,
                    _ => BinderInfo::Default,
                };
                for a in args {
                    if let CallArg::Kw { name, value } = a {
                        match (name.as_str(), value) {
                            ("inst", Expr::BoolLit(true, _)) => bi = BinderInfo::InstImplicit,
                            ("implicit", Expr::BoolLit(true, _)) => bi = BinderInfo::Implicit,
                            _ => {}
                        }
                    }
                }
                let [dom_ast, lam_ast] = pos.as_slice() else {
                    return Err(CompileError::new(
                        Some(sp),
                        "`lk.forall(dom, lambda x: body)` expects 2 positional args",
                    ));
                };
                self.lower_hoas_binder(true, bi, None, dom_ast, lam_ast, sp)
            }
            "lam" | "pi" | "lam_inst" | "lam_implicit" => {
                let is_pi = method == "pi";
                let default_bi = match method {
                    "lam_inst" => BinderInfo::InstImplicit,
                    "lam_implicit" => BinderInfo::Implicit,
                    _ => BinderInfo::Default,
                };
                match pos.as_slice() {
                    [dom_ast, lam_ast] => {
                        self.lower_hoas_binder(is_pi, default_bi, None, dom_ast, lam_ast, sp)
                    }
                    [
                        Expr::StrLit(bname, _),
                        Expr::StrLit(bi_s, _),
                        dom_ast,
                        lam_ast,
                    ] => {
                        let bi = parse_bi_str(bi_s, sp)?;
                        self.lower_hoas_binder(is_pi, bi, Some(bname), dom_ast, lam_ast, sp)
                    }
                    _ => Err(CompileError::new(Some(sp), "bad `lam`/`pi` args")),
                }
            }
            "let_" => {
                let [
                    Expr::StrLit(bname, _),
                    ty_ast,
                    val_ast,
                    Expr::Lambda { params, body, .. },
                ] = pos.as_slice()
                else {
                    return Err(CompileError::new(Some(sp), "bad `let_` args"));
                };
                let [pname] = params.as_slice() else {
                    return Err(CompileError::new(Some(sp), "`let_` lambda expects 1 param"));
                };
                let ty = self.lower_expr_expected(ty_ast, None)?;
                let val = self.lower_expr_expected(val_ast, Some(ty))?;
                let nid = intern_name_str(&mut self.env.names, 0, bname);
                let saved = self.locals.len();
                self.push_binder(pname.clone(), nid, BinderInfo::Default, ty);
                let b_e = self.lower_expr_expected(body, None)?;
                self.pop_binder(saved);
                Ok(self.env.exprs.mk_let(nid, ty, val, b_e))
            }
            "implies" => {
                let [p_ast, q_ast] = pos.as_slice() else {
                    return Err(CompileError::new(
                        Some(sp),
                        "`lk.implies(P, Q)` expects 2 args",
                    ));
                };
                let p = self.lower_expr_expected(p_ast, None)?;
                let q = self.lower_expr_expected(q_ast, None)?;
                let q_lifted = self.env.exprs.lift_loose_bvars(q, 0, 1);
                Ok(self.env.exprs.mk_pi(0, BinderInfo::Default, p, q_lifted))
            }
            "exists" => {
                if let [
                    Expr::GenComp {
                        body,
                        var,
                        domain,
                        guard,
                        span,
                    },
                ] = pos.as_slice()
                {
                    return self.lower_gen_comp_quantifier(
                        method,
                        body,
                        var,
                        domain,
                        guard.as_deref(),
                        *span,
                    );
                }
                let [dom_ast, lam_ast] = pos.as_slice() else {
                    return Err(CompileError::new(
                        Some(sp),
                        "`lk.exists(dom, lambda x: body)` expects 2 args",
                    ));
                };
                let dom = self.lower_expr_expected(dom_ast, None)?;
                let u = self.infer_sort_bvar(dom, sp)?;
                let pred =
                    self.lower_hoas_binder(false, BinderInfo::Default, None, dom_ast, lam_ast, sp)?;
                let ex_c = self.mk_const_dotted("Exists", &[u])?;
                Ok(self.env.exprs.mk_app_many(ex_c, &[dom, pred]))
            }
            "nat" => {
                let [arg] = pos.as_slice() else {
                    return Err(CompileError::new(Some(sp), "`lk.nat(x)` expects 1 arg"));
                };
                if let Expr::IntLit(dec, _) = arg {
                    self.build_nat_ofnat(dec, sp)
                } else {
                    self.lower_expr_expected(arg, None)
                }
            }
            other => Err(CompileError::new(
                Some(sp),
                format!("unsupported `lk.{other}(...)` call"),
            )),
        }
    }

    fn lower_hoas_binder(
        &mut self,
        is_pi: bool,
        bi: BinderInfo,
        explicit_name: Option<&str>,
        dom_ast: &Expr,
        lam_ast: &Expr,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        let Expr::Lambda { params, body, .. } = lam_ast else {
            return Err(CompileError::new(
                Some(sp),
                "expected `lambda x: ...` as second argument of binder",
            ));
        };
        let [pname] = params.as_slice() else {
            return Err(CompileError::new(
                Some(sp),
                "HOAS binder `lambda` must bind exactly 1 variable",
            ));
        };
        let dom = self.lower_expr_expected(dom_ast, None)?;
        let bname = explicit_name.unwrap_or(pname.as_str());
        let nid = if bname == "[anonymous]" {
            0
        } else {
            intern_dotted_name(&mut self.env.names, bname)
        };
        let saved = self.locals.len();
        self.push_binder(pname.clone(), nid, bi, dom);
        let body_e = self.lower_expr_expected(body, None)?;
        self.pop_binder(saved);
        Ok(if is_pi {
            self.env.exprs.mk_pi(nid, bi, dom, body_e)
        } else {
            self.env.exprs.mk_lam(nid, bi, dom, body_e)
        })
    }

    fn build_nat_ofnat(&mut self, dec: &str, sp: Span) -> Result<ExprId, CompileError> {
        let nl = parse_decimal_nat(dec)
            .ok_or_else(|| CompileError::new(Some(sp), "invalid integer literal"))?;
        let raw_lit = self.env.exprs.intern_nat(nl);
        if let Some(inst_id) = lookup_dotted_name(&self.env.names, "instOfNatNat")
            && self.env.contains(inst_id)
        {
            let nat_ty = self.mk_const_dotted("Nat", &[])?;
            let inst_fn = self.env.exprs.mk_const(&self.env.levels, inst_id, &[]);
            let inst = self.env.exprs.mk_app(inst_fn, raw_lit);
            let ofnat = self.mk_const_dotted("OfNat.ofNat", &[LEVEL_ZERO])?;
            Ok(self.env.exprs.mk_app_many(ofnat, &[nat_ty, raw_lit, inst]))
        } else {
            Ok(raw_lit)
        }
    }

    fn build_ofnat_for_type(
        &mut self,
        ty_bvar: ExprId,
        dec: &str,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        let k = dec
            .parse::<u64>()
            .map_err(|_| CompileError::new(Some(sp), "OfNat literal overflow"))?;
        let u_sort = self.infer_sort_bvar(ty_bvar, sp)?;
        let u_ty = pred_level(&self.env.levels, u_sort);
        let raw_k = self.env.exprs.intern_nat(NatLit::Small(k));
        let ofnat = self.mk_const_dotted("OfNat.ofNat", &[u_ty])?;
        let inst = match k {
            0 => {
                let z = self.resolve_named_class_bvar("Zero", ty_bvar, u_ty, sp)?;
                let to0 = self.mk_const_dotted("Zero.toOfNat0", &[u_ty])?;
                self.env.exprs.mk_app_many(to0, &[ty_bvar, z])
            }
            1 => {
                let o = self.resolve_named_class_bvar("One", ty_bvar, u_ty, sp)?;
                let to1 = self.mk_const_dotted("One.toOfNat1", &[u_ty])?;
                self.env.exprs.mk_app_many(to1, &[ty_bvar, o])
            }
            _ => {
                let km1 = self.build_nat_ofnat(&(k - 1).to_string(), sp)?;
                let km2 = self.build_nat_ofnat(&(k - 2).to_string(), sp)?;
                let nz_succ = self.mk_const_dotted("Nat.instNeZeroSucc", &[])?;
                let nz_pf = self.env.exprs.mk_app(nz_succ, km2);
                let alt_hadd = self.mk_const_dotted("Nat.instAtLeastTwoHAddOfNat", &[])?;
                let alt_pf = self.env.exprs.mk_app_many(alt_hadd, &[km1, nz_pf]);
                let ncast = self.resolve_named_class_bvar("NatCast", ty_bvar, u_ty, sp)?;
                let inst_alt = self.mk_const_dotted("instOfNatAtLeastTwo", &[u_ty])?;
                self.env
                    .exprs
                    .mk_app_many(inst_alt, &[ty_bvar, raw_k, ncast, alt_pf])
            }
        };
        Ok(self.env.exprs.mk_app_many(ofnat, &[ty_bvar, raw_k, inst]))
    }

    pub(super) fn resolve_named_class_bvar(
        &mut self,
        class_name: &str,
        carrier_ty_bvar: ExprId,
        u_ty: LevelId,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        let cls_c = self.mk_const_dotted(class_name, &[u_ty])?;
        let target_bvar = self.env.exprs.mk_app(cls_c, carrier_ty_bvar);
        self.run_in_open_tc(|sess, using_dicts, cur_depth| {
            let target_open = sess.open_bvars(target_bvar);
            let inst_open = resolve_instance_open(sess, using_dicts, cur_depth, target_open, sp)?;
            Ok(sess.close_to_bvars(inst_open))
        })
    }
}
