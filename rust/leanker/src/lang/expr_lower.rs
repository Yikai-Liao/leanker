// SPDX-License-Identifier: BSD-2-Clause

//! Bidirectional expression, operator, HOAS binder, and certifying solver lowering for `lk`.

use crate::env::{ConstantInfo, DeclKind, Safety};
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::lang::lower::{LocalSlot, LowerCtx, lk_attr_name};
use crate::lang::parser::{BinOp, CallArg, Expr, UnaryOp};
use crate::lang::synth::{
    is_pure_numeric_ast, parse_bi_str, pred_level, reorder_struct_call_args, resolve_instance_open,
};
use crate::lang::{CompileError, CompileMode, Span, TODO_HOLE_BIT};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::NatLit;
use crate::solve::{
    HypEntry, linarith::prove_linarith, prove_refl, ring::prove_ring, simp::prove_simp,
};

impl<'a> LowerCtx<'a> {
    pub(super) fn lower_level(&mut self, ast: &Expr) -> Result<LevelId, CompileError> {
        match ast {
            Expr::IntLit(s, sp) => {
                let k = s
                    .parse::<u32>()
                    .map_err(|_| CompileError::new(Some(*sp), "level integer overflow"))?;
                let mut l = LevelArena::ZERO;
                for _ in 0..k {
                    l = self.env.levels.mk_succ(l);
                }
                Ok(l)
            }
            Expr::StrLit(s, _) | Expr::Ident(s, _) => {
                if let Some(&(_, pid)) = self.level_params.iter().find(|(n, _)| n == s) {
                    Ok(self.env.levels.mk_param(pid))
                } else {
                    let pid = self.env.names.parse_dotted(s);
                    Ok(self.env.levels.mk_param(pid))
                }
            }
            Expr::Call { func, args, span } => match lk_attr_name(func) {
                Some("lsucc" | "level_succ") => match args.as_slice() {
                    [CallArg::Pos(base)] => {
                        let b = self.lower_level(base)?;
                        Ok(self.env.levels.mk_succ(b))
                    }
                    [CallArg::Pos(base), CallArg::Pos(Expr::IntLit(ks, _))] => {
                        let mut l = self.lower_level(base)?;
                        for _ in 0..ks.parse::<u32>().unwrap_or(1) {
                            l = self.env.levels.mk_succ(l);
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
                    Ok(self.env.levels.mk_max(la, lb))
                }
                Some("limax" | "level_imax") => {
                    let [CallArg::Pos(a), CallArg::Pos(b)] = args.as_slice() else {
                        return Err(CompileError::new(Some(*span), "bad `lk.limax` args"));
                    };
                    let la = self.lower_level(a)?;
                    let lb = self.lower_level(b)?;
                    Ok(self.env.levels.mk_imax(la, lb))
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
        let zeros = vec![LevelArena::ZERO; n];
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
            let cand = self.env.names.mk_str(hcid, attr);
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
            let cand = self.env.names.mk_str(whcid, attr);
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
            Expr::Ident(name, sp) => self.resolve_ident(name, *sp),
            Expr::BoolLit(b, _) => {
                let cname = if *b { "Bool.true" } else { "Bool.false" };
                self.mk_const_dotted(cname, &[])
            }
            Expr::IntLit(dec, sp) => {
                if let Some(exp) = expected_ty
                    && !matches!(self.env.exprs.kind(exp), ExprKind::Sort(_))
                {
                    let nat_opt = self.env.names.lookup_dotted("Nat");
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
                        "prop" | "Prop" => {
                            Ok(self.env.exprs.mk_sort(&self.env.levels, LevelArena::ZERO))
                        }
                        "Type" | "type_" => {
                            Ok(self.env.exprs.mk_sort(&self.env.levels, LevelArena::ONE))
                        }
                        "nat" | "Nat" => self.mk_const_dotted("Nat", &[]),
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
                    if lp_len > 0 && lp_len == indices.len() {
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
                    let nid = self.env.names.mk_str(0, &params[0]);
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
            && self.env.names.display(self_id) == name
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
                    && u_sort != LevelArena::ZERO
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

    fn invoke_solver(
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
        let heap = &mut *self.heap;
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
                "ring" => prove_ring(sess, heap, goal_bvar, &hyps_bvar),
                "linarith" => prove_linarith(sess, heap, goal_bvar, &hyps_bvar),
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
        let todo_id = self.env.names.parse_dotted("__lk.todoAx");
        if !self.env.contains(todo_id) {
            let u_nm = self.env.names.mk_str(0, "u");
            let u_lvl = self.env.levels.mk_param(u_nm);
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
            "refl" | "simp" | "ring" | "linarith" => {
                self.invoke_solver(method, &pos, expected_ty, sp)
            }
            "todo" => self.lower_todo_hole(expected_ty, sp),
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
                let nl = NatLit::from_decimal_str(dec)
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
                let Some(nid) = self.env.names.lookup_dotted(cname) else {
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
                let nid = self.env.names.parse_dotted(sname);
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
                    self.env.names.parse_dotted(bname)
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
                    self.env.names.parse_dotted(bname)
                };
                let ty = self.lower_expr_expected(ty_ast, None)?;
                let val = self.lower_expr_expected(val_ast, None)?;
                let body = self.lower_expr_expected(body_ast, None)?;
                Ok(self.env.exprs.mk_let(nid, ty, val, body))
            }
            "forall" | "forall_implicit" | "forall_inst" => {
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
                let nid = self.env.names.mk_str(0, bname);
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
            self.env.names.parse_dotted(bname)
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
        let nl = NatLit::from_decimal_str(dec)
            .ok_or_else(|| CompileError::new(Some(sp), "invalid integer literal"))?;
        let raw_lit = self.env.exprs.intern_nat(nl);
        if let Some(inst_id) = self.env.names.lookup_dotted("instOfNatNat")
            && self.env.contains(inst_id)
        {
            let nat_ty = self.mk_const_dotted("Nat", &[])?;
            let inst_fn = self.env.exprs.mk_const(&self.env.levels, inst_id, &[]);
            let inst = self.env.exprs.mk_app(inst_fn, raw_lit);
            let ofnat = self.mk_const_dotted("OfNat.ofNat", &[LevelArena::ZERO])?;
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

    fn lower_unary(
        &mut self,
        op: UnaryOp,
        operand_ast: &Expr,
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        match op {
            UnaryOp::Pos => self.lower_expr_expected(operand_ast, expected_ty),
            UnaryOp::Not => {
                let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LevelArena::ZERO);
                let e = self.lower_expr_expected(operand_ast, Some(prop_sort))?;
                let not_c = self.mk_const_dotted("Not", &[])?;
                Ok(self.env.exprs.mk_app(not_c, e))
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

    fn lower_binary(
        &mut self,
        op: BinOp,
        lhs_ast: &Expr,
        rhs_ast: &Expr,
        expected_ty: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        match op {
            BinOp::Or | BinOp::And => {
                let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LevelArena::ZERO);
                let lhs = self.lower_expr_expected(lhs_ast, Some(prop_sort))?;
                let rhs = self.lower_expr_expected(rhs_ast, Some(prop_sort))?;
                let cname = if op == BinOp::Or { "Or" } else { "And" };
                let c = self.mk_const_dotted(cname, &[])?;
                Ok(self.env.exprs.mk_app_many(c, &[lhs, rhs]))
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
                if let ExprKind::Const(cid, _) = self.env.exprs.kind(ty) {
                    let prim = format!("{}.{prim_sfx}", self.env.names.display(cid));
                    if let Ok(f) = self.mk_const_dotted(&prim, &[]) {
                        return Ok(self.env.exprs.mk_app_many(f, &[l, r]));
                    }
                }
                Err(CompileError::new(
                    Some(sp),
                    format!("missing `{cls}` instance on comparison carrier"),
                ))
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                let (lhs, rhs, ty) =
                    self.lower_binary_operands_bidir(lhs_ast, rhs_ast, expected_ty, sp)?;
                let u_sort = self.infer_sort_bvar(ty, sp)?;
                let u_ty = pred_level(&self.env.levels, u_sort);
                let (base_cls, h_inst_nm, h_op_nm, prim_sfx) = match op {
                    BinOp::Add => ("Add", "instHAdd", "HAdd.hAdd", "add"),
                    BinOp::Sub => ("Sub", "instHSub", "HSub.hSub", "sub"),
                    BinOp::Mul => ("Mul", "instHMul", "HMul.hMul", "mul"),
                    BinOp::Div => ("Div", "instHDiv", "HDiv.hDiv", "div"),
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
                if let ExprKind::Const(cid, _) = self.env.exprs.kind(ty) {
                    let prim = format!("{}.{prim_sfx}", self.env.names.display(cid));
                    if let Ok(f) = self.mk_const_dotted(&prim, &[]) {
                        return Ok(self.env.exprs.mk_app_many(f, &[lhs, rhs]));
                    }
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
                let pow_cls = self.mk_const_dotted("Pow", &[u_ty, LevelArena::ZERO])?;
                let pow_target = self.env.exprs.mk_app_many(pow_cls, &[ty, nat_ty]);
                if let (Ok(hpow), Ok(ih)) = (
                    self.mk_const_dotted("HPow.hPow", &[u_ty, LevelArena::ZERO, u_ty]),
                    self.mk_const_dotted("instHPow", &[u_ty, LevelArena::ZERO]),
                ) && let Ok(pinst) = self.run_in_open_tc(|sess, using_dicts, cur_depth| {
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
                if let ExprKind::Const(cid, _) = self.env.exprs.kind(ty) {
                    let prim = format!("{}.pow", self.env.names.display(cid));
                    if let Ok(f) = self.mk_const_dotted(&prim, &[]) {
                        return Ok(self.env.exprs.mk_app_many(f, &[lhs, rhs]));
                    }
                }
                Err(CompileError::new(Some(sp), "missing `Pow` instance"))
            }
        }
    }
}
