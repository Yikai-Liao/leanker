// SPDX-License-Identifier: BSD-2-Clause

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::lang::lower::{LowerCtx, lk_attr_name};
use crate::lang::parser::{CallArg, Expr};
use crate::lang::synth::{is_pure_numeric_ast, parse_bi_str, pred_level, reorder_struct_call_args};
use crate::lang::{CompileError, Span};
use crate::solve::{
    HypEntry, linarith::prove_linarith, prove_omega, prove_refl, ring::prove_ring, simp::prove_simp,
};
use crate::syntax::{
    LEVEL_ZERO, intern_dotted_name, intern_name_str, lookup_dotted_name, parse_decimal_nat,
};

impl<'a> LowerCtx<'a> {
    pub(super) fn lower_call(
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

    pub(crate) fn invoke_solver(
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
}
