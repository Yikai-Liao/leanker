// SPDX-License-Identifier: BSD-2-Clause

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::lang::lower::{LocalSlot, LowerCtx, lk_attr_name};
use crate::lang::parser::{CallArg, Expr};
use crate::lang::synth::{pred_level, resolve_instance_open};
use crate::lang::{CompileError, CompileMode, Span, TODO_HOLE_BIT};
use crate::syntax::theory::{ConstantInfo, DeclKind, Safety};
use crate::syntax::{
    LEVEL_ONE, LEVEL_ZERO, LevelId, NameId, NatLit, format_name, intern_dotted_name,
    intern_level_imax, intern_level_max, intern_level_param, intern_level_succ, intern_name_str,
    lookup_dotted_name, parse_decimal_nat,
};

impl<'a> LowerCtx<'a> {
    pub(crate) fn try_carrier_prim(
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

    pub(crate) fn lower_level(&mut self, ast: &Expr) -> Result<LevelId, CompileError> {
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

    pub(crate) fn const_default_levels(&mut self, cid: NameId) -> ExprId {
        if let Some((self_id, _)) = self.self_ind_type
            && cid == self_id
        {
            return self.env.exprs.mk_const(&self.env.levels, cid, &[]);
        }
        let n = self.env.get(cid).map_or(0, |i| i.level_params.len());
        let zeros = vec![LEVEL_ZERO; n];
        self.env.exprs.mk_const(&self.env.levels, cid, &zeros)
    }

    pub(crate) fn resolve_head_method(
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

    pub(crate) fn lower_expr_expected(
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

    pub(super) fn lower_todo_hole(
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

    pub(super) fn lower_hoas_binder(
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

    pub(super) fn build_nat_ofnat(&mut self, dec: &str, sp: Span) -> Result<ExprId, CompileError> {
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

    pub(crate) fn resolve_named_class_bvar(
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
