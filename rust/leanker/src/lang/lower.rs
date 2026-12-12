// SPDX-License-Identifier: BSD-2-Clause

//! Domain-agnostic bidirectional CIC lowerer and kernel `TypeChecker` admission gate
//! for the 21-primitive Python 3.12+ `lk` language.

use std::collections::{BTreeSet, HashMap};

use crate::env::{
    ConstantInfo, DeclKind, DeclSigMeta, Environment, ParamMeta, Reducibility, Safety,
};
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::io::lift::expr_axiom_mask;
use crate::io::mangle::decode_name;
use crate::lang::inductive::{
    InductiveRegistry, lower_struct_def, lower_type_union_def, prepare_rec_match_plan,
};
use crate::lang::parser::{CallArg, Decorator, Expr, FnDef, Item, MatchArm, Module, Stmt};
use crate::lang::{CompileError, CompileMode, CompileReport, CompiledDecl, Span};
use crate::level::{LevelArena, LevelId, NameId};
use crate::tc::ScopedTcSession;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FnDeclKind {
    Def,
    Prop,
    Theorem,
    Axiom,
}

#[derive(Clone)]
pub(super) enum LocalSlot {
    Binder {
        name: String,
        def_depth: u32,
    },
    DagAlias {
        name: String,
        expr: ExprId,
        def_depth: u32,
    },
}

#[derive(Clone)]
pub(super) struct BinderFrame {
    pub(super) name_id: NameId,
    pub(super) bi: BinderInfo,
    pub(super) ty: ExprId, // well-scoped at `BVar` depth == index in `binder_frames`
    pub(super) let_val: Option<ExprId>,
}

#[derive(Clone)]
pub(super) struct UsingDict {
    pub(super) expr: ExprId,
    pub(super) def_depth: u32,
}

pub(super) struct ModuleState {
    pub(super) imports: HashMap<String, String>,
    pub(super) ind_reg: InductiveRegistry,
    pub(super) has_todo_holes: bool,
}

pub(super) struct LowerCtx<'a> {
    pub(super) env: &'a mut Environment,
    pub(super) const_masks: &'a mut HashMap<NameId, u32>,
    pub(super) axiom_names: &'a mut Vec<String>,
    pub(super) mstate: &'a mut ModuleState,
    pub(super) mode: CompileMode,
    pub(super) level_params: Vec<(String, NameId)>,
    pub(super) locals: Vec<LocalSlot>,
    pub(super) binder_frames: Vec<BinderFrame>,
    pub(super) using_dicts: Vec<UsingDict>,
    pub(super) self_ind_type: Option<(NameId, usize)>,
    pub(super) depth: u32,
}

pub(crate) fn lower_module(
    env: &mut Environment,
    const_masks: &mut HashMap<NameId, u32>,
    axiom_names: &mut Vec<String>,
    module: &Module,
    mode: CompileMode,
) -> Result<CompileReport, CompileError> {
    let mut mstate = ModuleState {
        imports: HashMap::new(),
        ind_reg: InductiveRegistry::default(),
        has_todo_holes: false,
    };
    let mut compiled = Vec::new();
    let mut decls = Vec::new();

    for item in &module.items {
        match item {
            Item::Import | Item::IgnoreAssign => {}
            Item::FromImport {
                module: mod_path,
                names,
            } => {
                register_from_import(&mut mstate.imports, mod_path, names);
            }
            Item::StructDef(sdef) => {
                let mut tmp_reg = std::mem::take(&mut mstate.ind_reg);
                let res = lower_struct_def(
                    env,
                    &mut tmp_reg,
                    const_masks,
                    sdef,
                    |env_in, masks_in, self_id, tparams, prev_fields, ty_ast| {
                        lower_ind_field_ty(
                            (env_in, masks_in, axiom_names, &mut mstate, mode),
                            (self_id, tparams, prev_fields),
                            ty_ast,
                        )
                    },
                );
                mstate.ind_reg = tmp_reg;
                for d in res? {
                    compiled.push(d.export_name.clone());
                    decls.push(d);
                }
            }
            Item::TypeUnion(udef) => {
                let mut tmp_reg = std::mem::take(&mut mstate.ind_reg);
                let res = lower_type_union_def(
                    env,
                    &mut tmp_reg,
                    const_masks,
                    udef,
                    |env_in, masks_in, self_id, tparams, prev_fields, ty_ast| {
                        lower_ind_field_ty(
                            (env_in, masks_in, axiom_names, &mut mstate, mode),
                            (self_id, tparams, prev_fields),
                            ty_ast,
                        )
                    },
                );
                mstate.ind_reg = tmp_reg;
                for d in res? {
                    compiled.push(d.export_name.clone());
                    decls.push(d);
                }
            }
            Item::FnDef(fdef) => {
                let rec = lower_fn_def(env, const_masks, axiom_names, &mut mstate, mode, fdef)?;
                compiled.push(rec.export_name.clone());
                decls.push(rec);
            }
        }
    }

    Ok(CompileReport {
        compiled_constants: compiled,
        compiled_decls: decls,
        has_todo_holes: mstate.has_todo_holes,
    })
}

fn register_from_import(
    imports: &mut HashMap<String, String>,
    mod_path: &[String],
    names: &[(String, String)],
) {
    if mod_path.first().map(String::as_str) == Some("typing")
        || mod_path.first().map(String::as_str) == Some("collections")
    {
        return;
    }
    if mod_path.len() >= 2 && mod_path[0] == "leanker" && mod_path[1] == "env" {
        let prefix = mod_path[2..].join(".");
        for (orig, alias) in names {
            let full = if prefix.is_empty() {
                orig.clone()
            } else {
                format!("{prefix}.{orig}")
            };
            imports.insert(alias.clone(), full);
        }
        return;
    }
    if mod_path.first().map(String::as_str) == Some("leanker") {
        return;
    }
    // Sibling proof module imports (e.g. `from statements import TargetProp`).
    for (orig, alias) in names {
        if orig != "annotations" {
            imports.insert(alias.clone(), orig.clone());
        }
    }
}

fn lower_ind_field_ty(
    (env, const_masks, axiom_names, mstate, mode): (
        &mut Environment,
        &mut HashMap<NameId, u32>,
        &mut Vec<String>,
        &mut ModuleState,
        CompileMode,
    ),
    (self_id, tparams, prev_fields): (NameId, &[String], &[(String, ExprId)]),
    ty_ast: &Expr,
) -> Result<ExprId, CompileError> {
    let type0 = env.exprs.mk_sort(&env.levels, LevelArena::ONE);
    let mut ctx = LowerCtx {
        env,
        const_masks,
        axiom_names,
        mstate,
        mode,
        level_params: Vec::new(),
        locals: Vec::new(),
        binder_frames: Vec::new(),
        using_dicts: Vec::new(),
        self_ind_type: Some((self_id, tparams.len())),
        depth: 0,
    };
    for tp in tparams {
        let pid = ctx.env.names.mk_str(0, tp);
        ctx.push_binder(tp.clone(), pid, BinderInfo::Default, type0);
    }
    for (fnm, _bref) in prev_fields {
        let fid = ctx.env.names.mk_str(0, fnm);
        ctx.push_binder(fnm.clone(), fid, BinderInfo::Default, type0);
    }
    ctx.lower_expr_expected(ty_ast, None)
}

#[derive(Default)]
struct BodyAcc {
    let_wrappers: Vec<(NameId, ExprId, ExprId)>,
    in_body_goal_ty: Option<ExprId>,
    final_val: Option<ExprId>,
    final_assert_ty: Option<ExprId>,
    saw_ellipsis: bool,
}

fn lower_fn_def(
    env: &mut Environment,
    const_masks: &mut HashMap<NameId, u32>,
    axiom_names: &mut Vec<String>,
    mstate: &mut ModuleState,
    mode: CompileMode,
    fdef: &FnDef,
) -> Result<CompiledDecl, CompileError> {
    let mut decl_kind = FnDeclKind::Def;
    let mut export_name: Option<String> = None;
    let mut dec_levels: Vec<String> = Vec::new();
    let mut custom_red: Option<Reducibility> = None;
    let mut implements_ast: Option<Expr> = None;

    for dec in &fdef.decorators {
        let last = dec.path.last().map(String::as_str).unwrap_or("");
        match last {
            "theorem" => {
                decl_kind = FnDeclKind::Theorem;
                parse_decl_meta_kwargs(
                    dec,
                    &mut export_name,
                    &mut dec_levels,
                    &mut custom_red,
                    &mut implements_ast,
                )?;
            }
            "prop" => {
                decl_kind = FnDeclKind::Prop;
                parse_decl_meta_kwargs(
                    dec,
                    &mut export_name,
                    &mut dec_levels,
                    &mut custom_red,
                    &mut implements_ast,
                )?;
            }
            "axiom" => {
                decl_kind = FnDeclKind::Axiom;
                parse_decl_meta_kwargs(
                    dec,
                    &mut export_name,
                    &mut dec_levels,
                    &mut custom_red,
                    &mut implements_ast,
                )?;
            }
            "def_decl" | "def_meta" => {
                decl_kind = FnDeclKind::Def;
                parse_decl_meta_kwargs(
                    dec,
                    &mut export_name,
                    &mut dec_levels,
                    &mut custom_red,
                    &mut implements_ast,
                )?;
            }
            other => {
                return Err(CompileError::new(
                    Some(fdef.span),
                    format!("unsupported decorator `@{other}`"),
                ));
            }
        }
    }

    let decl_name_id = if let Some(ref raw) = export_name {
        env.names.parse_dotted(raw)
    } else if let Ok(decoded) = decode_name(&mut env.names, &fdef.name) {
        decoded
    } else {
        env.names.parse_dotted(&fdef.name)
    };
    let export_str = env.names.display(decl_name_id);
    if env.contains(decl_name_id) {
        return Err(CompileError::new(
            Some(fdef.span),
            format!("duplicate declaration name `{export_str}`"),
        ));
    }

    let mut lparams = Vec::new();
    for lp in fdef.level_params.iter().chain(dec_levels.iter()) {
        if !lparams.iter().any(|(s, _)| s == lp) {
            let nid = env.names.parse_dotted(lp);
            lparams.push((lp.clone(), nid));
        }
    }
    let lparam_ids: Vec<NameId> = lparams.iter().map(|&(_, id)| id).collect();

    let mut ctx = LowerCtx {
        env,
        const_masks,
        axiom_names,
        mstate,
        mode,
        level_params: lparams,
        locals: Vec::new(),
        binder_frames: Vec::new(),
        using_dicts: Vec::new(),
        self_ind_type: None,
        depth: 0,
    };

    let implements_closed = if let Some(ref imp_e) = implements_ast {
        Some(ctx.lower_expr_expected(imp_e, None)?)
    } else {
        None
    };

    // 1. Lower formal parameters (`x: lk.Impl[T]`, `inst: lk.Inst[T]`, or `x: T`).
    for p in &fdef.params {
        let (bi, inner_ty_ast) = unwrap_param_binder(&p.ty);
        let dom = ctx.lower_expr_expected(inner_ty_ast, None)?;
        let pname_id = ctx.env.names.mk_str(0, &p.name);
        ctx.push_binder(p.name.clone(), pname_id, bi, dom);
    }

    // Evaluate formal return type annotation (if present) at formal-param depth so solver tactics
    // inside `return lk.ring()` / `return lk.linarith()` know their expected goal type.
    let formal_param_count = ctx.depth;
    let formal_ret_ty = if let Some(ref rt) = fdef.ret_ty
        && !matches!(rt, Expr::NoneLit(_))
        && !is_any_annotation(rt)
    {
        Some(ctx.lower_expr_expected(rt, None)?)
    } else {
        None
    };

    let mut acc = BodyAcc::default();
    ctx.lower_stmts(
        &fdef.body,
        decl_kind,
        implements_closed,
        (formal_ret_ty, formal_param_count),
        &mut acc,
    )?;

    let num_lets = acc.let_wrappers.len();
    let outer_count = ctx.binder_frames.len().saturating_sub(num_lets);
    let outer_sig: Vec<ParamMeta> = ctx.binder_frames[..outer_count]
        .iter()
        .map(|f| ParamMeta {
            name: f.name_id,
            bi: f.bi,
        })
        .collect();

    if decl_kind == FnDeclKind::Axiom {
        if acc.final_val.is_some() {
            return Err(CompileError::new(
                Some(fdef.span),
                "`@lk.axiom` must have `...` or `pass` body, not a `return` value",
            ));
        }
        let mut ax_ty = if let Some(g) = acc.in_body_goal_ty {
            g
        } else if let Some(imp) = implements_closed
            && outer_count == 0
        {
            imp
        } else if let Some(rt) = formal_ret_ty {
            let extra = ctx.depth - formal_param_count;
            if extra > 0 {
                ctx.env.exprs.lift_loose_bvars(rt, 0, extra)
            } else {
                rt
            }
        } else {
            return Err(CompileError::new(
                Some(fdef.span),
                format!("`@lk.axiom {export_str}` requires a return type annotation"),
            ));
        };
        for frame in ctx.binder_frames[..outer_count].iter().rev() {
            ax_ty = ctx
                .env
                .exprs
                .mk_pi(frame.name_id, frame.bi, frame.ty, ax_ty);
        }
        ctx.env
            .check_expr_wf(ax_ty, &lparam_ids, Safety::Safe)
            .map_err(|e| CompileError::new(Some(fdef.span), format!("axiom WF error: {e}")))?;
        ctx.env
            .with_tc(|tc| tc.ensure_type_sort(ax_ty))
            .map_err(|e| CompileError::new(Some(fdef.span), format!("axiom sort error: {e}")))?;
        let ax_bit = if ctx.axiom_names.len() < 28 {
            let b = 1u32 << ctx.axiom_names.len();
            ctx.axiom_names.push(export_str.clone());
            b
        } else {
            1u32 << 28
        };
        let mask = ax_bit | expr_axiom_mask(ctx.env, ax_ty, ctx.const_masks);
        ctx.env
            .insert(ConstantInfo {
                name: decl_name_id,
                level_params: lparam_ids.clone(),
                ty: ax_ty,
                safety: Safety::Safe,
                order_id: 0,
                kind: DeclKind::Axiom,
            })
            .map_err(|e| CompileError::new(Some(fdef.span), e.to_string()))?;
        ctx.env.set_sig_meta(
            decl_name_id,
            DeclSigMeta {
                params: outer_sig,
                val_binders: Vec::new(),
            },
        );
        ctx.const_masks.insert(decl_name_id, mask);
        return Ok(CompiledDecl {
            export_name: export_str,
            name: decl_name_id,
            level_params: lparam_ids,
            ty: ax_ty,
            value: ax_ty,
            is_theorem: false,
        });
    }

    let mut body_val = acc.final_val.ok_or_else(|| {
        CompileError::new(
            Some(fdef.span),
            format!(
                "`{}` lacks a concluding `return`, `match`, or `assert`",
                fdef.name
            ),
        )
    })?;

    let (body_ty, sig_meta, is_theorem) = match decl_kind {
        FnDeclKind::Prop => {
            for (lid, lty, lval) in acc.let_wrappers.into_iter().rev() {
                body_val = ctx.env.exprs.mk_let(lid, lty, lval, body_val);
            }
            for frame in ctx.binder_frames[..outer_count].iter().rev() {
                body_val = ctx
                    .env
                    .exprs
                    .mk_pi(frame.name_id, frame.bi, frame.ty, body_val);
            }
            let prop_sort = ctx.env.exprs.mk_sort(&ctx.env.levels, LevelArena::ZERO);
            let meta = DeclSigMeta {
                params: Vec::new(),
                val_binders: outer_sig,
            };
            (prop_sort, meta, false)
        }
        FnDeclKind::Theorem | FnDeclKind::Def => {
            let is_thm = decl_kind == FnDeclKind::Theorem;
            if let Some(imp_ty) = implements_closed {
                for (lid, lty, lval) in acc.let_wrappers.into_iter().rev() {
                    body_val = ctx.env.exprs.mk_let(lid, lty, lval, body_val);
                }
                for frame in ctx.binder_frames[..outer_count].iter().rev() {
                    body_val = ctx
                        .env
                        .exprs
                        .mk_lam(frame.name_id, frame.bi, frame.ty, body_val);
                }
                let meta = DeclSigMeta {
                    params: Vec::new(),
                    val_binders: outer_sig,
                };
                (imp_ty, meta, is_thm)
            } else {
                let mut bty = if let Some(g) = acc.in_body_goal_ty {
                    g
                } else if let Some(at) = acc.final_assert_ty {
                    at
                } else if let Some(rt) = formal_ret_ty {
                    let extra = ctx.depth - formal_param_count;
                    if extra > 0 {
                        ctx.env.exprs.lift_loose_bvars(rt, 0, extra)
                    } else {
                        rt
                    }
                } else if !is_thm {
                    ctx.infer_type_bvar(body_val, fdef.span)?
                } else {
                    return Err(CompileError::new(
                        Some(fdef.span),
                        format!(
                            "theorem `{}` requires `implements=...`, a return type annotation, or `assert`",
                            fdef.name
                        ),
                    ));
                };
                for (lid, lty, lval) in acc.let_wrappers.into_iter().rev() {
                    body_val = ctx.env.exprs.mk_let(lid, lty, lval, body_val);
                    bty = ctx.env.exprs.mk_let(lid, lty, lval, bty);
                }
                for frame in ctx.binder_frames[..outer_count].iter().rev() {
                    body_val = ctx
                        .env
                        .exprs
                        .mk_lam(frame.name_id, frame.bi, frame.ty, body_val);
                    bty = ctx.env.exprs.mk_pi(frame.name_id, frame.bi, frame.ty, bty);
                }
                let meta = DeclSigMeta {
                    params: outer_sig,
                    val_binders: Vec::new(),
                };
                (bty, meta, is_thm)
            }
        }
        FnDeclKind::Axiom => unreachable!(),
    };

    // Mandatory Layer 0 Kernel TCB Gate (`check_expr_wf` + `TypeChecker::check_decl_body`).
    ctx.env
        .check_expr_wf(body_ty, &lparam_ids, Safety::Safe)
        .map_err(|e| {
            CompileError::new(
                Some(fdef.span),
                format!("type WF error in `{export_str}`: {e}"),
            )
        })?;
    ctx.env
        .check_expr_wf(body_val, &lparam_ids, Safety::Safe)
        .map_err(|e| {
            CompileError::new(
                Some(fdef.span),
                format!("body WF error in `{export_str}`: {e}"),
            )
        })?;
    ctx.env
        .with_tc(|tc| tc.check_decl_body(body_ty, body_val, is_theorem))
        .map_err(|e| {
            CompileError::new(
                Some(fdef.span),
                format!("kernel typecheck failed for `{export_str}`: {e}"),
            )
        })?;

    let mask = expr_axiom_mask(ctx.env, body_ty, ctx.const_masks)
        | expr_axiom_mask(ctx.env, body_val, ctx.const_masks);

    let kind = if is_theorem {
        DeclKind::Theorem
    } else {
        let reducibility = custom_red.unwrap_or_else(|| compute_regular_height(ctx.env, body_val));
        DeclKind::Def {
            value: Some(body_val),
            reducibility,
        }
    };

    ctx.env
        .insert(ConstantInfo {
            name: decl_name_id,
            level_params: lparam_ids.clone(),
            ty: body_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind,
        })
        .map_err(|e| CompileError::new(Some(fdef.span), e.to_string()))?;
    ctx.env.set_sig_meta(decl_name_id, sig_meta);
    ctx.const_masks.insert(decl_name_id, mask);

    Ok(CompiledDecl {
        export_name: export_str,
        name: decl_name_id,
        level_params: lparam_ids,
        ty: body_ty,
        value: body_val,
        is_theorem,
    })
}

fn compute_regular_height(env: &Environment, root: ExprId) -> Reducibility {
    let mut visited = BTreeSet::new();
    let mut stack = vec![root];
    let mut max_h = 0u32;
    while let Some(u) = stack.pop() {
        if !visited.insert(u) {
            continue;
        }
        match env.exprs.kind(u) {
            ExprKind::Const(cname, _) => {
                if let Some(info) = env.get(cname)
                    && let DeclKind::Def {
                        reducibility: Reducibility::Regular(h),
                        ..
                    } = info.kind
                {
                    max_h = max_h.max(h);
                }
            }
            ExprKind::App(f, a) | ExprKind::Lam(_, _, f, a) | ExprKind::Pi(_, _, f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprKind::Let(_, t, v, b) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            ExprKind::Proj(_, _, s) => stack.push(s),
            _ => {}
        }
    }
    Reducibility::Regular(max_h.saturating_add(1))
}

fn parse_decl_meta_kwargs(
    dec: &Decorator,
    export_name: &mut Option<String>,
    levels: &mut Vec<String>,
    red: &mut Option<Reducibility>,
    implements_ast: &mut Option<Expr>,
) -> Result<(), CompileError> {
    for arg in &dec.args {
        if let CallArg::Kw { name, value } = arg {
            match name.as_str() {
                "export_name" => {
                    if let Expr::StrLit(s, _) = value {
                        *export_name = Some(s.clone());
                    }
                }
                "levels" => {
                    if let Expr::List(items, _) = value {
                        for it in items {
                            if let Expr::StrLit(s, _) = it {
                                levels.push(s.clone());
                            }
                        }
                    }
                }
                "reducibility" => match value {
                    Expr::StrLit(s, _) if s == "abbrev" => *red = Some(Reducibility::Abbrev),
                    Expr::StrLit(s, _) if s == "opaque" => *red = Some(Reducibility::Opaque),
                    Expr::IntLit(n, _) => {
                        if let Ok(h) = n.parse::<u32>() {
                            *red = Some(Reducibility::Regular(h));
                        }
                    }
                    _ => {}
                },
                "implements" if !matches!(value, Expr::NoneLit(_)) => {
                    *implements_ast = Some(value.clone());
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn unwrap_param_binder(ty: &Expr) -> (BinderInfo, &Expr) {
    if let Expr::Subscript { base, indices, .. } = ty
        && let [inner] = indices.as_slice()
        && let Some(tag) = lk_attr_name(base)
    {
        match tag {
            "implicit" | "Impl" => return (BinderInfo::Implicit, inner),
            "strict_implicit" | "StrictImpl" => return (BinderInfo::StrictImplicit, inner),
            "inst" | "Inst" => return (BinderInfo::InstImplicit, inner),
            _ => {}
        }
    }
    (BinderInfo::Default, ty)
}

pub(super) fn lk_attr_name(e: &Expr) -> Option<&str> {
    if let Expr::Attr { base, attr, .. } = e {
        if let Expr::Ident(m, _) = base.as_ref()
            && m == "lk"
        {
            return Some(attr.as_str());
        }
        if let Expr::Attr {
            base: inner,
            attr: mid,
            ..
        } = base.as_ref()
            && mid == "_raw"
            && matches!(inner.as_ref(), Expr::Ident(m, _) if m == "lk")
        {
            return Some(attr.as_str());
        }
    }
    None
}

fn is_lk_call(e: &Expr, method: &str) -> bool {
    matches!(e, Expr::Call { func, .. } if lk_attr_name(func) == Some(method))
}

fn is_any_annotation(e: &Expr) -> bool {
    matches!(e, Expr::Ident(nm, _) if nm == "Any")
}

fn parse_param_call_args(args: &[CallArg], sp: Span) -> Result<(&Expr, BinderInfo), CompileError> {
    let mut ty_ast: Option<&Expr> = None;
    let mut bi = BinderInfo::Default;
    for a in args {
        match a {
            CallArg::Pos(e) => {
                if ty_ast.is_some() {
                    return Err(CompileError::new(
                        Some(sp),
                        "`lk.param` takes exactly 1 positional type argument",
                    ));
                }
                ty_ast = Some(e);
            }
            CallArg::Kw { name, value } => match (name.as_str(), value) {
                ("inst", Expr::BoolLit(true, _)) => bi = BinderInfo::InstImplicit,
                ("implicit", Expr::BoolLit(true, _)) => bi = BinderInfo::Implicit,
                ("strict_implicit", Expr::BoolLit(true, _)) => bi = BinderInfo::StrictImplicit,
                ("inst" | "implicit" | "strict_implicit", Expr::BoolLit(false, _)) => {}
                _ => {
                    return Err(CompileError::new(
                        Some(sp),
                        format!("unsupported `lk.param` keyword `{name}`"),
                    ));
                }
            },
        }
    }
    let ty = ty_ast.ok_or_else(|| CompileError::new(Some(sp), "`lk.param` missing type"))?;
    Ok((ty, bi))
}

impl<'a> LowerCtx<'a> {
    pub(super) fn push_binder(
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

    pub(super) fn pop_binder(&mut self, saved_locals_len: usize) {
        self.locals.truncate(saved_locals_len);
        self.binder_frames.pop();
        self.depth -= 1;
    }

    fn expected_goal_bvar(
        &mut self,
        decl_kind: FnDeclKind,
        implements_closed: Option<ExprId>,
        (formal_ret_ty, formal_param_count): (Option<ExprId>, u32),
        in_body_goal_ty: Option<ExprId>,
        sp: Span,
    ) -> Option<ExprId> {
        if decl_kind == FnDeclKind::Prop {
            return Some(self.env.exprs.mk_sort(&self.env.levels, LevelArena::ZERO));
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
                        .map_err(|e| CompileError::new(Some(sp), format!("WHNF error: {e}")))?;
                    let ExprKind::Pi(_, _, _, body) = sess.tc.exprs.kind(cur_open) else {
                        return Err(CompileError::new(
                            Some(sp),
                            "too many telescope binders for `implements=...` target type",
                        ));
                    };
                    let inst = sess.tc.exprs.instantiate1(body, fv_e);
                    cur_open = sess.tc.exprs.materialize_subst(inst);
                }
                Ok(sess.close_to_bvars(cur_open))
            })
    }

    fn lower_stmts(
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
                                    return Err(CompileError::new(
                                        Some(*span),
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
                            return Err(CompileError::new(
                                Some(*span),
                                "only `with lk.using(...):` is supported in `lk`",
                            ));
                        }
                    }
                    self.lower_stmts(body, decl_kind, implements_closed, formal_ret, acc)?;
                    self.using_dicts.truncate(saved_using);
                }
                Stmt::Expr { expr } => {
                    if matches!(expr, Expr::StrLit(_, _) | Expr::Ellipsis(_)) {
                        if matches!(expr, Expr::Ellipsis(_)) {
                            acc.saw_ellipsis = true;
                        }
                        continue;
                    }
                    if is_lk_call(expr, "requires") {
                        if !acc.let_wrappers.is_empty() {
                            return Err(CompileError::new(
                                Some(expr.span()),
                                "`lk.requires(...)` must precede local `let` bindings",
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
                            let prop_sort =
                                self.env.exprs.mk_sort(&self.env.levels, LevelArena::ZERO);
                            let dom = self.lower_expr_expected(hexpr, Some(prop_sort))?;
                            let h_id = self.env.names.mk_str(0, &hname);
                            self.push_binder(hname, h_id, BinderInfo::Default, dom);
                        }
                    } else if is_lk_call(expr, "goal_type") {
                        let Expr::Call { args, span, .. } = expr else {
                            unreachable!()
                        };
                        let [CallArg::Pos(g_ast)] = args.as_slice() else {
                            return Err(CompileError::new(
                                Some(*span),
                                "`lk.goal_type` expects 1 positional type expression",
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
                        let pid = self.env.names.mk_str(0, target);
                        self.push_binder(target.clone(), pid, bi, dom);
                    } else {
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
                    let lid = self.env.names.mk_str(0, target);
                    acc.let_wrappers.push((lid, lty, lval));
                    self.push_binder(target.clone(), lid, BinderInfo::Default, lty);
                    if let Some(last) = self.binder_frames.last_mut() {
                        last.let_val = Some(lval);
                    }
                }
                Stmt::Assert { test, proof, span } => {
                    let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LevelArena::ZERO);
                    let p_ty = self.lower_expr_expected(test, Some(prop_sort))?;
                    let Some(pr_ast) = proof else {
                        return Err(CompileError::new(
                            Some(*span),
                            "`assert` requires an explicit proof expression (`assert Goal, proof`)",
                        ));
                    };
                    let pr_val = self.lower_expr_expected(pr_ast, Some(p_ty))?;
                    if idx + 1 < stmts.len() {
                        let hid = self.env.names.mk_str(0, "_have");
                        acc.let_wrappers.push((hid, p_ty, pr_val));
                        self.push_binder("_have".to_owned(), hid, BinderInfo::Default, p_ty);
                    } else {
                        acc.final_assert_ty = Some(p_ty);
                        acc.final_val = Some(pr_val);
                    }
                }
                Stmt::Return { value, span } => {
                    let Some(v_ast) = value else {
                        return Err(CompileError::new(
                            Some(*span),
                            "empty `return` is not permitted in `lk` declarations",
                        ));
                    };
                    let exp = self.expected_goal_bvar(
                        decl_kind,
                        implements_closed,
                        formal_ret,
                        acc.in_body_goal_ty,
                        *span,
                    );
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

    fn lower_match_stmt(
        &mut self,
        subject: &Expr,
        arms: &[MatchArm],
        expected_goal: Option<ExprId>,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        if arms.is_empty() {
            return Err(CompileError::new(
                Some(sp),
                "`match` must have at least 1 `case` arm",
            ));
        }
        for arm in arms {
            if arm.is_wildcard {
                return Err(CompileError::new(
                    Some(arm.span),
                    "wildcard `case _:` is forbidden; `match` must exhaustively cover every constructor",
                ));
            }
        }
        let subj_e = self.lower_expr_expected(subject, None)?;
        let subj_ty = self.infer_type_bvar(subj_e, sp)?;
        let target_ty = expected_goal.ok_or_else(|| {
            CompileError::new(
                Some(sp),
                "functions using `match` must declare a return type annotation",
            )
        })?;
        let motive_sort = self.infer_sort_bvar(target_ty, sp)?;
        let plan = prepare_rec_match_plan(self.env, subj_ty, motive_sort, sp)?;
        if !plan.index_args.is_empty() {
            return Err(CompileError::new(
                Some(sp),
                "surface `match` supports uniform-parameter inductive types (`num_indices == 0`)",
            ));
        }

        let mut ordered_arms: Vec<Option<&MatchArm>> = vec![None; plan.ctors.len()];
        for arm in arms {
            let cand_id = if arm.ctor_path.len() == 1 {
                let direct = self.env.names.mk_str(plan.ind_name, &arm.ctor_path[0]);
                if self.env.contains(direct) {
                    direct
                } else {
                    self.lookup_const_by_ident(&arm.ctor_path[0]).unwrap_or(0)
                }
            } else {
                let joined = arm.ctor_path.join(".");
                self.lookup_const_by_ident(&joined).unwrap_or(0)
            };
            let Some(cidx) = plan.ctors.iter().position(|&(cid, _)| cid == cand_id) else {
                return Err(CompileError::new(
                    Some(arm.span),
                    format!(
                        "`{}` is not a constructor of `{}`",
                        arm.ctor_path.join("."),
                        self.env.names.display(plan.ind_name)
                    ),
                ));
            };
            if ordered_arms[cidx].is_some() {
                return Err(CompileError::new(
                    Some(arm.span),
                    format!(
                        "duplicate `case` arm for `{}`",
                        self.env.names.display(cand_id)
                    ),
                ));
            }
            let expected_fields = plan.ctors[cidx].1 as usize;
            if arm.binders.len() != expected_fields {
                return Err(CompileError::new(
                    Some(arm.span),
                    format!(
                        "constructor `{}` expects {} field binder(s), got {}",
                        self.env.names.display(cand_id),
                        expected_fields,
                        arm.binders.len()
                    ),
                ));
            }
            ordered_arms[cidx] = Some(arm);
        }

        let mut missing = Vec::new();
        for (cidx, &(cid, _)) in plan.ctors.iter().enumerate() {
            if ordered_arms[cidx].is_none() {
                missing.push(self.env.names.display(cid));
            }
        }
        if !missing.is_empty() {
            return Err(CompileError::new(
                Some(sp),
                format!(
                    "non-exhaustive `match`: missing constructor(s) {}",
                    missing.join(", ")
                ),
            ));
        }

        let lifted_target = self.env.exprs.lift_loose_bvars(target_ty, 0, 1);
        let motive = self
            .env
            .exprs
            .mk_lam(0, BinderInfo::Default, subj_ty, lifted_target);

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
            let mut cur_mty = minor_ty;
            let mut step = 0usize;
            while let Some((dom_bvar, next_body_bvar)) = self.try_peel_pi_bvar(cur_mty) {
                let bname = if step < nf {
                    arm.binders[step].clone()
                } else {
                    format!("_ih_{step}")
                };
                let bid = self.env.names.mk_str(0, &bname);
                self.push_binder(bname, bid, BinderInfo::Default, dom_bvar);
                cur_mty = next_body_bvar;
                step += 1;
            }
            if step < nf {
                while self.binder_frames.len() > base_frames {
                    self.pop_binder(saved_locals);
                }
                return Err(CompileError::new(
                    Some(arm.span),
                    "recursor minor premise has fewer binders than constructor fields",
                ));
            }

            let arm_target = self.env.exprs.lift_loose_bvars(target_ty, 0, step as u32);
            let mut arm_acc = BodyAcc::default();
            self.lower_stmts(
                &arm.body,
                FnDeclKind::Def,
                None,
                (Some(arm_target), self.depth),
                &mut arm_acc,
            )?;
            let mut arm_val = if let Some(v) = arm_acc.final_val {
                v
            } else if let [Stmt::Expr { expr }] = arm.body.as_slice() {
                self.lower_expr_expected(expr, Some(arm_target))?
            } else {
                while self.binder_frames.len() > base_frames {
                    self.pop_binder(saved_locals);
                }
                return Err(CompileError::new(
                    Some(arm.span),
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
            rec_app = self.env.exprs.mk_app(rec_app, arm_val);
        }

        rec_app = self.env.exprs.mk_app(rec_app, subj_e);
        Ok(rec_app)
    }

    pub(super) fn run_in_open_tc<R>(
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

    pub(super) fn infer_type_bvar(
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
            let ty_open = sess.infer_open(e_open).map_err(|ke| {
                CompileError::new(Some(sp), format!("cannot infer expression type: {ke}"))
            })?;
            Ok(sess.close_to_bvars(ty_open))
        })
    }

    pub(super) fn infer_sort_bvar(
        &mut self,
        ty_bvar: ExprId,
        sp: Span,
    ) -> Result<LevelId, CompileError> {
        self.run_in_open_tc(|sess, _, _| {
            let ty_open = sess.open_bvars(ty_bvar);
            sess.ensure_sort_open(ty_open)
                .map_err(|ke| CompileError::new(Some(sp), format!("expected Sort/Type: {ke}")))
        })
    }

    pub(super) fn extract_pi_domain_bvar(
        &mut self,
        ty_bvar: ExprId,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        self.run_in_open_tc(|sess, _, _| {
            let open = sess.open_bvars(ty_bvar);
            let w = sess
                .whnf_open(open)
                .map_err(|ke| CompileError::new(Some(sp), format!("WHNF failed: {ke}")))?;
            let ExprKind::Pi(_, _, dom, _) = sess.tc.exprs.kind(w) else {
                return Err(CompileError::new(Some(sp), "expected function Pi type"));
            };
            Ok(sess.close_to_bvars(dom))
        })
    }

    pub(super) fn try_peel_pi_bvar(&mut self, ty_bvar: ExprId) -> Option<(ExprId, ExprId)> {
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
            let inst = sess.tc.exprs.instantiate1(body_bvar1, fv_e);
            let body_open = sess.tc.exprs.materialize_subst(inst);
            let body_closed = sess.close_to_bvars(body_open);
            sess.pop_binder();
            Some((dom_closed, body_closed))
        })
    }

    pub(super) fn mk_const_dotted(
        &mut self,
        dotted: &str,
        us: &[LevelId],
    ) -> Result<ExprId, CompileError> {
        let Some(nid) = self.env.names.lookup_dotted(dotted) else {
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

    pub(super) fn is_local_name(&self, ident: &str) -> bool {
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

    pub(super) fn try_static_const_id(&mut self, ast: &Expr) -> Option<NameId> {
        if let Expr::Ident(s, _) = ast
            && !self.is_local_name(s)
        {
            if let Some((self_id, _)) = self.self_ind_type
                && self.env.names.display(self_id) == *s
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

    pub(super) fn lookup_const_by_ident(&mut self, ident: &str) -> Option<NameId> {
        if let Some(mapped) = self.mstate.imports.get(ident).cloned()
            && let Some(nid) = self.env.names.lookup_dotted(&mapped)
            && self.env.contains(nid)
        {
            return Some(nid);
        }
        if let Some(nid) = self.env.names.lookup_dotted(ident)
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
