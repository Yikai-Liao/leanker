// SPDX-License-Identifier: BSD-2-Clause

use std::collections::HashMap;

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::io::lift::expr_axiom_mask;
use crate::io::mangle::decode_name;
use crate::lang::decl_meta::{parse_decl_meta_kwargs, reject_reserved_kernel_primitive};
use crate::lang::have_usage::expr_uses_bvar;
use crate::lang::inductive::{InductiveRegistry, lower_struct_def, lower_type_union_def};
use crate::lang::parser::{Expr, FnDef, Item, Module};
use crate::lang::{CompileError, CompileMode, CompileReport, CompiledDecl, Span};
use crate::syntax::theory::{
    ConstantInfo, DeclKind, DeclSigMeta, Environment, ParamMeta, Reducibility, Safety,
};
use crate::syntax::{
    LEVEL_ONE, LEVEL_ZERO, NameId, format_name, intern_dotted_name, intern_name_str,
};

use super::ctx::*;
use super::{compute_regular_height, is_any_annotation, unwrap_param_binder};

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
    let type0 = env.exprs.mk_sort(&env.levels, LEVEL_ONE);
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
        cur_fn_sig: None,
        rec_ih_bindings: Vec::new(),
        depth: 0,
    };
    for tp in tparams {
        let pid = intern_name_str(&mut ctx.env.names, 0, tp);
        ctx.push_binder(tp.clone(), pid, BinderInfo::Default, type0);
    }
    for (fnm, fty) in prev_fields {
        let fid = intern_name_str(&mut ctx.env.names, 0, fnm);
        ctx.push_binder(fnm.clone(), fid, BinderInfo::Default, *fty);
    }
    ctx.lower_expr_expected(ty_ast, None)
}

#[derive(Default)]
pub(crate) struct BodyAcc {
    pub(crate) let_wrappers: Vec<(NameId, ExprId, ExprId)>,
    pub(crate) checked_have_indices: Vec<(usize, String, Span)>,
    pub(crate) saw_let_binding: bool,
    pub(crate) in_body_goal_ty: Option<ExprId>,
    pub(crate) final_val: Option<ExprId>,
    pub(crate) final_assert_ty: Option<ExprId>,
    pub(crate) saw_ellipsis: bool,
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
                return Err(span_err(
                    fdef.span,
                    format!("unsupported decorator `@{other}`"),
                ));
            }
        }
    }

    let decl_name_id = if let Some(ref raw) = export_name {
        intern_dotted_name(&mut env.names, raw)
    } else if let Ok(decoded) = decode_name(&mut env.names, &fdef.name) {
        decoded
    } else {
        intern_dotted_name(&mut env.names, &fdef.name)
    };
    let export_str = format_name(&env.names, decl_name_id);
    reject_reserved_kernel_primitive(env, decl_name_id, &export_str, fdef.span)?;
    if env.contains(decl_name_id) {
        return Err(span_err(
            fdef.span,
            format!("duplicate declaration name `{export_str}`"),
        ));
    }

    let mut lparams = Vec::new();
    for lp in fdef.level_params.iter().chain(dec_levels.iter()) {
        if !lparams.iter().any(|(s, _)| s == lp) {
            let nid = intern_dotted_name(&mut env.names, lp);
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
        cur_fn_sig: None,
        rec_ih_bindings: Vec::new(),
        depth: 0,
    };

    let implements_closed = if let Some(ref imp_e) = implements_ast {
        Some(ctx.lower_expr_expected(imp_e, None)?)
    } else {
        None
    };

    // 1. Lower formal parameters (`x: lk.Impl[T]`, `inst: lk.Inst[T]`, or `x: T`).
    let mut explicit_param_depths = Vec::new();
    for p in &fdef.params {
        let (bi, inner_ty_ast) = unwrap_param_binder(&p.ty);
        let dom = ctx.lower_expr_expected(inner_ty_ast, None)?;
        let pname_id = intern_name_str(&mut ctx.env.names, 0, &p.name);
        explicit_param_depths.push(ctx.depth);
        ctx.push_binder(p.name.clone(), pname_id, bi, dom);
    }
    ctx.cur_fn_sig = Some((fdef.name.clone(), explicit_param_depths));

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
            return Err(span_err(
                fdef.span,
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
            return Err(span_err(
                fdef.span,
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
            .map_err(|e| span_err(fdef.span, format!("axiom WF error: {e}")))?;
        ctx.env
            .with_tc(|tc| tc.ensure_type_sort(ax_ty))
            .map_err(|e| span_err(fdef.span, format!("axiom sort error: {e}")))?;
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
            .map_err(|e| span_err(fdef.span, e.to_string()))?;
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
        span_err(
            fdef.span,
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
            let prop_sort = ctx.env.exprs.mk_sort(&ctx.env.levels, LEVEL_ZERO);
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
                let concrete_return = formal_ret_ty
                    .filter(|rt| !matches!(ctx.env.exprs.kind(*rt), ExprKind::Sort(_)));
                let mut bty = if let Some(rt) = concrete_return {
                    let extra = ctx.depth - formal_param_count;
                    if extra > 0 {
                        ctx.env.exprs.lift_loose_bvars(rt, 0, extra)
                    } else {
                        rt
                    }
                } else if let Some(g) = acc.in_body_goal_ty {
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
                    return Err(span_err(
                        fdef.span,
                        format!(
                            "theorem `{}` requires `implements=...`, a return type annotation, or `assert`",
                            fdef.name
                        ),
                    ));
                };
                for (idx, (lid, lty, lval)) in acc.let_wrappers.into_iter().enumerate().rev() {
                    if mode == CompileMode::Verify
                        && !ctx.mstate.has_todo_holes
                        && let Some((_, h_name, h_sp)) =
                            acc.checked_have_indices.iter().find(|(i, _, _)| *i == idx)
                        && !expr_uses_bvar(&ctx.env.exprs, body_val, 0)
                    {
                        return Err(span_err(
                            *h_sp,
                            format!(
                                "unused proof cut `{h_name}`: remove dead `lk.have` or prefix with `_`"
                            ),
                        ));
                    }
                    body_val = ctx.env.exprs.mk_let(lid, lty, lval, body_val);
                    bty = ctx.env.exprs.instantiate1(bty, lval);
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
        .map_err(|e| span_err(fdef.span, format!("type WF error in `{export_str}`: {e}")))?;
    ctx.env
        .check_expr_wf(body_val, &lparam_ids, Safety::Safe)
        .map_err(|e| span_err(fdef.span, format!("body WF error in `{export_str}`: {e}")))?;
    ctx.env
        .with_tc(|tc| tc.check_decl_body(body_ty, body_val, is_theorem))
        .map_err(|e| {
            span_err(
                fdef.span,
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
        .map_err(|e| span_err(fdef.span, e.to_string()))?;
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
