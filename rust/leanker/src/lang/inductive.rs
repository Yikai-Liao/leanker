// SPDX-License-Identifier: BSD-2-Clause

//! Restricted `class S[T](lk.Struct):`, closed algebraic `type U[T] = A | B`,
//! and exhaustive `match/case -> @Ind.rec` lowering into Layer 0 [`declare_inductive`].

use std::collections::{HashMap, HashSet};

use crate::env::{DeclKind, DeclSigMeta, Environment, ParamMeta};
use crate::induct::{RawCtor, RawIndType, declare_inductive};
use crate::lang::parser::{Expr, StructDef, TypeUnionDef};
use crate::lang::{CompileError, CompiledDecl, Span};
use crate::syntax::{
    BinderInfo, ExprId, ExprView, expr_level_slice, expr_view, lift_loose_bvars, mk_app, mk_bvar,
    mk_const, mk_pi, mk_sort, unfold_apps,
};
use crate::syntax::{
    LEVEL_ONE, LEVEL_ZERO, LevelId, NameId, format_name, intern_dotted_name, intern_name_str,
};

/// Per-module metadata for lowered `lk.Struct` records and closed inductive unions.
#[derive(Clone, Debug, Default)]
pub(crate) struct InductiveRegistry {
    /// `struct_type_id -> (ctor_id, num_params, ordered_field_names)`
    pub(crate) structs: HashMap<NameId, (NameId, usize, Vec<String>)>,
    /// Unqualified constructor name -> full `Ind.Ctor` `NameId` (`None` if ambiguous).
    pub(crate) ctor_aliases: HashMap<String, Option<NameId>>,
}

impl InductiveRegistry {
    pub(crate) fn register_ctor_alias(&mut self, short: String, full: NameId) {
        match self.ctor_aliases.get(&short) {
            None => {
                self.ctor_aliases.insert(short, Some(full));
            }
            Some(_) => {
                self.ctor_aliases.insert(short, None);
            }
        }
    }

    pub(crate) fn lookup_ctor_alias(&self, short: &str) -> Option<NameId> {
        self.ctor_aliases.get(short).and_then(|x| *x)
    }
}

fn is_lk_struct_base(e: &Expr) -> bool {
    match e {
        Expr::Attr { base, attr, .. } => {
            matches!(base.as_ref(), Expr::Ident(m, _) if m == "lk")
                && matches!(attr.as_str(), "Struct" | "Structure")
        }
        Expr::Ident(nm, _) => matches!(nm.as_str(), "Struct" | "Structure"),
        _ => false,
    }
}

/// Validates and lowers `class S[T...](lk.Struct):` via Layer 0 `declare_inductive`.
pub(crate) fn lower_struct_def<F>(
    env: &mut Environment,
    reg: &mut InductiveRegistry,
    const_masks: &mut HashMap<NameId, u32>,
    sdef: &StructDef,
    mut lower_field_ty: F,
) -> Result<Vec<CompiledDecl>, CompileError>
where
    F: FnMut(
        &mut Environment,
        &mut HashMap<NameId, u32>,
        NameId,
        &[String],
        &[(String, ExprId)],
        &Expr,
    ) -> Result<ExprId, CompileError>,
{
    if !sdef.decorators.is_empty() {
        return Err(CompileError::new(
            Some(sdef.span),
            "decorators are not supported on `lk.Struct` classes",
        ));
    }
    if sdef.bases.len() != 1 || !is_lk_struct_base(&sdef.bases[0]) {
        return Err(CompileError::new(
            Some(sdef.span),
            format!(
                "class `{}` must inherit exclusively from `lk.Struct` (general OOP inheritance is forbidden)",
                sdef.name
            ),
        ));
    }
    if let Some((msp, ref reason)) = sdef.invalid_member {
        return Err(CompileError::new(Some(msp), reason.clone()));
    }
    let mut seen_fields = HashSet::new();
    for (fname, _) in &sdef.fields {
        if !seen_fields.insert(fname.as_str()) {
            return Err(CompileError::new(
                Some(sdef.span),
                format!("duplicate field `{fname}` in struct `{}`", sdef.name),
            ));
        }
    }

    let s_id = intern_dotted_name(&mut env.names, &sdef.name);
    if env.contains(s_id) {
        return Err(CompileError::new(
            Some(sdef.span),
            format!("duplicate declaration `{}`", sdef.name),
        ));
    }
    let mk_id = intern_name_str(&mut env.names, s_id, "mk");
    let type0 = mk_sort(&mut env.exprs, &env.levels, LEVEL_ONE);
    let num_params = sdef.type_params.len();

    // Build `S : (T_0 : Type 0) -> ... -> Type 0`.
    let mut s_ty = type0;
    let mut s_sig_params = Vec::with_capacity(num_params);
    for tp in &sdef.type_params {
        let pid = intern_name_str(&mut env.names, 0, tp);
        s_sig_params.push(ParamMeta {
            name: pid,
            bi: BinderInfo::Default,
        });
    }
    for pm in s_sig_params.iter().rev() {
        s_ty = mk_pi(&mut env.exprs, pm.name, BinderInfo::Default, type0, s_ty);
    }

    // Build constructor `S.mk : {T_0 : Type 0} -> ... -> (f_0 : FTy_0) -> ... -> S T_0 ...`.
    let mut field_tys_bvar = Vec::with_capacity(sdef.fields.len());
    let mut prev_fields: Vec<(String, ExprId)> = Vec::new();
    for (idx, (fname, f_ast)) in sdef.fields.iter().enumerate() {
        // At field `idx`, total outer binders = `num_params + idx`.
        let fty = lower_field_ty(
            env,
            const_masks,
            s_id,
            &sdef.type_params,
            &prev_fields,
            f_ast,
        )?;
        field_tys_bvar.push((fname.clone(), fty));
        let bvar_ref = mk_bvar(&mut env.exprs, 0);
        // Lift existing `prev_fields` refs by 1 and push current field at depth 0.
        for (_, pe) in &mut prev_fields {
            *pe = lift_loose_bvars(&mut env.exprs, *pe, 0, 1);
        }
        prev_fields.push((fname.clone(), bvar_ref));
        let _ = idx;
    }
    let num_fields = field_tys_bvar.len();
    let mut ret_app = mk_const(&mut env.exprs, &env.levels, s_id, &[]);
    for i in 0..num_params {
        let bidx = (num_params + num_fields - 1 - i) as u32;
        let b = mk_bvar(&mut env.exprs, bidx);
        ret_app = mk_app(&mut env.exprs, ret_app, b);
    }

    let mut mk_ty = ret_app;
    let mut mk_sig_params = Vec::with_capacity(num_params + num_fields);
    for tp in &sdef.type_params {
        mk_sig_params.push(ParamMeta {
            name: intern_name_str(&mut env.names, 0, tp),
            bi: BinderInfo::Implicit,
        });
    }
    for (fname, fty) in field_tys_bvar.iter().rev() {
        let fid = intern_name_str(&mut env.names, 0, fname);
        mk_ty = mk_pi(&mut env.exprs, fid, BinderInfo::Default, *fty, mk_ty);
    }
    for (fname, _) in &field_tys_bvar {
        mk_sig_params.push(ParamMeta {
            name: intern_name_str(&mut env.names, 0, fname),
            bi: BinderInfo::Default,
        });
    }
    for pm in mk_sig_params[..num_params].iter().rev() {
        mk_ty = mk_pi(&mut env.exprs, pm.name, BinderInfo::Implicit, type0, mk_ty);
    }

    let raw_ind = RawIndType {
        name: s_id,
        level_params: Vec::new(),
        ty: s_ty,
        num_params: num_params as u32,
        num_indices: 0,
        all: vec![s_id],
        ctors: vec![mk_id],
        num_nested: 0,
        is_rec: false,
        is_reflexive: false,
        unsafe_decl: false,
    };
    let raw_ctor = RawCtor {
        name: mk_id,
        level_params: Vec::new(),
        ty: mk_ty,
        induct: s_id,
        cidx: 0,
        num_params: num_params as u32,
        num_fields: num_fields as u32,
        unsafe_decl: false,
    };
    declare_inductive(env, vec![raw_ind], vec![raw_ctor])
        .map_err(|e| CompileError::new(Some(sdef.span), format!("struct `{}`: {e}", sdef.name)))?;

    env.set_sig_meta(
        s_id,
        DeclSigMeta {
            params: s_sig_params,
            val_binders: Vec::new(),
        },
    );
    env.set_sig_meta(
        mk_id,
        DeclSigMeta {
            params: mk_sig_params,
            val_binders: Vec::new(),
        },
    );
    const_masks.insert(s_id, 0);
    const_masks.insert(mk_id, 0);
    let rec_id = intern_name_str(&mut env.names, s_id, "rec");
    const_masks.insert(rec_id, 0);

    let fnames: Vec<String> = sdef.fields.iter().map(|(n, _)| n.clone()).collect();
    reg.structs.insert(s_id, (mk_id, num_params, fnames));

    Ok(vec![CompiledDecl {
        export_name: format_name(&env.names, s_id),
        name: s_id,
        level_params: Vec::new(),
        ty: s_ty,
        value: s_ty,
        is_theorem: false,
    }])
}

/// Validates and lowers `type U[T...] = C1(...) | C2(...)` via Layer 0 `declare_inductive`.
pub(crate) fn lower_type_union_def<F>(
    env: &mut Environment,
    reg: &mut InductiveRegistry,
    const_masks: &mut HashMap<NameId, u32>,
    udef: &TypeUnionDef,
    mut lower_field_ty: F,
) -> Result<Vec<CompiledDecl>, CompileError>
where
    F: FnMut(
        &mut Environment,
        &mut HashMap<NameId, u32>,
        NameId,
        &[String],
        &[(String, ExprId)],
        &Expr,
    ) -> Result<ExprId, CompileError>,
{
    if udef.variants.is_empty() {
        return Err(CompileError::new(
            Some(udef.span),
            format!(
                "inductive union `{}` must declare at least 1 constructor",
                udef.name
            ),
        ));
    }
    let u_id = intern_dotted_name(&mut env.names, &udef.name);
    if env.contains(u_id) {
        return Err(CompileError::new(
            Some(udef.span),
            format!("duplicate declaration `{}`", udef.name),
        ));
    }

    let type0 = mk_sort(&mut env.exprs, &env.levels, LEVEL_ONE);
    let num_params = udef.type_params.len();
    let mut u_ty = type0;
    let mut u_sig_params = Vec::with_capacity(num_params);
    for tp in &udef.type_params {
        u_sig_params.push(ParamMeta {
            name: intern_name_str(&mut env.names, 0, tp),
            bi: BinderInfo::Default,
        });
    }
    for pm in u_sig_params.iter().rev() {
        u_ty = mk_pi(&mut env.exprs, pm.name, BinderInfo::Default, type0, u_ty);
    }

    let mut seen_variants = HashSet::new();
    let mut ctor_ids = Vec::with_capacity(udef.variants.len());
    let mut raw_ctors = Vec::with_capacity(udef.variants.len());
    let mut ctor_sigs = Vec::with_capacity(udef.variants.len());

    for (cidx, var) in udef.variants.iter().enumerate() {
        if !seen_variants.insert(var.name.as_str()) {
            return Err(CompileError::new(
                Some(var.span),
                format!("duplicate constructor `{}` in `{}`", var.name, udef.name),
            ));
        }
        let cid = intern_name_str(&mut env.names, u_id, &var.name);
        ctor_ids.push(cid);

        let mut f_tys = Vec::with_capacity(var.fields.len());
        let mut prev_fields: Vec<(String, ExprId)> = Vec::new();
        for (fidx, (opt_nm, f_ast)) in var.fields.iter().enumerate() {
            let fty = lower_field_ty(
                env,
                const_masks,
                u_id,
                &udef.type_params,
                &prev_fields,
                f_ast,
            )?;
            let fnm = opt_nm.clone().unwrap_or_else(|| format!("f_{fidx}"));
            f_tys.push((fnm.clone(), fty));
            for (_, pe) in &mut prev_fields {
                *pe = lift_loose_bvars(&mut env.exprs, *pe, 0, 1);
            }
            if opt_nm.is_some() {
                prev_fields.push((fnm, mk_bvar(&mut env.exprs, 0)));
            }
        }

        let nf = f_tys.len();
        let mut ret_app = mk_const(&mut env.exprs, &env.levels, u_id, &[]);
        for i in 0..num_params {
            let bidx = (num_params + nf - 1 - i) as u32;
            let b = mk_bvar(&mut env.exprs, bidx);
            ret_app = mk_app(&mut env.exprs, ret_app, b);
        }
        let mut c_ty = ret_app;
        for (fnm, fty) in f_tys.iter().rev() {
            let fid = intern_name_str(&mut env.names, 0, fnm);
            c_ty = mk_pi(&mut env.exprs, fid, BinderInfo::Default, *fty, c_ty);
        }
        let mut c_sig = Vec::with_capacity(num_params + nf);
        for tp in &udef.type_params {
            c_sig.push(ParamMeta {
                name: intern_name_str(&mut env.names, 0, tp),
                bi: BinderInfo::Implicit,
            });
        }
        for pm in c_sig[..num_params].iter().rev() {
            c_ty = mk_pi(&mut env.exprs, pm.name, BinderInfo::Implicit, type0, c_ty);
        }
        for (fnm, _) in &f_tys {
            c_sig.push(ParamMeta {
                name: intern_name_str(&mut env.names, 0, fnm),
                bi: BinderInfo::Default,
            });
        }

        raw_ctors.push(RawCtor {
            name: cid,
            level_params: Vec::new(),
            ty: c_ty,
            induct: u_id,
            cidx: cidx as u32,
            num_params: num_params as u32,
            num_fields: nf as u32,
            unsafe_decl: false,
        });
        ctor_sigs.push((cid, var.name.clone(), c_sig));
    }

    let raw_ind = RawIndType {
        name: u_id,
        level_params: Vec::new(),
        ty: u_ty,
        num_params: num_params as u32,
        num_indices: 0,
        all: vec![u_id],
        ctors: ctor_ids,
        num_nested: 0,
        is_rec: false,
        is_reflexive: false,
        unsafe_decl: false,
    };
    declare_inductive(env, vec![raw_ind], raw_ctors).map_err(|e| {
        CompileError::new(Some(udef.span), format!("inductive `{}`: {e}", udef.name))
    })?;

    env.set_sig_meta(
        u_id,
        DeclSigMeta {
            params: u_sig_params,
            val_binders: Vec::new(),
        },
    );
    const_masks.insert(u_id, 0);
    let rec_id = intern_name_str(&mut env.names, u_id, "rec");
    const_masks.insert(rec_id, 0);
    for (cid, short, csig) in ctor_sigs {
        env.set_sig_meta(
            cid,
            DeclSigMeta {
                params: csig,
                val_binders: Vec::new(),
            },
        );
        const_masks.insert(cid, 0);
        reg.register_ctor_alias(short, cid);
    }

    Ok(vec![CompiledDecl {
        export_name: format_name(&env.names, u_id),
        name: u_id,
        level_params: Vec::new(),
        ty: u_ty,
        value: u_ty,
        is_theorem: false,
    }])
}

/// Extracted recursor plan for lowering `match subj: case ...:` to `@Ind.rec`.
pub(crate) struct RecMatchPlan {
    pub(crate) ind_name: NameId,
    pub(crate) rec_const: ExprId,
    pub(crate) param_args: Vec<ExprId>,
    pub(crate) index_args: Vec<ExprId>,
    pub(crate) ctors: Vec<(NameId, u32)>, // (ctor_id, num_fields)
}

/// Inspects `subj_ty = Ind(params..., indices...)` and prepares `@Ind.rec.{u_motive?, u_ind...}`.
pub(crate) fn prepare_rec_match_plan(
    env: &mut Environment,
    subj_ty: ExprId,
    motive_sort: LevelId,
    sp: Span,
) -> Result<RecMatchPlan, CompileError> {
    let mut args = Vec::new();
    let head = unfold_apps(&env.exprs, subj_ty, &mut args);
    let ExprView::Const(ind_id, sl) = expr_view(&env.exprs, head) else {
        return Err(CompileError::new(
            Some(sp),
            "match subject type is not an inductive type",
        ));
    };
    let ind_lvls: Vec<LevelId> = expr_level_slice(&env.exprs, sl).to_vec();
    let Some(ind_info) = env.get(ind_id).cloned() else {
        return Err(CompileError::new(Some(sp), "unknown inductive type"));
    };
    let DeclKind::Inductive {
        num_params,
        num_indices,
        ctors,
        ..
    } = ind_info.kind
    else {
        return Err(CompileError::new(
            Some(sp),
            format!(
                "`{}` is not an inductive type",
                format_name(&env.names, ind_id)
            ),
        ));
    };
    if args.len() != (num_params + num_indices) as usize {
        return Err(CompileError::new(
            Some(sp),
            "partially applied inductive type cannot be pattern-matched",
        ));
    }
    let rec_id = intern_name_str(&mut env.names, ind_id, "rec");
    let Some(rec_info) = env.get(rec_id).cloned() else {
        return Err(CompileError::new(
            Some(sp),
            format!("missing recursor `{}.rec`", format_name(&env.names, ind_id)),
        ));
    };
    let mut rec_lvls = Vec::with_capacity(rec_info.level_params.len());
    if rec_info.level_params.len() == ind_lvls.len() + 1 {
        rec_lvls.push(motive_sort);
        rec_lvls.extend_from_slice(&ind_lvls);
    } else if rec_info.level_params.len() == ind_lvls.len() {
        if motive_sort != LEVEL_ZERO {
            return Err(CompileError::new(
                Some(sp),
                format!(
                    "`{}` only supports Prop-elimination (`Sort 0`), cannot eliminate into Type",
                    format_name(&env.names, ind_id)
                ),
            ));
        }
        rec_lvls.extend_from_slice(&ind_lvls);
    } else {
        return Err(CompileError::new(
            Some(sp),
            "unexpected recursor universe parameter arity",
        ));
    }
    let rec_const = mk_const(&mut env.exprs, &env.levels, rec_id, &rec_lvls);
    let mut ctor_specs = Vec::with_capacity(ctors.len());
    for cid in ctors {
        let Some(cinfo) = env.get(cid) else {
            return Err(CompileError::new(Some(sp), "missing constructor info"));
        };
        let DeclKind::Constructor { num_fields, .. } = cinfo.kind else {
            return Err(CompileError::new(Some(sp), "invalid constructor metadata"));
        };
        ctor_specs.push((cid, num_fields));
    }
    let p_count = num_params as usize;
    Ok(RecMatchPlan {
        ind_name: ind_id,
        rec_const,
        param_args: args[..p_count].to_vec(),
        index_args: args[p_count..].to_vec(),
        ctors: ctor_specs,
    })
}
