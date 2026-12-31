// SPDX-License-Identifier: BSD-2-Clause

//! Inductive header validation, strict positivity and universe bounds, and canonical recursor synthesis.

use stria::{FlatMap, FlatSet};

use crate::check::checker::TypeChecker;
use crate::check::induct::{
    Check, DeferredInductive, LocalVar, RawCtor, RawIndType, RawRec, derr, err, require,
};
use crate::check::induct_nested::{
    Expansion, RecFieldInfo, analyze_rec_field, match_ind_app, strip_gadgets_rec,
};
use crate::syntax::expr::{BinderInfo, ExprBank, ExprId, ExprKind, FVarId};
use crate::syntax::theory::{Environment, RecRule, Safety};
use crate::syntax::{
    LEVEL_ZERO, LevelId, NameId, format_name, intern_level_param, level_eq,
    level_is_always_nonzero, level_is_zero, level_leq,
};

struct CtorShape {
    ctor: RawCtor,
    fields: Vec<LocalVar>,
    indices: Vec<ExprId>,
    owner: usize,
    rec_fields: Vec<Option<RecFieldInfo>>,
}

pub(super) fn compare_recursors(
    tc: &mut TypeChecker<'_>,
    d: &DeferredInductive,
    synth: &[RawRec],
) -> Check {
    for sr in synth {
        let er = d
            .recs
            .iter()
            .find(|r| r.name == sr.name)
            .ok_or_else(|| err("missing or misnamed recursor"))?;
        require(
            er.all == sr.all
                && er.num_params == sr.num_params
                && er.num_indices == sr.num_indices
                && er.num_motives == sr.num_motives
                && er.num_minors == sr.num_minors
                && er.k == sr.k
                && er.rules.len() == sr.rules.len(),
            "recursor header metadata mismatch",
        )?;
        require(
            er.level_params.len() == sr.level_params.len(),
            "recursor universe parameter count mismatch (invalid large elimination)",
        )?;
        require(
            er.level_params[sr.level_params.len() - d.lparams.len()..] == d.lparams,
            "recursor trailing universe parameters do not match inductive levelParams",
        )?;
        let us = universes(tc, &er.level_params);
        let mut pairs = vec![(er.ty, sr.ty)];
        for (e, s) in er.rules.iter().zip(&sr.rules) {
            require(
                e.ctor == s.ctor && e.nfields == s.nfields,
                "recursor rule constructor or nfields mismatch",
            )?;
            pairs.push((e.rhs, s.rhs));
        }
        let same_lvls = sr.level_params == er.level_params;
        for (actual, expected) in pairs {
            let expected = if same_lvls {
                expected
            } else {
                tc.subst_expr_levels(expected, &sr.level_params, &us)
            };
            if tc.exprs.struct_eq(actual, expected) {
                continue;
            }
            let stripped = strip_gadgets_rec(tc, actual, &mut FlatMap::new())?;
            if !tc.exprs.struct_eq(stripped, expected) {
                tc.mark_tainted();
                require(
                    tc.check_def_eq_with_types(actual, expected)?,
                    "recursor does not match canonical synthesized signature or computation rule",
                )?;
            }
        }
    }
    Ok(())
}
pub(super) fn unfold(exprs: &ExprBank, e: ExprId) -> (ExprKind, Vec<ExprId>) {
    let mut args = Vec::new();
    let head = exprs.unfold_apps(e, &mut args);
    (exprs.kind(head), args)
}
pub(super) fn universes(tc: &mut TypeChecker<'_>, names: &[NameId]) -> Vec<LevelId> {
    names
        .iter()
        .map(|&p| intern_level_param(&mut tc.levels_mut(), p))
        .collect()
}
pub(super) fn strip_gadget(
    env: &Environment,
    tc: &mut TypeChecker<'_>,
    dom: ExprId,
) -> Check<ExprId> {
    let (head, args) = unfold(&tc.exprs, dom);
    let ExprKind::Const(cname, _) = head else {
        return Ok(dom);
    };
    let is_gadget = ((cname == env.wk.out_param || cname == env.wk.semi_out_param)
        && args.len() == 1)
        || ((cname == env.wk.opt_param || cname == env.wk.auto_param) && args.len() == 2);
    if is_gadget && tc.is_def_eq(dom, args[0])? {
        return Ok(args[0]);
    }
    Ok(dom)
}

pub(super) fn push_var(tc: &mut TypeChecker<'_>, ty: ExprId) -> LocalVar {
    let expr = tc.push_local(ty, None);
    let fvar = match tc.exprs.kind(expr) {
        ExprKind::FVar(id) => id,
        _ => unreachable!(),
    };
    LocalVar { fvar, expr, ty }
}

pub(super) fn close_binders(
    tc: &mut TypeChecker<'_>,
    vars: &[LocalVar],
    body: ExprId,
    is_pi: bool,
) -> ExprId {
    if vars.is_empty() {
        return body;
    }
    let fvars: Vec<FVarId> = vars.iter().map(|v| v.fvar).collect();
    let mut acc = tc.exprs.abstract_fvars(body, &fvars);
    for (i, v) in vars.iter().enumerate().rev() {
        let dom = tc.exprs.abstract_fvars(v.ty, &fvars[..i]);
        acc = if is_pi {
            tc.exprs.mk_pi(0, BinderInfo::Default, dom, acc)
        } else {
            tc.exprs.mk_lam(0, BinderInfo::Default, dom, acc)
        };
    }
    acc
}

fn walk_expr(tc: &TypeChecker<'_>, root: ExprId, mut visit: impl FnMut(ExprKind)) {
    let mut visited = FlatSet::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let kind = tc.exprs.kind(cur);
        visit(kind);
        match kind {
            ExprKind::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprKind::Lam(_, _, d, b) | ExprKind::Pi(_, _, d, b) => {
                stack.push(d);
                stack.push(b);
            }
            ExprKind::Let(_, d, v, b) => {
                stack.push(d);
                stack.push(v);
                stack.push(b);
            }
            ExprKind::Proj(_, _, s) => stack.push(s),
            _ => {}
        }
    }
}

pub(super) fn expr_mentions_any_const(
    tc: &TypeChecker<'_>,
    root: ExprId,
    targets: &[NameId],
) -> bool {
    let mut found = false;
    walk_expr(tc, root, |kind| {
        if let ExprKind::Const(n, _) = kind {
            found |= targets.contains(&n);
        }
    });
    found
}

pub(super) fn collect_fvars(tc: &TypeChecker<'_>, root: ExprId, out: &mut FlatSet<FVarId>) {
    if !tc.exprs.has_fvar(root) {
        return;
    }
    walk_expr(tc, root, |kind| {
        if let ExprKind::FVar(fv) = kind {
            out.insert(fv);
        }
    });
}

pub(super) fn pi(tc: &mut TypeChecker<'_>, ty: ExprId) -> Check<(ExprId, ExprId)> {
    let ty = if tc.exprs.is_pi(ty) { ty } else { tc.whnf(ty)? };
    let ExprKind::Pi(_, _, dom, body) = tc.exprs.kind(ty) else {
        return Err(err("expected Pi telescope"));
    };
    Ok((strip_gadget(tc.env, tc, dom)?, body))
}

// Reuse shared parameters only after checking their domains in the current telescope.
pub(super) fn open_binders(
    tc: &mut TypeChecker<'_>,
    mut ty: ExprId,
    shared: &[LocalVar],
    count: usize,
) -> Check<(Vec<LocalVar>, ExprId)> {
    let mut vars = Vec::with_capacity(count);
    let mut pending = Vec::with_capacity(count);
    for i in 0..count {
        if !tc.exprs.is_pi(ty) {
            ty = tc.exprs.instantiate_rev(ty, &pending);
            pending.clear();
        }
        let (raw_dom, body) = if tc.exprs.is_pi(ty) {
            match tc.exprs.kind(ty) {
                ExprKind::Pi(_, _, d, b) => (d, b),
                _ => unreachable!(),
            }
        } else {
            let w = tc.whnf(ty)?;
            let ExprKind::Pi(_, _, d, b) = tc.exprs.kind(w) else {
                return Err(err("expected Pi telescope"));
            };
            (d, b)
        };
        let dom_inst = tc.exprs.instantiate_rev(raw_dom, &pending);
        let dom = strip_gadget(tc.env, tc, dom_inst)?;
        let var = if let Some(&var) = shared.get(i) {
            if dom != var.ty {
                require(
                    tc.is_def_eq(dom, var.ty)?,
                    "telescope parameter domain mismatch",
                )?;
            }
            var
        } else {
            push_var(tc, dom)
        };
        vars.push(var);
        pending.push(var.expr);
        ty = body;
    }
    ty = tc.exprs.instantiate_rev(ty, &pending);
    Ok((vars, ty))
}
pub(super) fn instantiate_pi_params(
    tc: &mut TypeChecker<'_>,
    mut ty: ExprId,
    args: &[ExprId],
) -> Check<ExprId> {
    let mut pending = Vec::with_capacity(args.len());
    for &arg in args {
        if !tc.exprs.is_pi(ty) {
            ty = tc.exprs.instantiate_rev(ty, &pending);
            pending.clear();
            ty = tc.whnf(ty)?;
        }
        let ExprKind::Pi(_, _, _, body) = tc.exprs.kind(ty) else {
            return Err(err("expected Pi telescope"));
        };
        pending.push(arg);
        ty = body;
    }
    Ok(tc.exprs.instantiate_rev(ty, &pending))
}
pub(super) fn app_vars(tc: &mut TypeChecker<'_>, head: ExprId, vars: &[LocalVar]) -> ExprId {
    vars.iter()
        .fold(head, |head, var| tc.exprs.mk_app(head, var.expr))
}

pub(super) fn check_ind_headers_in_tc(
    tc: &mut TypeChecker<'_>,
    types: &mut [RawIndType],
    np: usize,
) -> Check<(Vec<LocalVar>, LevelId)> {
    let mut params: Vec<LocalVar> = Vec::with_capacity(np);
    let mut level = LEVEL_ZERO;
    for (i, t) in types.iter_mut().enumerate() {
        tc.ensure_type_sort(t.ty)?;
        let (opened, cur) = open_binders(tc, t.ty, &params, np)?;
        params = opened;
        let (indices, cur) = open_binders(tc, cur, &[], t.num_indices as usize)?;
        let w = tc.whnf(cur)?;
        let ExprKind::Sort(l) = tc.exprs.kind(w) else {
            return Err(err("inductive arity does not end in Sort"));
        };
        if i == 0 {
            level = l;
        }
        let (b, sc) = tc.levels_mut();
        require(
            level_eq(b, sc, level, l),
            "mutual inductive resultant Sort mismatch",
        )?;
        let sort = tc.mk_sort(l);
        let tail = close_binders(tc, &indices, sort, true);
        t.ty = close_binders(tc, &params, tail, true);
    }
    Ok((params, level))
}
pub(super) fn synth_recursors_in_tc(
    tc: &mut TypeChecker<'_>,
    d: &DeferredInductive,
    exp: &Expansion<'_>,
    result_level: LevelId,
) -> Check<(Vec<RawRec>, bool, bool)> {
    let exp_types = &exp.types;
    let exp_ctors = &exp.ctors;
    let expanded_all = &exp.types[0].all;
    let orig_type_names = &d.types[0].all;
    let lparams = &d.lparams;
    let num_params = d.types[0].num_params as usize;
    let safety = d.safety;
    let rec_names_pre: Vec<_> = d
        .rec_names_pre
        .iter()
        .copied()
        .chain(exp.aux.iter().map(|a| a.aux_rec))
        .collect();
    let fresh_elim_param = d.fresh_elim_param;
    let ind_us = universes(tc, lparams);
    let mut params = Vec::with_capacity(num_params);
    let mut all_indices: Vec<Vec<LocalVar>> = Vec::with_capacity(exp_types.len());

    for t in exp_types {
        let (opened, cur) = open_binders(tc, t.ty, &params, num_params)?;
        params = opened;
        all_indices.push(open_binders(tc, cur, &[], t.num_indices as usize)?.0);
    }

    let (b, sc) = tc.levels_mut();
    let is_prop_ind = level_is_zero(b, sc, result_level);
    let mut shapes: Vec<CtorShape> = Vec::with_capacity(exp_ctors.len());
    let mut any_rec = false;
    let mut any_refl = false;

    for (owner_idx, t) in exp_types.iter().enumerate() {
        for &cname in &t.ctors {
            let c = exp_ctors
                .iter()
                .find(|x| x.name == cname)
                .ok_or_else(|| err("missing expanded constructor"))?
                .clone();
            if owner_idx >= d.types.len() {
                let _ = tc.ensure_type_sort(c.ty)?;
            }
            let (_, mut cur) = open_binders(tc, c.ty, &params, num_params)?;

            let cerr = |tc: &TypeChecker<'_>, msg: &str| {
                Err(derr(&format_name(&tc.env.names, c.name), msg))
            };
            let mut fields = Vec::with_capacity(c.num_fields as usize);
            let mut rec_fields = Vec::with_capacity(c.num_fields as usize);
            let mut pending_f = Vec::with_capacity(c.num_fields as usize);
            while let ExprKind::Pi(_, _, raw_dom, body) = tc.exprs.kind(cur) {
                let dom = tc.exprs.instantiate_rev(raw_dom, &pending_f);
                let field_sort = tc.infer_sort_unchecked(dom)?;
                let (b, sc) = tc.levels_mut();
                if !is_prop_ind && !level_leq(b, sc, field_sort, result_level) {
                    return cerr(
                        tc,
                        "constructor field universe exceeds inductive resultant Sort",
                    );
                }
                let clean_dom = strip_gadget(tc.env, tc, dom)?;
                let has_ind = expr_mentions_any_const(tc, clean_dom, expanded_all);
                any_rec |= has_ind;
                let rec = analyze_rec_field(
                    tc,
                    clean_dom,
                    exp_types,
                    expanded_all,
                    &ind_us,
                    &params,
                    safety,
                )?;
                any_refl |= rec.as_ref().is_some_and(|(xs, _, _)| !xs.is_empty());
                rec_fields.push(rec);
                let fv = push_var(tc, clean_dom);
                fields.push(fv);
                pending_f.push(fv.expr);
                cur = body;
            }
            cur = tc.exprs.instantiate_rev(cur, &pending_f);
            if fields.len() != c.num_fields as usize {
                return cerr(
                    tc,
                    "constructor numFields mismatch (non-Pi return or unreduced type)",
                );
            }
            let Some((ret_owner, ret_indices)) =
                match_ind_app(tc, cur, exp_types, expanded_all, &ind_us, &params)
            else {
                return cerr(tc, "invalid constructor return type application");
            };
            if ret_owner != owner_idx {
                return cerr(tc, "constructor returns wrong mutual inductive type");
            }
            shapes.push(CtorShape {
                ctor: c,
                fields,
                indices: ret_indices,
                owner: owner_idx,
                rec_fields,
            });
        }
    }

    let definitely_nonzero = level_is_always_nonzero(&tc.levels(), result_level);
    let large_elim = if definitely_nonzero {
        true
    } else if exp_types.len() > 1 {
        false
    } else if shapes.is_empty() {
        true
    } else if shapes.len() > 1 {
        false
    } else {
        let s0 = &shapes[0];
        let mut ok = true;
        for fld in &s0.fields {
            let fs = tc.infer_sort_unchecked(fld.ty)?;
            let (b, sc) = tc.levels_mut();
            if !level_is_zero(b, sc, fs) && !s0.indices.contains(&fld.expr) {
                ok = false;
                break;
            }
        }
        ok
    };

    let is_k =
        is_prop_ind && exp_types.len() == 1 && shapes.len() == 1 && shapes[0].fields.is_empty();

    let mut rec_lparams = lparams.to_vec();
    let motive_lvl = if large_elim {
        rec_lparams.insert(0, fresh_elim_param);
        intern_level_param(&mut tc.levels_mut(), fresh_elim_param)
    } else {
        LEVEL_ZERO
    };
    let motive_sort = tc.mk_sort(motive_lvl);
    let rec_us = universes(tc, &rec_lparams);

    let mut motives = Vec::with_capacity(exp_types.len());
    let mut majors = Vec::with_capacity(exp_types.len());
    for (ti, t) in exp_types.iter().enumerate() {
        let ind_c = tc.mk_const(t.name, &ind_us);
        let mut ind_app = app_vars(tc, ind_c, &params);
        ind_app = app_vars(tc, ind_app, &all_indices[ti]);
        let major = push_var(tc, ind_app);
        let m_body = close_binders(tc, &[major], motive_sort, true);
        let m_ty = close_binders(tc, &all_indices[ti], m_body, true);
        let motive = push_var(tc, m_ty);
        motives.push(motive);
        majors.push(major);
    }

    let mut minors = Vec::with_capacity(shapes.len());
    for shape in &shapes {
        let ctor_c = tc.mk_const(shape.ctor.name, &ind_us);
        let mut ctor_app = app_vars(tc, ctor_c, &params);
        ctor_app = app_vars(tc, ctor_app, &shape.fields);
        let mut concl = tc
            .exprs
            .mk_app_many(motives[shape.owner].expr, &shape.indices);
        concl = tc.exprs.mk_app(concl, ctor_app);

        let mut ih_vars = Vec::new();
        for (fld, rec) in shape.fields.iter().zip(&shape.rec_fields) {
            if let Some((xs, target_owner, target_indices)) = rec {
                let applied_fld = app_vars(tc, fld.expr, xs);
                let mut ih_body = tc
                    .exprs
                    .mk_app_many(motives[*target_owner].expr, target_indices);
                ih_body = tc.exprs.mk_app(ih_body, applied_fld);
                let ih_ty = close_binders(tc, xs, ih_body, true);
                ih_vars.push(push_var(tc, ih_ty));
            }
        }
        let inner_pi = close_binders(tc, &ih_vars, concl, true);
        let minor_ty = close_binders(tc, &shape.fields, inner_pi, true);
        minors.push(push_var(tc, minor_ty));
    }

    let prefix_vars: Vec<_> = params
        .iter()
        .chain(&motives)
        .chain(&minors)
        .copied()
        .collect();
    let prefix_exprs: Vec<ExprId> = prefix_vars.iter().map(|v| v.expr).collect();

    let mut generated_recs = Vec::with_capacity(exp_types.len());
    for (owner_idx, t) in exp_types.iter().enumerate() {
        let mut ret_app = tc.exprs.mk_app_many(
            motives[owner_idx].expr,
            &all_indices[owner_idx]
                .iter()
                .map(|v| v.expr)
                .collect::<Vec<_>>(),
        );
        ret_app = tc.exprs.mk_app(ret_app, majors[owner_idx].expr);
        let mut tail_vars = all_indices[owner_idx].clone();
        tail_vars.push(majors[owner_idx]);
        let rec_tail = close_binders(tc, &tail_vars, ret_app, true);
        let rec_ty = close_binders(tc, &prefix_vars, rec_tail, true);

        let mut rules = Vec::new();
        for (minor_idx, shape) in shapes.iter().enumerate() {
            if shape.owner != owner_idx {
                continue;
            }
            let mut ih_terms = Vec::new();
            for (fld, rec) in shape.fields.iter().zip(&shape.rec_fields) {
                if let Some((xs, target_owner, target_indices)) = rec {
                    let rec_c = tc.mk_const(rec_names_pre[*target_owner], &rec_us);
                    let mut call = tc.exprs.mk_app_many(rec_c, &prefix_exprs);
                    call = tc.exprs.mk_app_many(call, target_indices);
                    let applied_fld = app_vars(tc, fld.expr, xs);
                    call = tc.exprs.mk_app(call, applied_fld);
                    ih_terms.push(close_binders(tc, xs, call, false));
                }
            }
            let mut rhs_body = app_vars(tc, minors[minor_idx].expr, &shape.fields);
            rhs_body = tc.exprs.mk_app_many(rhs_body, &ih_terms);
            let rhs_fields = close_binders(tc, &shape.fields, rhs_body, false);
            let rhs_full = close_binders(tc, &prefix_vars, rhs_fields, false);
            rules.push(RecRule {
                ctor: shape.ctor.name,
                nfields: shape.fields.len() as u32,
                rhs: rhs_full,
            });
        }

        generated_recs.push(RawRec {
            name: rec_names_pre[owner_idx],
            level_params: rec_lparams.clone(),
            ty: rec_ty,
            all: orig_type_names.to_vec(),
            num_params: num_params as u32,
            num_indices: t.num_indices,
            num_motives: exp_types.len() as u32,
            num_minors: shapes.len() as u32,
            rules,
            k: is_k,
            unsafe_decl: safety == Safety::Unsafe,
        });
    }

    Ok((generated_recs, any_rec, any_refl))
}
