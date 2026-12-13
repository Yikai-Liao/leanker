// SPDX-License-Identifier: BSD-2-Clause

//! `DeclSigMeta`-guided polymorphic call unification and 1-step deterministic
//! typeclass dictionary projection (`with lk.using(...)` + local/global instances).

use crate::env::OpenExprView;
use crate::env::{DeclKind, ParamMeta};
use crate::lang::lower::{BinderFrame, LowerCtx, UsingDict, span_err};
use crate::lang::parser::{BinOp, CallArg, Expr, UnaryOp};
use crate::lang::{CompileError, Span};
use crate::syntax::{
    BinderInfo, ExprId, ExprView, expr_has_level_param, expr_view, loose_bvar_range, mk_const,
};
use crate::syntax::{
    LEVEL_ZERO, LevelBank, LevelId, LevelRead, LevelView, NameId, format_name, level_view,
    lookup_dotted_name,
};
use crate::tc::ScopedTcSession;

impl<'a> LowerCtx<'a> {
    fn enter_open_frames(sess: &mut ScopedTcSession<'_>, frames: &[BinderFrame]) {
        for frame in frames {
            let dom_open = sess.open_bvars(frame.ty);
            let val_open = frame.let_val.map(|v| sess.open_bvars(v));
            let _ = sess.push_binder_open(dom_open, val_open);
        }
    }

    pub(super) fn run_in_open_tc<R>(
        &mut self,
        f: impl FnOnce(&mut ScopedTcSession<'_>, &[UsingDict], u32) -> R,
    ) -> R {
        let (frames, using, cur_depth) = (
            self.binder_frames.clone(),
            self.using_dicts.clone(),
            self.depth,
        );
        self.env.with_scoped_tc(|sess| {
            Self::enter_open_frames(sess, &frames);
            f(sess, &using, cur_depth)
        })
    }

    pub(super) fn run_in_open_tc_expr(
        &mut self,
        f: impl FnOnce(&mut ScopedTcSession<'_>, &[UsingDict], u32) -> Result<ExprId, CompileError>,
    ) -> Result<ExprId, CompileError> {
        let (frames, using, cur_depth) = (
            self.binder_frames.clone(),
            self.using_dicts.clone(),
            self.depth,
        );
        self.env.with_scoped_expr(|sess| {
            Self::enter_open_frames(sess, &frames);
            f(sess, &using, cur_depth)
        })
    }

    pub(super) fn run_in_open_tc_opt_pair(
        &mut self,
        f: impl FnOnce(&mut ScopedTcSession<'_>, &[UsingDict], u32) -> Option<(ExprId, ExprId)>,
    ) -> Option<(ExprId, ExprId)> {
        let (frames, using, cur_depth) = (
            self.binder_frames.clone(),
            self.using_dicts.clone(),
            self.depth,
        );
        self.env.with_scoped_expr_opt_pair(|sess| {
            Self::enter_open_frames(sess, &frames);
            f(sess, &using, cur_depth)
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
                .map_err(|ke| span_err(sp, format!("expected Sort/Type: {ke}")))
        })
    }

    pub(super) fn extract_pi_domain_bvar(
        &mut self,
        ty_bvar: ExprId,
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        self.run_in_open_tc_expr(|sess, _, _| {
            let open = sess.open_bvars(ty_bvar);
            let w = sess
                .whnf_open(open)
                .map_err(|ke| span_err(sp, format!("WHNF failed: {ke}")))?;
            let OpenExprView::Pi(_, _, dom, _) = sess.tc.exprs.view(w) else {
                return Err(span_err(sp, "expected function Pi type"));
            };
            Ok(sess.close_to_bvars(dom))
        })
    }

    pub(super) fn apply_const_callable(
        &mut self,
        cid: NameId,
        explicit_lvls: Option<Vec<LevelId>>,
        pre_args_bvar: &[ExprId],
        ast_args: &[CallArg],
        sp: Span,
    ) -> Result<ExprId, CompileError> {
        let mut raw_asts = Vec::with_capacity(ast_args.len());
        for a in ast_args {
            match a {
                CallArg::Pos(e) => raw_asts.push(e),
                CallArg::Kw { name, .. } => {
                    return Err(CompileError::new(
                        Some(sp),
                        format!("unexpected keyword argument `{name}`"),
                    ));
                }
            }
        }
        let total_pos = pre_args_bvar.len() + raw_asts.len();
        if total_pos == 0 {
            return Ok(match explicit_lvls {
                Some(ls) => mk_const(&mut self.env.exprs, &self.env.levels, cid, &ls),
                None => self.const_default_levels(cid),
            });
        }

        let mut pos_bvars: Vec<(ExprId, Option<&Expr>)> = Vec::with_capacity(total_pos);
        for &pe in pre_args_bvar {
            pos_bvars.push((pe, None));
        }
        for &ae in &raw_asts {
            let lowered = self.lower_expr_expected(ae, None)?;
            pos_bvars.push((lowered, is_pure_numeric_ast(ae).then_some(ae)));
        }

        let Some(info) = self.env.get(cid).cloned() else {
            return Err(CompileError::new(Some(sp), "unknown callable constant"));
        };
        let sig_params: Vec<ParamMeta> = self
            .env
            .get_sig_meta(cid)
            .filter(|m| !m.params.is_empty())
            .map(|m| m.params.clone())
            .or_else(|| {
                if let ExprView::Const(pid, _) = expr_view(&self.env.exprs, info.ty) {
                    self.env
                        .get_sig_meta(pid)
                        .filter(|m| !m.val_binders.is_empty())
                        .map(|m| m.val_binders.clone())
                } else {
                    None
                }
            })
            .unwrap_or_default();

        // Extract raw `Pi` domains for 1-step implicit & universe parameter unification.
        let mut raw_ty_root = info.ty;
        if !matches!(
            expr_view(&self.env.exprs, raw_ty_root),
            ExprView::Pi(_, _, _, _)
        ) && let ExprView::Const(pid, _) = expr_view(&self.env.exprs, raw_ty_root)
            && let Some(pinfo) = self.env.get(pid)
            && let DeclKind::Def {
                value: Some(pval), ..
            } = pinfo.kind
        {
            raw_ty_root = pval;
        }
        let mut slot_doms_raw = Vec::new();
        let mut walk_ty = raw_ty_root;
        while let ExprView::Pi(_, _, dom, body) = expr_view(&self.env.exprs, walk_ty) {
            slot_doms_raw.push(dom);
            walk_ty = body;
        }

        let num_default = sig_params
            .iter()
            .filter(|p| p.bi == BinderInfo::Default)
            .count();
        let bind_implicits = !sig_params.is_empty() && total_pos > num_default;

        let mut pos_to_slot = Vec::with_capacity(total_pos);
        let mut cursor = 0usize;
        for _ in 0..total_pos {
            loop {
                let bi = sig_params.get(cursor).map_or(BinderInfo::Default, |p| p.bi);
                let takes_pos =
                    bi == BinderInfo::Default || (bind_implicits && bi != BinderInfo::InstImplicit);
                if takes_pos {
                    pos_to_slot.push(cursor);
                    cursor += 1;
                    break;
                }
                cursor += 1;
                if cursor > sig_params.len() + total_pos + 16 {
                    return Err(CompileError::new(Some(sp), "too many arguments in call"));
                }
            }
        }
        let last_slot = *pos_to_slot.last().unwrap();

        // Check if any pure-numeric positional argument needs expected-type coercion first.
        for (m, &slot_k) in pos_to_slot.iter().enumerate() {
            if let Some(num_ast) = pos_bvars[m].1
                && slot_k < slot_doms_raw.len()
                && loose_bvar_range(&self.env.exprs, slot_doms_raw[slot_k]) == 0
                && !expr_has_level_param(&self.env.exprs, slot_doms_raw[slot_k])
            {
                pos_bvars[m].0 = self.lower_expr_expected(num_ast, Some(slot_doms_raw[slot_k]))?;
            }
        }

        self.run_in_open_tc_expr(|sess, using_dicts, cur_depth| {
            let mut pos_open = Vec::with_capacity(total_pos);
            let mut pos_ty_open = Vec::with_capacity(total_pos);
            for &(eb, _) in &pos_bvars {
                let eo = sess.open_bvars(eb);
                let to = sess.infer_open(eo);
                pos_open.push(eo);
                pos_ty_open.push(to);
            }

            let mut solved_lvls: Vec<Option<LevelId>> = vec![None; info.level_params.len()];
            let mut solved_slots: Vec<Option<ExprId>> = vec![None; last_slot + 1];
            for (m, &slot_k) in pos_to_slot.iter().enumerate() {
                solved_slots[slot_k] = Some(pos_open[m]);
                if slot_k < slot_doms_raw.len() {
                    let dom_pat = slot_doms_raw[slot_k];
                    if let OpenExprView::Sort(u_pat) = sess.tc.exprs.view(dom_pat) {
                        if let Ok(act_u) = sess.ensure_sort_open(pos_open[m]) {
                            unify_level_pat(
                                &sess.tc.levels(),
                                u_pat,
                                act_u,
                                &info.level_params,
                                &mut solved_lvls,
                            );
                        }
                    } else if let Ok(aty) = pos_ty_open[m] {
                        let mut uctx = UnifyCtx {
                            slot_doms: &slot_doms_raw,
                            lparams: &info.level_params,
                            solved_lvls: &mut solved_lvls,
                            solved_slots: &mut solved_slots,
                        };
                        unify_bvar_pat(sess, slot_k, dom_pat, aty, &mut uctx);
                    }
                }
            }

            let final_lvls = explicit_lvls.unwrap_or_else(|| {
                solved_lvls
                    .into_iter()
                    .map(|o| o.unwrap_or(LEVEL_ZERO))
                    .collect()
            });
            let mut cur_open = sess.tc.mk_const(cid, &final_lvls);
            let mut cur_ty = sess
                .infer_open(cur_open)
                .map_err(|ke| CompileError::new(Some(sp), format!("callable type error: {ke}")))?;

            for (slot_k, &solved_opt) in solved_slots.iter().enumerate().take(last_slot + 1) {
                cur_ty = sess.whnf_open(cur_ty).map_err(|ke| {
                    CompileError::new(Some(sp), format!("callable WHNF error: {ke}"))
                })?;
                let OpenExprView::Pi(_, _, dom_open, body_bvar1) = sess.tc.exprs.view(cur_ty)
                else {
                    return Err(CompileError::new(
                        Some(sp),
                        format!(
                            "`{}` applied to too many arguments",
                            format_name(&sess.tc.env.names, cid)
                        ),
                    ));
                };
                let bi = sig_params.get(slot_k).map_or(BinderInfo::Default, |p| p.bi);
                let arg_open = if let Some(val) = solved_opt {
                    val
                } else if bi == BinderInfo::InstImplicit {
                    resolve_instance_open(sess, using_dicts, cur_depth, dom_open, sp)?
                } else {
                    return Err(CompileError::new(
                        Some(sp),
                        format!(
                            "cannot synthesize implicit parameter #{} of `{}`",
                            slot_k + 1,
                            format_name(&sess.tc.env.names, cid)
                        ),
                    ));
                };
                cur_open = sess.tc.exprs.mk_app(cur_open, arg_open);
                cur_ty = sess.tc.exprs.instantiate1(body_bvar1, arg_open);
            }
            let mut next_slot = last_slot + 1;
            while sig_params
                .get(next_slot)
                .is_some_and(|p| p.bi == BinderInfo::InstImplicit)
            {
                let Ok(wty) = sess.whnf_open(cur_ty) else {
                    break;
                };
                cur_ty = wty;
                let OpenExprView::Pi(_, _, dom_open, body_bvar1) = sess.tc.exprs.view(cur_ty)
                else {
                    break;
                };
                let Ok(inst_open) =
                    resolve_instance_open(sess, using_dicts, cur_depth, dom_open, sp)
                else {
                    break;
                };
                cur_open = sess.tc.exprs.mk_app(cur_open, inst_open);
                cur_ty = sess.tc.exprs.instantiate1(body_bvar1, inst_open);
                next_slot += 1;
            }
            Ok(sess.close_to_bvars(cur_open))
        })
    }
}

fn unify_level_pat(
    levels: &impl LevelRead,
    pat: LevelId,
    act: LevelId,
    lparams: &[NameId],
    solved: &mut [Option<LevelId>],
) {
    match level_view(levels, pat) {
        LevelView::Param(pid) => {
            if let Some(pos) = lparams.iter().position(|&p| p == pid)
                && solved[pos].is_none()
            {
                solved[pos] = Some(act);
            }
        }
        LevelView::Succ(inner_pat) => {
            if let LevelView::Succ(inner_act) = level_view(levels, act) {
                unify_level_pat(levels, inner_pat, inner_act, lparams, solved);
            }
        }
        _ => {}
    }
}

struct UnifyCtx<'a> {
    slot_doms: &'a [ExprId],
    lparams: &'a [NameId],
    solved_lvls: &'a mut [Option<LevelId>],
    solved_slots: &'a mut [Option<ExprId>],
}

fn unify_bvar_pat(
    sess: &mut ScopedTcSession<'_>,
    slot_idx: usize,
    pat_bvar: ExprId,
    actual_open: ExprId,
    uctx: &mut UnifyCtx<'_>,
) {
    match sess.tc.exprs.view(pat_bvar) {
        OpenExprView::BVar(rel) => {
            let r = rel as usize;
            if r < slot_idx {
                let target = slot_idx - 1 - r;
                if uctx.solved_slots[target].is_none() {
                    uctx.solved_slots[target] = Some(actual_open);
                    if target < uctx.slot_doms.len()
                        && let OpenExprView::Sort(u_pat) =
                            sess.tc.exprs.view(uctx.slot_doms[target])
                        && let Ok(act_u) = sess.ensure_sort_open(actual_open)
                    {
                        unify_level_pat(
                            &sess.tc.levels(),
                            u_pat,
                            act_u,
                            uctx.lparams,
                            uctx.solved_lvls,
                        );
                    }
                }
            }
        }
        OpenExprView::App(_, _) => {
            let mut p_args = Vec::new();
            let p_head = sess.tc.exprs.unfold_apps(pat_bvar, &mut p_args);
            let OpenExprView::Const(pc, p_sl) = sess.tc.exprs.view(p_head) else {
                return;
            };
            let p_lvls: Vec<LevelId> = sess.tc.exprs.level_slice(p_sl).to_vec();
            let mut a_args = Vec::new();
            let mut a_head = sess.tc.exprs.unfold_apps(actual_open, &mut a_args);
            if !matches!(sess.tc.exprs.view(a_head), OpenExprView::Const(ac, _) if ac == pc)
                && let Ok(w) = sess.whnf_open(actual_open)
            {
                a_args.clear();
                a_head = sess.tc.exprs.unfold_apps(w, &mut a_args);
            }
            if let OpenExprView::Const(ac, a_sl) = sess.tc.exprs.view(a_head)
                && ac == pc
                && p_args.len() == a_args.len()
            {
                let a_lvls: Vec<LevelId> = sess.tc.exprs.level_slice(a_sl).to_vec();
                for (&pl, &al) in p_lvls.iter().zip(a_lvls.iter()) {
                    unify_level_pat(&sess.tc.levels(), pl, al, uctx.lparams, uctx.solved_lvls);
                }
                for (&pa, &aa) in p_args.iter().zip(a_args.iter()) {
                    unify_bvar_pat(sess, slot_idx, pa, aa, uctx);
                }
            }
        }
        _ => {}
    }
}

pub(super) fn resolve_instance_open(
    sess: &mut ScopedTcSession<'_>,
    using_dicts: &[UsingDict],
    cur_depth: u32,
    target_open: ExprId,
    sp: Span,
) -> Result<ExprId, CompileError> {
    let mut candidates: Vec<(ExprId, ExprId)> = Vec::new();
    for ud in using_dicts.iter().rev() {
        let eb = if cur_depth > ud.def_depth && sess.tc.exprs.loose_bvar_range(ud.expr) > 0 {
            sess.tc
                .exprs
                .lift_loose_bvars(ud.expr, 0, cur_depth - ud.def_depth)
        } else {
            ud.expr
        };
        let eo = sess.open_bvars(eb);
        if let Ok(to) = sess.infer_open(eo) {
            if to == target_open || sess.is_def_eq_open(to, target_open).unwrap_or(false) {
                return Ok(eo);
            }
            candidates.push((eo, to));
        }
    }
    let fvars: Vec<_> = sess.fvars().iter().copied().rev().collect();
    for fv in fvars {
        let eo = sess.tc.exprs.mk_fvar(fv);
        if let Ok(to) = sess.infer_open(eo) {
            if to == target_open || sess.is_def_eq_open(to, target_open).unwrap_or(false) {
                return Ok(eo);
            }
            candidates.push((eo, to));
        }
    }

    for (eo, to) in &candidates {
        if let Some(proj) = project_superclass_open(sess, *eo, *to, target_open) {
            return Ok(proj);
        }
    }

    // Concrete global carrier lookup (1-step deterministic table).
    let mut targs = Vec::new();
    let thead = sess.tc.exprs.unfold_apps(target_open, &mut targs);
    if let OpenExprView::Const(cls_id, _) = sess.tc.exprs.view(thead)
        && let Some(&carrier_open) = targs.first()
    {
        let cls_nm = format_name(&sess.tc.env.names, cls_id);
        let mut cargs = Vec::new();
        let mut chead = sess.tc.exprs.unfold_apps(carrier_open, &mut cargs);
        if !matches!(sess.tc.exprs.view(chead), OpenExprView::Const(_, _))
            && let Ok(cw) = sess.whnf_open(carrier_open)
        {
            cargs.clear();
            chead = sess.tc.exprs.unfold_apps(cw, &mut cargs);
        }
        if let OpenExprView::Const(ccid, _) = sess.tc.exprs.view(chead) {
            let cnm = format_name(&sess.tc.env.names, ccid);
            for direct in [format!("{cnm}.inst{cls_nm}"), format!("inst{cls_nm}{cnm}")] {
                if let Some(id) = lookup_dotted_name(&sess.tc.env.names, &direct)
                    && sess.tc.env.contains(id)
                {
                    let e = sess.tc.mk_const(id, &[]);
                    if sess
                        .infer_open(e)
                        .is_ok_and(|t| sess.is_def_eq_open(t, target_open).unwrap_or(false))
                    {
                        return Ok(e);
                    }
                }
            }
            const RICH_BASES: &[&str] = &[
                "Field",
                "CommRing",
                "Ring",
                "CommSemiring",
                "Semiring",
                "MulZeroClass",
                "DivInvMonoid",
                "LinearOrderedRing",
                "LinearOrder",
            ];
            for rb in RICH_BASES {
                for cand_nm in [format!("{cnm}.inst{rb}"), format!("inst{rb}{cnm}")] {
                    if let Some(id) = lookup_dotted_name(&sess.tc.env.names, &cand_nm)
                        && sess.tc.env.contains(id)
                    {
                        let e = sess.tc.mk_const(id, &[]);
                        if let Ok(et) = sess.infer_open(e)
                            && let Some(p) = project_superclass_open(sess, e, et, target_open)
                        {
                            return Ok(p);
                        }
                    }
                }
            }
        }
    }

    Err(CompileError::new(
        Some(sp),
        "unable to synthesize required typeclass instance from active scope",
    ))
}

fn project_superclass_open(
    sess: &mut ScopedTcSession<'_>,
    inst_open: ExprId,
    inst_ty_open: ExprId,
    target_open: ExprId,
) -> Option<ExprId> {
    let mut s_args = Vec::new();
    let s_head = sess.tc.exprs.unfold_apps(inst_ty_open, &mut s_args);
    let mut d_args = Vec::new();
    let d_head = sess.tc.exprs.unfold_apps(target_open, &mut d_args);
    let (OpenExprView::Const(sid, s_sl), OpenExprView::Const(did, _)) =
        (sess.tc.exprs.view(s_head), sess.tc.exprs.view(d_head))
    else {
        return None;
    };
    let (&s_car, &d_car) = (s_args.first()?, d_args.first()?);
    if s_car != d_car && !sess.is_def_eq_open(s_car, d_car).unwrap_or(false) {
        return None;
    }
    let u = sess
        .tc
        .exprs
        .level_slice(s_sl)
        .first()
        .copied()
        .unwrap_or(LEVEL_ZERO);
    let src = format_name(&sess.tc.env.names, sid);
    let dst = format_name(&sess.tc.env.names, did);
    if src == dst {
        return Some(inst_open);
    }

    const CHAINS: &[&[&str]] = &[
        &[
            "Field.toSemifield",
            "Semifield.toCommGroupWithZero",
            "CommGroupWithZero.toCommMonoidWithZero",
            "CommMonoidWithZero.toCommMonoid",
        ],
        &[
            "Field.toDivisionRing",
            "DivisionRing.toDivInvMonoid",
            "DivInvMonoid.toDiv",
        ],
        &["Field.toCommRing", "CommRing.toCommMonoid"],
        &[
            "CommRing.toRing",
            "Ring.toAddCommGroup",
            "AddCommGroup.toAddGroup",
            "AddGroup.toSubNegMonoid",
            "SubNegMonoid.toSub",
        ],
        &[
            "CommRing.toRing",
            "Ring.toAddCommGroup",
            "AddCommGroup.toAddGroup",
            "AddGroup.toSubNegMonoid",
            "SubNegMonoid.toNeg",
        ],
        &[
            "CommRing.toRing",
            "Ring.toAddGroupWithOne",
            "AddGroupWithOne.toAddMonoidWithOne",
            "AddMonoidWithOne.toNatCast",
        ],
        &[
            "CommRing.toRing",
            "Ring.toAddGroupWithOne",
            "AddGroupWithOne.toAddMonoidWithOne",
            "AddMonoidWithOne.toOne",
        ],
        &[
            "CommRing.toCommSemiring",
            "CommSemiring.toSemiring",
            "Semiring.toNonUnitalSemiring",
            "NonUnitalSemiring.toAddCommMonoid",
            "AddCommMonoid.toAddMonoid",
            "AddMonoid.toAddZeroClass",
            "AddZeroClass.toAdd",
        ],
        &[
            "CommRing.toCommSemiring",
            "CommSemiring.toSemiring",
            "Semiring.toNonUnitalSemiring",
            "NonUnitalSemiring.toMulZeroClass",
            "MulZeroClass.toZero",
        ],
        &[
            "CommRing.toCommSemiring",
            "CommSemiring.toCommMonoidWithZero",
            "CommMonoidWithZero.toMulZeroOneClass",
            "MulZeroOneClass.toMulOneClass",
            "MulOneClass.toMul",
        ],
        &[
            "CommRing.toCommSemiring",
            "CommSemiring.toCommMonoidWithZero",
            "CommMonoidWithZero.toMulZeroOneClass",
            "MulZeroOneClass.toMulOneClass",
            "MulOneClass.toOne",
        ],
        &[
            "LinearOrderedRing.toLinearOrderedAddCommGroup",
            "LinearOrderedAddCommGroup.toLinearOrder",
            "LinearOrder.toPartialOrder",
            "PartialOrder.toPreorder",
            "Preorder.toLE",
        ],
        &[
            "LinearOrderedRing.toLinearOrderedAddCommGroup",
            "LinearOrderedAddCommGroup.toLinearOrder",
            "LinearOrder.toPartialOrder",
            "PartialOrder.toPreorder",
            "Preorder.toLT",
        ],
    ];

    let start_pfx = format!("{src}.");
    let end_sfx = format!(".to{dst}");
    for ch in CHAINS {
        if let Some(si) = ch.iter().position(|s| s.starts_with(&start_pfx))
            && let Some(ei) = ch.iter().position(|s| s.ends_with(&end_sfx))
            && si <= ei
        {
            let mut cur = inst_open;
            let mut ok = true;
            for &step in &ch[si..=ei] {
                let Some(pid) = lookup_dotted_name(&sess.tc.env.names, step) else {
                    ok = false;
                    break;
                };
                if !sess.tc.env.contains(pid) {
                    ok = false;
                    break;
                }
                let f = sess.tc.mk_const(pid, &[u]);
                cur = sess.tc.exprs.mk_app_many(f, &[s_car, cur]);
            }
            if ok
                && sess
                    .infer_open(cur)
                    .is_ok_and(|t| sess.is_def_eq_open(t, target_open).unwrap_or(false))
            {
                return Some(cur);
            }
        }
    }

    let direct = format!("{src}.to{dst}");
    let pid = lookup_dotted_name(&sess.tc.env.names, &direct)?;
    if !sess.tc.env.contains(pid) {
        return None;
    }
    let f = sess.tc.mk_const(pid, &[u]);
    let cur = sess.tc.exprs.mk_app_many(f, &[s_car, inst_open]);
    sess.infer_open(cur)
        .is_ok_and(|t| sess.is_def_eq_open(t, target_open).unwrap_or(false))
        .then_some(cur)
}

pub(super) fn reorder_struct_call_args(
    args: &[CallArg],
    field_names: &[String],
    sp: Span,
) -> Result<Vec<CallArg>, CompileError> {
    if args.len() != field_names.len() {
        return Err(CompileError::new(
            Some(sp),
            format!(
                "struct constructor expects {} field(s), got {}",
                field_names.len(),
                args.len()
            ),
        ));
    }
    if args.iter().all(|a| matches!(a, CallArg::Pos(_))) {
        return Ok(args.to_vec());
    }
    let mut slots: Vec<Option<Expr>> = vec![None; field_names.len()];
    let mut seen_kw = false;
    for (idx, a) in args.iter().enumerate() {
        match a {
            CallArg::Pos(e) => {
                if seen_kw {
                    return Err(CompileError::new(
                        Some(sp),
                        "positional struct argument cannot follow keyword argument",
                    ));
                }
                slots[idx] = Some(e.clone());
            }
            CallArg::Kw { name, value } => {
                seen_kw = true;
                let Some(pos) = field_names.iter().position(|n| n == name) else {
                    return Err(CompileError::new(
                        Some(sp),
                        format!("unknown struct field `{name}`"),
                    ));
                };
                if slots[pos].is_some() {
                    return Err(CompileError::new(
                        Some(sp),
                        format!("duplicate value for struct field `{name}`"),
                    ));
                }
                slots[pos] = Some(value.clone());
            }
        }
    }
    slots
        .into_iter()
        .map(|o| {
            o.map(CallArg::Pos)
                .ok_or_else(|| CompileError::new(Some(sp), "missing struct field"))
        })
        .collect()
}

pub(super) fn is_pure_numeric_ast(e: &Expr) -> bool {
    match e {
        Expr::IntLit(_, _) => true,
        Expr::Unary {
            op: UnaryOp::Neg | UnaryOp::Pos,
            operand,
            ..
        } => is_pure_numeric_ast(operand),
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Pow,
            lhs,
            rhs,
            ..
        } => is_pure_numeric_ast(lhs) && is_pure_numeric_ast(rhs),
        _ => false,
    }
}

pub(super) fn pred_level(levels: &LevelBank, u_sort: LevelId) -> LevelId {
    match level_view(levels, u_sort) {
        LevelView::Succ(inner) => inner,
        _ => LEVEL_ZERO,
    }
}

pub(super) fn parse_bi_str(s: &str, sp: Span) -> Result<BinderInfo, CompileError> {
    match s {
        "default" => Ok(BinderInfo::Default),
        "implicit" => Ok(BinderInfo::Implicit),
        "strict" | "strict_implicit" | "strictImplicit" => Ok(BinderInfo::StrictImplicit),
        "inst" | "inst_implicit" | "instImplicit" => Ok(BinderInfo::InstImplicit),
        other => Err(CompileError::new(
            Some(sp),
            format!("unknown binder info `{other}`"),
        )),
    }
}
