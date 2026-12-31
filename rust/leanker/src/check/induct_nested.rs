// SPDX-License-Identifier: BSD-2-Clause

//! Nested inductive container specialization, auxiliary family expansion, and recursor restoration.

use stria::{FlatMap, FlatSet};

use crate::check::checker::TypeChecker;
use crate::check::induct::{Check, DeferredInductive, LocalVar, RawCtor, RawIndType, err, require};
use crate::check::recursor::{
    app_vars, close_binders, collect_fvars, expr_mentions_any_const, instantiate_pi_params,
    open_binders, pi, push_var, unfold, universes,
};
use crate::syntax::expr::{ExprId, ExprKind};
use crate::syntax::theory::{DeclKind, Safety};
use crate::syntax::{LevelId, NameBank, NameId, intern_name_str};

pub(super) struct NestedAux {
    pub(super) aux_ind: NameId,
    pub(super) aux_rec: NameId,
    pub(super) user_rec: NameId,
    pub(super) container_app: ExprId,
    pub(super) ctors: Vec<(NameId, NameId)>,
}

#[derive(Clone)]
pub(super) struct AuxNameSlot {
    pub(super) aux_ind: NameId,
    pub(super) aux_rec: NameId,
    pub(super) user_rec: NameId,
    pub(super) ctor_names: Vec<NameId>,
}

pub(super) fn auxiliary_slots(
    names: &mut NameBank,
    d: &DeferredInductive,
    is_declared: impl Fn(NameId) -> bool,
) -> Vec<AuxNameSlot> {
    let mut reserved: FlatSet<_> = d.rec_names_pre.iter().copied().collect();
    let mut probe = 0;
    (0..d.types[0].num_nested)
        .map(|i| {
            let user_rec = intern_name_str(names, d.types[0].name, &format!("rec_{}", i + 1));
            loop {
                probe += 1;
                let aux_ind = intern_name_str(names, d.types[0].name, &format!("_nested_{probe}"));
                let aux_rec = intern_name_str(names, aux_ind, "rec");
                let ctor_names: Vec<_> = (0..32)
                    .map(|j| intern_name_str(names, aux_ind, &format!("ctor_{j}")))
                    .collect();
                let all_names: Vec<_> = [aux_ind, aux_rec]
                    .into_iter()
                    .chain(ctor_names.iter().copied())
                    .collect();
                if all_names
                    .iter()
                    .any(|&n| is_declared(n) || reserved.contains(&n))
                {
                    continue;
                }
                for n in all_names {
                    reserved.insert(n);
                }
                break AuxNameSlot {
                    aux_ind,
                    aux_rec,
                    user_rec,
                    ctor_names,
                };
            }
        })
        .collect()
}

fn map_children(
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    mut visit: impl FnMut(&mut TypeChecker<'_>, ExprId) -> Check<ExprId>,
) -> Check<ExprId> {
    Ok(match tc.exprs.kind(e) {
        ExprKind::App(f, a) => {
            let f = visit(tc, f)?;
            let a = visit(tc, a)?;
            tc.exprs.mk_app(f, a)
        }
        ExprKind::Pi(n, bi, d, b) | ExprKind::Lam(n, bi, d, b) => {
            let d = visit(tc, d)?;
            let b = visit(tc, b)?;
            if matches!(tc.exprs.kind(e), ExprKind::Pi(..)) {
                tc.exprs.mk_pi(n, bi, d, b)
            } else {
                tc.exprs.mk_lam(n, bi, d, b)
            }
        }
        ExprKind::Let(n, d, v, b) => {
            let d = visit(tc, d)?;
            let v = visit(tc, v)?;
            let b = visit(tc, b)?;
            tc.exprs.mk_let(n, d, v, b)
        }
        ExprKind::Proj(n, i, s) => {
            let s = visit(tc, s)?;
            tc.exprs.mk_proj(n, i, s)
        }
        _ => e,
    })
}
pub(super) fn strip_gadgets_rec(
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    memo: &mut FlatMap<ExprId, ExprId>,
) -> Check<ExprId> {
    if let Some(&r) = memo.get(&e) {
        return Ok(r);
    }
    let (head, args) = unfold(&tc.exprs, e);
    let gadget = matches!(head, ExprKind::Const(n, _) if ((n == tc.env.wk.out_param || n == tc.env.wk.semi_out_param) && args.len() == 1) || ((n == tc.env.wk.opt_param || n == tc.env.wk.auto_param) && args.len() == 2));
    let r = if gadget {
        strip_gadgets_rec(tc, args[0], memo)?
    } else {
        map_children(tc, e, |tc, e| strip_gadgets_rec(tc, e, memo))?
    };
    memo.insert(e, r);
    Ok(r)
}
pub(super) fn match_ind_app(
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    exp_types: &[RawIndType],
    all_names: &[NameId],
    ind_us: &[LevelId],
    params: &[LocalVar],
) -> Option<(usize, Vec<ExprId>)> {
    let (head, args) = unfold(&tc.exprs, e);
    let ExprKind::Const(cname, sl) = head else {
        return None;
    };
    let owner = exp_types.iter().position(|t| t.name == cname)?;
    let us = tc.exprs.level_slice(sl);
    if us != ind_us {
        return None;
    }
    let np = params.len();
    let ni = exp_types[owner].num_indices as usize;
    if args.len() != np + ni {
        return None;
    }
    for i in 0..np {
        if args[i] != params[i].expr {
            return None;
        }
    }
    let indices = args[np..].to_vec();
    if indices
        .iter()
        .any(|&idx| expr_mentions_any_const(tc, idx, all_names))
    {
        return None;
    }
    Some((owner, indices))
}

pub(super) type RecFieldInfo = (Vec<LocalVar>, usize, Vec<ExprId>);
pub(super) fn analyze_rec_field(
    tc: &mut TypeChecker<'_>,
    ty: ExprId,
    types: &[RawIndType],
    all: &[NameId],
    us: &[LevelId],
    params: &[LocalVar],
    safety: Safety,
) -> Check<Option<RecFieldInfo>> {
    if !expr_mentions_any_const(tc, ty, all) {
        return Ok(None);
    }
    let mut cur = ty;
    let mut xs = Vec::new();
    loop {
        let w = tc.whnf(cur)?;
        if let ExprKind::Pi(..) = tc.exprs.kind(w) {
            let (dom, body) = pi(tc, w)?;
            let v = push_var(tc, dom);
            let rest = tc.exprs.instantiate1(body, v.expr);
            require(
                safety == Safety::Unsafe || !expr_mentions_any_const(tc, v.ty, all),
                "non-positive occurrence of inductive type in constructor field domain",
            )?;
            xs.push(v);
            cur = rest;
        } else {
            let matched = match_ind_app(tc, w, types, all, us, params);
            require(
                safety == Safety::Unsafe
                    || matched.is_some()
                    || !expr_mentions_any_const(tc, w, all),
                "invalid non-strictly-positive recursive occurrence of inductive type",
            )?;
            return Ok(matched.map(|(owner, idxs)| (xs, owner, idxs)));
        }
    }
}

pub(super) struct Expansion<'a> {
    pub(super) types: Vec<RawIndType>,
    pub(super) ctors: Vec<RawCtor>,
    pub(super) aux: Vec<NestedAux>,
    pub(super) slots: &'a [AuxNameSlot],
    pub(super) lparams: &'a [NameId],
    pub(super) next_slot: usize,
}
impl Expansion<'_> {
    pub(super) fn constructor(
        &mut self,
        tc: &mut TypeChecker<'_>,
        params: &[LocalVar],
        ty: ExprId,
    ) -> Check<ExprId> {
        tc.ensure_type_sort(ty)?;
        let np = self.types[0].num_params as usize;
        let (_, body) = open_binders(tc, ty, params, np)?;
        let all: Vec<_> = self.types.iter().map(|t| t.name).collect();
        let us = universes(tc, self.lparams);
        let rewritten = self.rewrite(tc, body, params, &all, &us)?;
        if rewritten == body {
            Ok(ty)
        } else {
            Ok(close_binders(tc, params, rewritten, true))
        }
    }
    fn rewrite(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: ExprId,
        p_vars: &[LocalVar],
        active_inds: &[NameId],
        u_level_args: &[LevelId],
    ) -> Check<ExprId> {
        if !expr_mentions_any_const(tc, e, active_inds) {
            return Ok(e);
        }
        let (head, args) = unfold(&tc.exprs, e);
        if let ExprKind::Const(cname, sl) = head
            && !active_inds.contains(&cname)
            && let Some(c_info) = tc.lookup_const(cname)
            && let DeclKind::Inductive {
                num_params: c_np,
                ref all,
                ..
            } = c_info.kind
        {
            let cnp = c_np as usize;
            if args.len() >= cnp {
                let c_params = &args[..cnp];
                if c_params
                    .iter()
                    .any(|&a| expr_mentions_any_const(tc, a, active_inds))
                {
                    require(
                        c_params.iter().all(|&a| tc.exprs.loose_bvar_range(a) == 0),
                        "nested inductive parameter depends on constructor-local binder",
                    )?;
                    let mut fvs = FlatSet::new();
                    for &a in c_params {
                        collect_fvars(tc, a, &mut fvs);
                    }
                    require(
                        fvs.iter().all(|&fv| p_vars.iter().any(|p| p.fvar == fv)),
                        "nested inductive parameter depends on constructor-local binder",
                    )?;

                    let c_us: Vec<LevelId> = tc.exprs.level_slice(sl).to_vec();
                    let container_head = tc.mk_const(cname, &c_us);
                    let container_app = tc.exprs.mk_app_many(container_head, c_params);
                    let fvars: Vec<_> = p_vars.iter().map(|p| p.fvar).collect();
                    let container_app = tc.exprs.abstract_fvars(container_app, &fvars);

                    let aux_ind = if let Some(existing) = self
                        .aux
                        .iter()
                        .find(|a| tc.exprs.struct_eq(a.container_app, container_app))
                    {
                        existing.aux_ind
                    } else {
                        let family_members = all.clone();
                        let mut matched_aux = None;
                        for member in family_members {
                            let m_info = tc
                                .lookup_const(member)
                                .cloned()
                                .ok_or_else(|| err("missing nested container member"))?;
                            let DeclKind::Inductive {
                                num_indices: m_ni,
                                ctors: m_ctors,
                                ..
                            } = m_info.kind
                            else {
                                return Err(err("invalid nested container member"));
                            };
                            require(
                                m_info.level_params.len() == c_us.len(),
                                "nested container universe mismatch",
                            )?;
                            require(
                                self.next_slot < self.slots.len() && m_ctors.len() <= 32,
                                "nested inductive exceeds declared numNested budget",
                            )?;
                            let slot = self.slots[self.next_slot].clone();
                            self.next_slot += 1;

                            let m_ty_sub =
                                tc.subst_expr_levels(m_info.ty, &m_info.level_params, &c_us);
                            let m_ty_spec = instantiate_pi_params(tc, m_ty_sub, c_params)?;
                            let aux_ty = close_binders(tc, p_vars, m_ty_spec, true);

                            let mut aux_ctor_names = Vec::with_capacity(m_ctors.len());
                            let mut paired_ctors = Vec::with_capacity(m_ctors.len());
                            for (ci, &orig_cname) in m_ctors.iter().enumerate() {
                                let oc_info = tc
                                    .lookup_const(orig_cname)
                                    .cloned()
                                    .ok_or_else(|| err("missing nested container constructor"))?;
                                let DeclKind::Constructor {
                                    num_fields: oc_nf, ..
                                } = oc_info.kind
                                else {
                                    return Err(err("invalid nested container constructor"));
                                };
                                let cty_sub =
                                    tc.subst_expr_levels(oc_info.ty, &oc_info.level_params, &c_us);
                                let cty_spec = instantiate_pi_params(tc, cty_sub, c_params)?;
                                let aux_cty = close_binders(tc, p_vars, cty_spec, true);
                                let aux_cname = slot.ctor_names[ci];
                                self.ctors.push(RawCtor {
                                    name: aux_cname,
                                    level_params: self.lparams.to_vec(),
                                    ty: aux_cty,
                                    induct: slot.aux_ind,
                                    cidx: ci as u32,
                                    num_params: p_vars.len() as u32,
                                    num_fields: oc_nf,
                                    ..RawCtor::default()
                                });
                                aux_ctor_names.push(aux_cname);
                                paired_ctors.push((aux_cname, orig_cname));
                            }

                            self.types.push(RawIndType {
                                name: slot.aux_ind,
                                level_params: self.lparams.to_vec(),
                                ty: aux_ty,
                                num_params: p_vars.len() as u32,
                                num_indices: m_ni,
                                ctors: aux_ctor_names,
                                ..RawIndType::default()
                            });

                            let member_head = tc.mk_const(member, &c_us);
                            let member_app = tc.exprs.mk_app_many(member_head, c_params);
                            let member_app = tc.exprs.abstract_fvars(member_app, &fvars);
                            self.aux.push(NestedAux {
                                aux_ind: slot.aux_ind,
                                aux_rec: slot.aux_rec,
                                user_rec: slot.user_rec,
                                container_app: member_app,
                                ctors: paired_ctors,
                            });
                            if member == cname {
                                matched_aux = Some(slot.aux_ind);
                            }
                        }
                        matched_aux.ok_or_else(|| {
                            err("nested container absent from its own mutual family")
                        })?
                    };

                    let rewritten_rest = args[cnp..]
                        .iter()
                        .map(|&arg| self.rewrite(tc, arg, p_vars, active_inds, u_level_args))
                        .collect::<Result<Vec<_>, _>>()?;
                    let aux_c = tc.mk_const(aux_ind, u_level_args);
                    let mut repl = app_vars(tc, aux_c, p_vars);
                    repl = tc.exprs.mk_app_many(repl, &rewritten_rest);
                    return Ok(repl);
                }
            }
        }

        map_children(tc, e, |tc, e| {
            self.rewrite(tc, e, p_vars, active_inds, u_level_args)
        })
    }
}
pub(super) fn restore_nested_rec(
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    exp: &Expansion<'_>,
    memo: &mut FlatMap<ExprId, ExprId>,
) -> Check<ExprId> {
    let can_memo = tc.exprs.loose_bvar_range(e) == 0;
    if can_memo && let Some(&cached) = memo.get(&e) {
        return Ok(cached);
    }
    let (head, args) = unfold(&tc.exprs, e);
    let matched = if let ExprKind::Const(name, levels) = head {
        exp.aux.iter().find_map(|aux| {
            let ctor = aux
                .ctors
                .iter()
                .find(|&&(n, _)| n == name)
                .map(|&(_, original)| original);
            (name == aux.aux_rec || name == aux.aux_ind || ctor.is_some())
                .then_some((aux, name, levels, ctor))
        })
    } else {
        None
    };
    let result = if let Some((aux, name, levels, ctor)) = matched {
        let np = exp.types[0].num_params as usize;
        require(
            name == aux.aux_rec || args.len() >= np,
            "unsaturated nested auxiliary application during restoration",
        )?;
        let us = tc.exprs.level_slice(levels).to_vec();
        let args = args
            .into_iter()
            .map(|arg| restore_nested_rec(tc, arg, exp, memo))
            .collect::<Check<Vec<_>>>()?;
        let (base, tail) = if name == aux.aux_rec {
            (tc.mk_const(aux.user_rec, &us), &args[..])
        } else {
            let app = tc.subst_expr_levels(aux.container_app, exp.lparams, &us);
            // Instantiate the abstracted parameters simultaneously to prevent capture.
            let app = tc.exprs.instantiate_rev(app, &args[..np]);
            let base = if let Some(original) = ctor {
                let (ExprKind::Const(_, levels), params) = unfold(&tc.exprs, app) else {
                    return Err(err("invalid nested container restoration"));
                };
                let us = tc.exprs.level_slice(levels).to_vec();
                let head = tc.mk_const(original, &us);
                tc.exprs.mk_app_many(head, &params)
            } else {
                app
            };
            (base, &args[np..])
        };
        tc.exprs.mk_app_many(base, tail)
    } else {
        map_children(tc, e, |tc, e| restore_nested_rec(tc, e, exp, memo))?
    };
    if can_memo {
        memo.insert(e, result);
    }
    Ok(result)
}
