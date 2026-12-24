// SPDX-License-Identifier: BSD-2-Clause

//! Olean ingest implementation.

use crate::io::olean::*;

pub(crate) fn validate_header_names(
    env: &Environment,
    name: NameId,
    lparams: &[NameId],
) -> Result<String, KernelError> {
    if name == ANON_NAME {
        return Err(kerr("anonymous declaration name in .olean"));
    }
    let dname = format_name(&env.names, name);
    if env.contains(name) {
        return Err(KernelError::new(Some(dname), "duplicate declaration name"));
    }
    if lparams.contains(&ANON_NAME) || has_dup_names(lparams) {
        return Err(KernelError::new(
            Some(dname),
            "invalid or duplicate universe parameter names",
        ));
    }
    Ok(dname)
}

#[allow(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "cohesive per-module topological grouping and header admission"
)]
pub(crate) fn ingest_olean_module(
    label: &str,
    mod_idx: u32,
    arch: &OleanArchive<'_>,
    keep: Option<&HashSet<NameId>>,
    env: &mut Environment,
    wf_cache: &mut WfCache,
    decl_count: &mut usize,
    deferred: &mut Vec<OleanDeferred>,
) -> Result<(), KernelError> {
    let n_consts = arch.constants_len().map_err(|e| ser_err(label, e))?;
    if n_consts == 0 {
        return Ok(());
    }
    let cap = keep.map_or(n_consts, |k| k.len().clamp(1, n_consts));
    let mut caches = ModuleDecodeCaches {
        names: FlatMap::with_capacity(cap * 2),
        levels: FlatMap::with_capacity(256),
        exprs: FlatMap::with_capacity(cap * 4),
    };
    let mut raw_entries = Vec::with_capacity(cap);
    let mut units: Vec<ModuleUnit> = Vec::with_capacity(cap);
    let mut ind_leader: FlatMap<NameId, u32> = FlatMap::new();
    let mut const_to_unit: FlatMap<NameId, u32> = FlatMap::with_capacity(cap);

    {
        let mut local_seen: HashSet<NameId> = HashSet::with_capacity(n_consts);
        let mut ctx = ModBackend {
            label,
            arch,
            env,
            caches: &mut caches,
        };
        for i in 0..n_consts {
            let entry = arch.constant_at(i).map_err(|e| ser_err(label, e))?;
            let cname = ctx.name(entry.name_ptr)?;
            if !local_seen.insert(cname) {
                return Err(KernelError::new(
                    Some(format_name(&ctx.env.names, cname)),
                    "duplicate declaration name",
                ));
            }
            if let Some(ks) = keep
                && !ks.contains(&cname)
            {
                continue;
            }
            if ctx.env.contains(cname) {
                match entry.kind {
                    OleanConstKind::Theorem { .. } => {
                        let lparams = ctx.name_list(entry.level_params_list_ptr)?;
                        let ty = ctx.expr(entry.type_ptr)?;
                        let ok = ctx.env.get(cname).is_some_and(|ex| {
                            ex.safety == Safety::Safe
                                && matches!(ex.kind, DeclKind::Theorem)
                                && ex.level_params == lparams
                                && ex.ty == ty
                        });
                        if ok {
                            continue;
                        }
                        return Err(KernelError::new(
                            Some(format_name(&ctx.env.names, cname)),
                            "conflicting cross-module declaration",
                        ));
                    }
                    OleanConstKind::Def {
                        value_ptr,
                        hints,
                        safety: OleanSafety::Safe,
                        ..
                    } => {
                        let lparams = ctx.name_list(entry.level_params_list_ptr)?;
                        let ty = ctx.expr(entry.type_ptr)?;
                        let val = ctx.expr(value_ptr)?;
                        let ok = ctx.env.get(cname).is_some_and(|ex| {
                            ex.safety == Safety::Safe
                                && ex.level_params == lparams
                                && ex.ty == ty
                                && match (&ex.kind, hints) {
                                    (
                                        DeclKind::Def {
                                            value: Some(ev),
                                            reducibility: Reducibility::Abbrev,
                                        },
                                        OleanHints::Abbrev,
                                    ) => *ev == val,
                                    (
                                        DeclKind::Def {
                                            value: Some(ev),
                                            reducibility: Reducibility::Opaque,
                                        },
                                        OleanHints::Opaque,
                                    ) => *ev == val,
                                    (
                                        DeclKind::Def {
                                            value: Some(ev),
                                            reducibility: Reducibility::Regular(eh),
                                        },
                                        OleanHints::Regular(h),
                                    ) => *ev == val && *eh == h,
                                    _ => false,
                                }
                        });
                        if ok {
                            continue;
                        }
                        return Err(KernelError::new(
                            Some(format_name(&ctx.env.names, cname)),
                            "conflicting cross-module declaration",
                        ));
                    }
                    _ => {
                        return Err(KernelError::new(
                            Some(format_name(&ctx.env.names, cname)),
                            "duplicate declaration name",
                        ));
                    }
                }
            }
            if let OleanConstKind::Inductive { all_list_ptr, .. } = entry.kind {
                let all = ctx.name_list(all_list_ptr)?;
                if all.is_empty() {
                    return Err(KernelError::new(
                        Some(format_name(&ctx.env.names, cname)),
                        "empty `all` list on .olean inductive",
                    ));
                }
                let leader = all[0];
                let uid = if let Some(&ex) = ind_leader.get(&leader) {
                    ex
                } else {
                    let id = units.len() as u32;
                    for &m in &all {
                        ind_leader.insert(m, id);
                        const_to_unit.insert(m, id);
                    }
                    units.push(ModuleUnit::InductiveBlock {
                        leader,
                        expected_all: all,
                        inds: Vec::new(),
                        ctors: Vec::new(),
                        recs: Vec::new(),
                    });
                    id
                };
                if let ModuleUnit::InductiveBlock { inds, .. } = &mut units[uid as usize] {
                    inds.push((cname, entry));
                }
            }
            raw_entries.push((cname, entry));
        }
        for (cname, entry) in raw_entries {
            match entry.kind {
                OleanConstKind::Inductive { .. } => {}
                OleanConstKind::Constructor {
                    induct_name_ptr, ..
                } => {
                    let ind_name = ctx.name(induct_name_ptr)?;
                    let Some(&uid) = ind_leader.get(&ind_name) else {
                        return Err(KernelError::new(
                            Some(format_name(&ctx.env.names, cname)),
                            "orphan constructor in .olean module",
                        ));
                    };
                    const_to_unit.insert(cname, uid);
                    if let ModuleUnit::InductiveBlock { ctors, .. } = &mut units[uid as usize] {
                        ctors.push((cname, entry));
                    }
                }
                OleanConstKind::Recursor { all_list_ptr, .. } => {
                    let all = ctx.name_list(all_list_ptr)?;
                    let Some(&uid) = all.first().and_then(|l| ind_leader.get(l)) else {
                        return Err(KernelError::new(
                            Some(format_name(&ctx.env.names, cname)),
                            "orphan recursor in .olean module",
                        ));
                    };
                    const_to_unit.insert(cname, uid);
                    if let ModuleUnit::InductiveBlock { recs, .. } = &mut units[uid as usize] {
                        recs.push((cname, entry));
                    }
                }
                _ => {
                    let uid = units.len() as u32;
                    const_to_unit.insert(cname, uid);
                    units.push(ModuleUnit::Single { name: cname, entry });
                }
            }
        }
    }

    let mut adj: Vec<Vec<u32>> = vec![Vec::new(); units.len()];
    {
        let mut name_ro = FlatMap::with_capacity(n_consts * 2);
        let mut summaries = FlatMap::with_capacity(n_consts * 4);
        let mut visit_stamp = FlatMap::with_capacity(1024);
        let mut stamp_seq = 0u32;
        for (ui, unit) in units.iter().enumerate() {
            stamp_seq = stamp_seq.wrapping_add(1).max(1);
            let deps = &mut adj[ui];
            let mut scan = |ep: u64| -> Result<(), KernelError> {
                scan_local_deps_expr(
                    label,
                    mod_idx,
                    arch,
                    &env.names,
                    &const_to_unit,
                    &mut name_ro,
                    &mut summaries,
                    &mut visit_stamp,
                    ui as u32,
                    stamp_seq,
                    ep,
                    deps,
                )
            };
            match unit {
                ModuleUnit::Single { entry, .. } => {
                    scan(entry.type_ptr)?;
                    if let OleanConstKind::Def { value_ptr, .. }
                    | OleanConstKind::Theorem { value_ptr, .. }
                    | OleanConstKind::Opaque { value_ptr, .. } = entry.kind
                    {
                        scan(value_ptr)?;
                    }
                }
                ModuleUnit::InductiveBlock {
                    inds, ctors, recs, ..
                } => {
                    for &(_, e) in inds {
                        scan(e.type_ptr)?;
                    }
                    for &(_, e) in ctors {
                        scan(e.type_ptr)?;
                    }
                    for &(_, e) in recs {
                        scan(e.type_ptr)?;
                        if let OleanConstKind::Recursor { rules_list_ptr, .. } = e.kind {
                            let mut rps = Vec::new();
                            arch.for_each_list(rules_list_ptr, |rp| {
                                rps.push(rp);
                                Ok(())
                            })
                            .map_err(|err| ser_err(label, err))?;
                            for rp in rps {
                                scan(
                                    arch.read_rec_rule(rp)
                                        .map_err(|err| ser_err(label, err))?
                                        .rhs_expr_ptr,
                                )?;
                            }
                        }
                    }
                }
            }
        }
    }

    for comp in tarjan_scc(&adj) {
        if comp.len() > 1 {
            let pre_ceiling = env.len() as u32;
            let mut scc_names = Vec::with_capacity(comp.len());
            let mut pending = Vec::with_capacity(comp.len());
            for &ui in &comp {
                let ModuleUnit::Single { name, entry } = &units[ui] else {
                    return Err(kerr(format!("cyclic inductive dependency in `{label}`")));
                };
                let (value_ptr, is_def, safety) = match entry.kind {
                    OleanConstKind::Def {
                        value_ptr,
                        safety: OleanSafety::Unsafe,
                        ..
                    } => (value_ptr, true, Safety::Unsafe),
                    OleanConstKind::Def {
                        value_ptr,
                        safety: OleanSafety::Partial,
                        ..
                    } => (value_ptr, true, Safety::Partial),
                    OleanConstKind::Opaque {
                        value_ptr,
                        is_unsafe: true,
                        ..
                    } => (value_ptr, false, Safety::Unsafe),
                    _ => {
                        return Err(KernelError::new(
                            Some(format_name(&env.names, *name)),
                            "cyclic dependency among safe declarations",
                        ));
                    }
                };
                let (lparams, ty) = {
                    let mut ctx = ModBackend {
                        label,
                        arch,
                        env,
                        caches: &mut caches,
                    };
                    (
                        ctx.name_list(entry.level_params_list_ptr)?,
                        ctx.expr(entry.type_ptr)?,
                    )
                };
                let dname = validate_header_names(env, *name, &lparams)?;
                scc_names.push(*name);
                pending.push((*name, dname, lparams, ty, value_ptr, is_def, safety));
            }
            for &(name, ref dname, ref lparams, ty, _, is_def, safety) in &pending {
                env.check_expr_wf_monotonic(ty, lparams, safety, pre_ceiling, &[], wf_cache)
                    .map_err(|e| KernelError::new(Some(dname.clone()), e.message))?;
                let kind = if is_def {
                    DeclKind::Def {
                        value: None,
                        reducibility: Reducibility::Opaque,
                    }
                } else {
                    DeclKind::Opaque
                };
                env.insert(ConstantInfo {
                    name,
                    level_params: lparams.clone(),
                    ty,
                    safety,
                    order_id: 0,
                    kind,
                })?;
            }
            let post_ceiling = env.len() as u32;
            for (name, _, lparams, ty, value_ptr, _, safety) in pending {
                *decl_count += 1;
                deferred.push(OleanDeferred {
                    decl_index: *decl_count,
                    mod_idx,
                    wf_ceiling: pre_ceiling,
                    tc_ceiling: post_ceiling,
                    name,
                    ty,
                    payload: DeferredValue::Lazy {
                        mod_idx,
                        value_ptr,
                        level_params: lparams,
                        safety,
                        allowed_self: scc_names.clone(),
                    },
                    require_prop_ty: false,
                });
            }
            continue;
        }

        match &units[comp[0]] {
            ModuleUnit::InductiveBlock {
                leader,
                expected_all,
                inds,
                ctors,
                recs,
            } => {
                if inds.len() != expected_all.len() {
                    return Err(KernelError::new(
                        Some(format_name(&env.names, *leader)),
                        "incomplete mutual inductive family in .olean",
                    ));
                }
                let mut sorted_inds = inds.clone();
                tessera_order::sort_by_key(&mut sorted_inds, |(n, _)| {
                    expected_all
                        .iter()
                        .position(|&x| x == *n)
                        .unwrap_or(usize::MAX)
                });
                let (mut raw_types, mut raw_ctors, mut raw_recs) = (
                    Vec::with_capacity(sorted_inds.len()),
                    Vec::with_capacity(ctors.len()),
                    Vec::with_capacity(recs.len()),
                );
                {
                    let mut ctx = ModBackend {
                        label,
                        arch,
                        env,
                        caches: &mut caches,
                    };
                    for (iname, ientry) in sorted_inds {
                        let OleanConstKind::Inductive {
                            num_params,
                            num_indices,
                            all_list_ptr,
                            ctors_list_ptr,
                            num_nested,
                            is_rec,
                            is_unsafe,
                            is_reflexive,
                        } = ientry.kind
                        else {
                            unreachable!()
                        };
                        raw_types.push(RawIndType {
                            name: iname,
                            level_params: ctx.name_list(ientry.level_params_list_ptr)?,
                            ty: ctx.expr(ientry.type_ptr)?,
                            num_params,
                            num_indices,
                            all: ctx.name_list(all_list_ptr)?,
                            ctors: ctx.name_list(ctors_list_ptr)?,
                            num_nested,
                            is_rec,
                            is_reflexive,
                            unsafe_decl: is_unsafe,
                        });
                    }
                    for &(cname, centry) in ctors {
                        let OleanConstKind::Constructor {
                            induct_name_ptr,
                            cidx,
                            num_params,
                            num_fields,
                            is_unsafe,
                        } = centry.kind
                        else {
                            unreachable!()
                        };
                        raw_ctors.push(RawCtor {
                            name: cname,
                            level_params: ctx.name_list(centry.level_params_list_ptr)?,
                            ty: ctx.expr(centry.type_ptr)?,
                            induct: ctx.name(induct_name_ptr)?,
                            cidx,
                            num_params,
                            num_fields,
                            unsafe_decl: is_unsafe,
                        });
                    }
                    for &(rname, rentry) in recs {
                        let OleanConstKind::Recursor {
                            all_list_ptr,
                            num_params,
                            num_indices,
                            num_motives,
                            num_minors,
                            rules_list_ptr,
                            k,
                            is_unsafe,
                        } = rentry.kind
                        else {
                            unreachable!()
                        };
                        let (lparams, all, ty) = (
                            ctx.name_list(rentry.level_params_list_ptr)?,
                            ctx.name_list(all_list_ptr)?,
                            ctx.expr(rentry.type_ptr)?,
                        );
                        let mut rps = Vec::new();
                        arch.for_each_list(rules_list_ptr, |rp| {
                            rps.push(rp);
                            Ok(())
                        })
                        .map_err(|e| ser_err(label, e))?;
                        let mut rules = Vec::with_capacity(rps.len());
                        for rp in rps {
                            let rr = arch.read_rec_rule(rp).map_err(|e| ser_err(label, e))?;
                            rules.push(RecRule {
                                ctor: ctx.name(rr.ctor_name_ptr)?,
                                nfields: rr.nfields,
                                rhs: ctx.expr(rr.rhs_expr_ptr)?,
                            });
                        }
                        raw_recs.push(RawRec {
                            name: rname,
                            level_params: lparams,
                            ty,
                            all,
                            num_params,
                            num_indices,
                            num_motives,
                            num_minors,
                            rules,
                            k,
                            unsafe_decl: is_unsafe,
                        });
                    }
                }
                check_and_add_inductive(env, raw_types, raw_ctors, raw_recs)?;
                *decl_count += 1;
            }
            ModuleUnit::Single { name, entry } => {
                let cname = *name;
                let (lparams, ty) = {
                    let mut ctx = ModBackend {
                        label,
                        arch,
                        env,
                        caches: &mut caches,
                    };
                    (
                        ctx.name_list(entry.level_params_list_ptr)?,
                        ctx.expr(entry.type_ptr)?,
                    )
                };
                let dname = validate_header_names(env, cname, &lparams)?;
                match entry.kind {
                    OleanConstKind::Axiom { is_unsafe: uflag } => {
                        let safety = if uflag { Safety::Unsafe } else { Safety::Safe };
                        env.check_expr_wf_monotonic(ty, &lparams, safety, u32::MAX, &[], wf_cache)
                            .map_err(|e| KernelError::new(Some(dname.clone()), e.message))?;
                        let pre_ceiling = env.len() as u32;
                        env.insert(ConstantInfo {
                            name: cname,
                            level_params: lparams,
                            ty,
                            safety,
                            order_id: 0,
                            kind: DeclKind::Axiom,
                        })?;
                        env.with_transient_tc(|tc| {
                            tc.prepare_for_decl(pre_ceiling);
                            tc.ensure_type_sort(ty).map(|_| ())
                        })
                        .map_err(|e| KernelError::new(Some(dname), e.message))?;
                        *decl_count += 1;
                    }
                    OleanConstKind::Quot { kind } => {
                        let ks = match kind {
                            OleanQuotKind::Type => "type",
                            OleanQuotKind::Ctor => "ctor",
                            OleanQuotKind::Lift => "lift",
                            OleanQuotKind::Ind => "ind",
                        };
                        check_and_add_quot(env, cname, lparams, ty, ks)?;
                        *decl_count += 1;
                    }
                    OleanConstKind::Theorem { value_ptr, .. } => {
                        env.check_expr_wf_monotonic(
                            ty,
                            &lparams,
                            Safety::Safe,
                            u32::MAX,
                            &[],
                            wf_cache,
                        )
                        .map_err(|e| KernelError::new(Some(dname), e.message))?;
                        let pre_ceiling = env.len() as u32;
                        env.insert(ConstantInfo {
                            name: cname,
                            level_params: lparams.clone(),
                            ty,
                            safety: Safety::Safe,
                            order_id: 0,
                            kind: DeclKind::Theorem,
                        })?;
                        *decl_count += 1;
                        deferred.push(OleanDeferred {
                            decl_index: *decl_count,
                            mod_idx,
                            wf_ceiling: pre_ceiling,
                            tc_ceiling: pre_ceiling,
                            name: cname,
                            ty,
                            payload: DeferredValue::Lazy {
                                mod_idx,
                                value_ptr,
                                level_params: lparams,
                                safety: Safety::Safe,
                                allowed_self: Vec::new(),
                            },
                            require_prop_ty: true,
                        });
                    }
                    OleanConstKind::Opaque {
                        value_ptr,
                        is_unsafe: uflag,
                        all_list_ptr,
                    } => {
                        let safety = if uflag { Safety::Unsafe } else { Safety::Safe };
                        let allowed_self = if uflag {
                            let all = ModBackend {
                                label,
                                arch,
                                env,
                                caches: &mut caches,
                            }
                            .name_list(all_list_ptr)?;
                            if all.is_empty() { vec![cname] } else { all }
                        } else {
                            Vec::new()
                        };
                        env.check_expr_wf_monotonic(ty, &lparams, safety, u32::MAX, &[], wf_cache)
                            .map_err(|e| KernelError::new(Some(dname), e.message))?;
                        let pre_ceiling = env.len() as u32;
                        env.insert(ConstantInfo {
                            name: cname,
                            level_params: lparams.clone(),
                            ty,
                            safety,
                            order_id: 0,
                            kind: DeclKind::Opaque,
                        })?;
                        let tc_ceiling = if uflag { env.len() as u32 } else { pre_ceiling };
                        *decl_count += 1;
                        deferred.push(OleanDeferred {
                            decl_index: *decl_count,
                            mod_idx,
                            wf_ceiling: pre_ceiling,
                            tc_ceiling,
                            name: cname,
                            ty,
                            payload: DeferredValue::Lazy {
                                mod_idx,
                                value_ptr,
                                level_params: lparams,
                                safety,
                                allowed_self,
                            },
                            require_prop_ty: false,
                        });
                    }
                    OleanConstKind::Def {
                        value_ptr,
                        hints,
                        safety: osafety,
                        all_list_ptr,
                    } => {
                        let safety = match osafety {
                            OleanSafety::Safe => Safety::Safe,
                            OleanSafety::Partial => Safety::Partial,
                            OleanSafety::Unsafe => Safety::Unsafe,
                        };
                        let reducibility = match hints {
                            OleanHints::Abbrev => Reducibility::Abbrev,
                            OleanHints::Regular(h) => Reducibility::Regular(h),
                            OleanHints::Opaque => Reducibility::Opaque,
                        };
                        env.check_expr_wf_monotonic(ty, &lparams, safety, u32::MAX, &[], wf_cache)
                            .map_err(|e| KernelError::new(Some(dname.clone()), e.message))?;
                        let pre_ceiling = env.len() as u32;
                        if safety == Safety::Safe {
                            let val = ModBackend {
                                label,
                                arch,
                                env,
                                caches: &mut caches,
                            }
                            .expr(value_ptr)?;
                            env.insert(ConstantInfo {
                                name: cname,
                                level_params: lparams.clone(),
                                ty,
                                safety,
                                order_id: 0,
                                kind: DeclKind::Def {
                                    value: Some(val),
                                    reducibility,
                                },
                            })?;
                            env.check_expr_wf_monotonic(
                                val,
                                &lparams,
                                Safety::Safe,
                                pre_ceiling,
                                &[],
                                wf_cache,
                            )
                            .map_err(|e| KernelError::new(Some(dname), e.message))?;
                            *decl_count += 1;
                            deferred.push(OleanDeferred {
                                decl_index: *decl_count,
                                mod_idx,
                                wf_ceiling: pre_ceiling,
                                tc_ceiling: pre_ceiling,
                                name: cname,
                                ty,
                                payload: DeferredValue::Eager(val),
                                require_prop_ty: false,
                            });
                        } else {
                            let all = ModBackend {
                                label,
                                arch,
                                env,
                                caches: &mut caches,
                            }
                            .name_list(all_list_ptr)?;
                            let allowed_self = if all.is_empty() { vec![cname] } else { all };
                            env.insert(ConstantInfo {
                                name: cname,
                                level_params: lparams.clone(),
                                ty,
                                safety,
                                order_id: 0,
                                kind: DeclKind::Def {
                                    value: None,
                                    reducibility: Reducibility::Opaque,
                                },
                            })?;
                            let tc_ceiling = env.len() as u32;
                            *decl_count += 1;
                            deferred.push(OleanDeferred {
                                decl_index: *decl_count,
                                mod_idx,
                                wf_ceiling: pre_ceiling,
                                tc_ceiling,
                                name: cname,
                                ty,
                                payload: DeferredValue::Lazy {
                                    mod_idx,
                                    value_ptr,
                                    level_params: lparams,
                                    safety,
                                    allowed_self,
                                },
                                require_prop_ty: false,
                            });
                        }
                    }
                    OleanConstKind::Inductive { .. }
                    | OleanConstKind::Constructor { .. }
                    | OleanConstKind::Recursor { .. } => unreachable!(),
                }
            }
        }
    }
    Ok(())
}
