// SPDX-License-Identifier: BSD-2-Clause

//! Import deferred implementation.

use crate::io::import::*;

pub(crate) fn decl_namespace(env: &Environment, name: NameId) -> NameId {
    match name_view(&env.names, name) {
        NameView::Anon => 0,
        NameView::Str(p, _) | NameView::Num(p, _) => p,
    }
}

pub(crate) fn decl_kind_tag(env: &Environment, d: &DeferredBody) -> &'static str {
    match d.task {
        DeferredTask::Axiom { .. } => "axm",
        DeferredTask::Inductive(_) | DeferredTask::Done => "ind",
        DeferredTask::Body {
            require_prop_ty: true,
            ..
        } => "thm",
        DeferredTask::Body {
            require_prop_ty: false,
            ..
        } => match env.get(d.name).map(|c| &c.kind) {
            Some(DeclKind::Opaque) => "opaq",
            _ => "def",
        },
    }
}

pub(crate) fn resolve_worker_count(jobs: usize) -> usize {
    if jobs == 0 {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    } else {
        jobs
    }
}

#[derive(Default)]
pub(crate) struct ParallelRunStats {
    pub(crate) cpu_ms: f64,
    pub(crate) worker_min_ms: f64,
    pub(crate) worker_max_ms: f64,
    pub(crate) workers_used: usize,
    pub(crate) counters: TcCounters,
    pub(crate) hotspots: Vec<DeclHotspot>,
    pub(crate) namespaces: Vec<NamespaceHotspot>,
}

pub(crate) struct RawDeclTiming {
    pub(crate) decl_idx: usize,
    pub(crate) ns_id: NameId,
    pub(crate) elapsed_us: u64,
    pub(crate) steps: u64,
    pub(crate) def_eqs: u64,
}

pub(crate) fn finalize_profile_timings(
    env: &Environment,
    deferred: &[DeferredBody],
    mut raw: Vec<RawDeclTiming>,
    top_k: usize,
) -> (Vec<DeclHotspot>, Vec<NamespaceHotspot>) {
    let mut ns_acc: FlatMap<NameId, (u64, usize)> = FlatMap::with_capacity(256);
    for item in &raw {
        let entry = ns_acc.get_mut(&item.ns_id);
        if let Some(slot) = entry {
            slot.0 += item.elapsed_us;
            slot.1 += 1;
        } else {
            ns_acc.insert(item.ns_id, (item.elapsed_us, 1));
        }
    }
    tessera_order::sort_by_key(&mut raw, |r| core::cmp::Reverse(r.elapsed_us));
    let hotspots: Vec<DeclHotspot> = raw
        .into_iter()
        .take(top_k)
        .map(|r| {
            let d = &deferred[r.decl_idx];
            let ns_str = if r.ns_id == 0 {
                "<root>".to_owned()
            } else {
                format_name(&env.names, r.ns_id)
            };
            DeclHotspot {
                name: format_name(&env.names, d.name),
                namespace: ns_str,
                kind: decl_kind_tag(env, d),
                elapsed_us: r.elapsed_us,
                reduction_steps: r.steps,
                def_eq_calls: r.def_eqs,
            }
        })
        .collect();

    let mut ns_vec: Vec<(NameId, u64, usize)> =
        ns_acc.iter().map(|(&k, &(us, c))| (k, us, c)).collect();
    tessera_order::sort_by_key(&mut ns_vec, |x| core::cmp::Reverse(x.1));
    let namespaces: Vec<NamespaceHotspot> = ns_vec
        .into_iter()
        .take(10)
        .map(|(nid, us, cnt)| NamespaceHotspot {
            namespace: if nid == 0 {
                "<root>".to_owned()
            } else {
                format_name(&env.names, nid)
            },
            total_ms: us as f64 / 1000.0,
            decl_count: cnt,
        })
        .collect();
    (hotspots, namespaces)
}

pub(crate) fn prune_deferred_cone(
    env: &Environment,
    deferred: &mut Vec<DeferredBody>,
    required: &[String],
) {
    let mut seeds = Vec::with_capacity(required.len());
    for req in required {
        let Some(nid) = lookup_policy_name(&env.names, req) else {
            return;
        };
        if env.get(nid).is_none() {
            return;
        }
        seeds.push(nid);
    }
    let n_names = env.names.len();
    let mut owner_decl = vec![u32::MAX; n_names];
    let mut keep_decl = vec![false; deferred.len()];
    let mut ind_names = Vec::new();
    let mut ind_exprs = Vec::new();
    for (idx, d) in deferred.iter().enumerate() {
        match &d.task {
            DeferredTask::Inductive(ind) => {
                ind_names.clear();
                ind_exprs.clear();
                ind.collect_cone_members(&mut ind_names, &mut ind_exprs);
                for &nm in &ind_names {
                    if (nm as usize) < n_names {
                        owner_decl[nm as usize] = idx as u32;
                    }
                }
            }
            DeferredTask::Axiom { .. } => {
                if (d.name as usize) < n_names {
                    owner_decl[d.name as usize] = idx as u32;
                }
                seeds.push(d.name);
            }
            DeferredTask::Body { .. } => {
                if (d.name as usize) < n_names {
                    owner_decl[d.name as usize] = idx as u32;
                }
            }
            DeferredTask::Done => {}
        }
    }

    let mut seen_const = vec![0u64; (n_names + 63) >> 6];
    let mut seen_expr = vec![0u64; (env.exprs.len() + 63) >> 6];
    let mut cstack = Vec::with_capacity(1024);
    let mut estack = Vec::with_capacity(4096);
    let push_c = |nm: NameId, sc: &mut [u64], cs: &mut Vec<NameId>| {
        let i = nm as usize;
        if (i >> 6) < sc.len() {
            let bit = 1u64 << (i & 63);
            if (sc[i >> 6] & bit) == 0 {
                sc[i >> 6] |= bit;
                cs.push(nm);
            }
        }
    };
    let push_e = |eid: ExprId, se: &mut [u64], es: &mut Vec<ExprId>| {
        let i = eid as usize;
        if (i >> 6) < se.len() {
            let bit = 1u64 << (i & 63);
            if (se[i >> 6] & bit) == 0 {
                se[i >> 6] |= bit;
                es.push(eid);
            }
        }
    };

    for nm in seeds {
        push_c(nm, &mut seen_const, &mut cstack);
    }

    while !cstack.is_empty() || !estack.is_empty() {
        while let Some(cname) = cstack.pop() {
            if let Some(&u) = owner_decl.get(cname as usize)
                && u != u32::MAX
                && !keep_decl[u as usize]
            {
                keep_decl[u as usize] = true;
                match &deferred[u as usize].task {
                    DeferredTask::Body { ty, value, .. } => {
                        push_e(*ty, &mut seen_expr, &mut estack);
                        push_e(*value, &mut seen_expr, &mut estack);
                    }
                    DeferredTask::Axiom { ty } => {
                        push_e(*ty, &mut seen_expr, &mut estack);
                    }
                    DeferredTask::Inductive(ind) => {
                        ind_names.clear();
                        ind_exprs.clear();
                        ind.collect_cone_members(&mut ind_names, &mut ind_exprs);
                        for &nm in &ind_names {
                            push_c(nm, &mut seen_const, &mut cstack);
                        }
                        for &ex in &ind_exprs {
                            push_e(ex, &mut seen_expr, &mut estack);
                        }
                    }
                    DeferredTask::Done => {}
                }
            }
            if let Some(info) = env.get(cname) {
                push_e(info.ty, &mut seen_expr, &mut estack);
                match &info.kind {
                    DeclKind::Def { value: Some(v), .. } => {
                        push_e(*v, &mut seen_expr, &mut estack);
                    }
                    DeclKind::Inductive { ctors, all, .. } => {
                        for &t in all {
                            push_c(t, &mut seen_const, &mut cstack);
                            if let Some(rn) = lookup_name_str(&env.names, t, "rec") {
                                push_c(rn, &mut seen_const, &mut cstack);
                            }
                        }
                        for &c in ctors {
                            push_c(c, &mut seen_const, &mut cstack);
                        }
                    }
                    DeclKind::Constructor { induct, .. } => {
                        push_c(*induct, &mut seen_const, &mut cstack);
                    }
                    DeclKind::Recursor { all, rules, .. } => {
                        for &t in all {
                            push_c(t, &mut seen_const, &mut cstack);
                        }
                        for rl in rules {
                            push_c(rl.ctor, &mut seen_const, &mut cstack);
                            push_e(rl.rhs, &mut seen_expr, &mut estack);
                        }
                    }
                    DeclKind::Quot(_) => {
                        for qn in [
                            env.wk.quot,
                            env.wk.quot_mk,
                            env.wk.quot_lift,
                            env.wk.quot_ind,
                        ] {
                            push_c(qn, &mut seen_const, &mut cstack);
                        }
                        if let Some(eq_id) = lookup_name_str(&env.names, 0, "Eq") {
                            push_c(eq_id, &mut seen_const, &mut cstack);
                        }
                    }
                    _ => {}
                }
            }
        }
        while let Some(eid) = estack.pop() {
            let ent = env.exprs.entry(eid);
            match (ent.w0 & 0xF) as u8 {
                crate::syntax::expr::TAG_CONST => push_c(ent.w1, &mut seen_const, &mut cstack),
                crate::syntax::expr::TAG_APP
                | crate::syntax::expr::TAG_LAM
                | crate::syntax::expr::TAG_PI => {
                    push_e(ent.w1, &mut seen_expr, &mut estack);
                    push_e(ent.w2, &mut seen_expr, &mut estack);
                }
                crate::syntax::expr::TAG_LET => {
                    push_e(ent.w1, &mut seen_expr, &mut estack);
                    push_e(ent.w2, &mut seen_expr, &mut estack);
                    push_e(ent.w3, &mut seen_expr, &mut estack);
                }
                crate::syntax::expr::TAG_PROJ => {
                    push_c(ent.w1, &mut seen_const, &mut cstack);
                    push_e(ent.w3, &mut seen_expr, &mut estack);
                }
                crate::syntax::expr::TAG_NAT => push_c(env.wk.nat, &mut seen_const, &mut cstack),
                crate::syntax::expr::TAG_STR => {
                    let w = &env.wk;
                    for nm in [
                        w.nat,
                        w.string_ty,
                        w.string_mk,
                        w.string_of_list,
                        w.char_ty,
                        w.char_of_nat,
                        w.list_ty,
                        w.list_nil,
                        w.list_cons,
                    ] {
                        push_c(nm, &mut seen_const, &mut cstack);
                    }
                }
                _ => {}
            }
        }
    }

    let mut idx = 0usize;
    deferred.retain(|_| {
        let keep = keep_decl[idx];
        idx += 1;
        keep
    });
}

pub(crate) fn reorder_deferred(
    env: &Environment,
    deferred: &mut Vec<DeferredBody>,
    rec: &DepRecorder,
) {
    let m = deferred.len();
    if rec.broken || m < 2 || rec.unit_spans.len() != m || rec.edge_ends.len() != m + 1 {
        return;
    }
    let pin_ceil = env.pin_order_ceiling();
    let mut pin = 0usize;
    for (u, &(_, hi)) in rec.unit_spans.iter().enumerate() {
        if hi <= pin_ceil || deferred[u].order_ceiling < pin_ceil {
            pin = u + 1;
        }
    }
    if pin + 1 >= m {
        return;
    }
    let mut indeg = vec![0u32; m];
    let mut ustart = vec![0u32; m + 1];
    for (u, deg) in indeg.iter_mut().enumerate().take(m).skip(pin) {
        let (s, e) = (rec.edge_ends[u] as usize, rec.edge_ends[u + 1] as usize);
        for &d in &rec.edges[s..e] {
            let du = d as usize;
            if du >= u {
                return;
            }
            if du >= pin {
                *deg += 1;
                ustart[du + 1] += 1;
            }
        }
    }
    for u in 0..m {
        ustart[u + 1] += ustart[u];
    }
    let mut fill = ustart.clone();
    let mut users = vec![0u32; ustart[m] as usize];
    for u in pin..m {
        let (s, e) = (rec.edge_ends[u] as usize, rec.edge_ends[u + 1] as usize);
        for &d in &rec.edges[s..e] {
            let du = d as usize;
            if du >= pin {
                users[fill[du] as usize] = u as u32;
                fill[du] += 1;
            }
        }
    }
    let mut order: Vec<u32> = (0..pin as u32).collect();
    order.reserve(m - pin);
    let mut ready: Vec<u32> = (pin as u32..m as u32)
        .rev()
        .filter(|&u| indeg[u as usize] == 0)
        .collect();
    while let Some(u) = ready.pop() {
        order.push(u);
        let (s, e) = (ustart[u as usize] as usize, ustart[u as usize + 1] as usize);
        for &w in users[s..e].iter().rev() {
            indeg[w as usize] -= 1;
            if indeg[w as usize] == 0 {
                ready.push(w);
            }
        }
    }
    if order.len() != m {
        return;
    }
    let mut old_defs: Vec<Option<DeferredBody>> = deferred.drain(..).map(Some).collect();
    for &u in &order {
        deferred.push(old_defs[u as usize].take().expect("unique unit"));
    }
}

#[cfg(test)]
pub(crate) fn run_deferred_checks_from(
    env: &Environment,
    deferred: &[DeferredBody],
    workers: usize,
    profile: bool,
    top_k: usize,
) -> Result<ParallelRunStats, KernelError> {
    run_deferred_checks_opts(env, deferred, workers, profile, top_k, false)
}

pub(crate) fn run_deferred_checks_opts(
    env: &Environment,
    deferred: &[DeferredBody],
    workers: usize,
    profile: bool,
    top_k: usize,
    leak_workers: bool,
) -> Result<ParallelRunStats, KernelError> {
    if deferred.is_empty() {
        return Ok(ParallelRunStats {
            workers_used: workers,
            ..ParallelRunStats::default()
        });
    }
    let eff_workers = workers.max(1);
    let total_decls = deferred.len();
    let next_idx = AtomicUsize::new(0);
    let earliest_err_idx = AtomicUsize::new(usize::MAX);
    let first_err: Mutex<Option<(usize, KernelError)>> = Mutex::new(None);
    let per_worker_out: Mutex<Vec<(f64, TcCounters, Vec<RawDeclTiming>)>> = Mutex::new(Vec::new());

    let run_one_worker = |ext_stack: bool| {
        let t_worker = Instant::now();
        let mut worker = WorkerTcSession::new(env);
        if ext_stack {
            worker.set_extended_stack();
        }
        let mut ind_worker: Option<WorkerTcSession> = None;
        let mut local_timings = Vec::new();
        let record_err = |didx: usize, ke: KernelError| {
            let mut guard = first_err.lock().expect("error mutex poisoned");
            match &*guard {
                Some((prev_idx, _)) if *prev_idx <= didx => {}
                _ => {
                    *guard = Some((didx, ke));
                    earliest_err_idx.store(didx, Ordering::Relaxed);
                }
            }
        };
        loop {
            let cur = next_idx.load(Ordering::Relaxed);
            if cur >= total_decls {
                break;
            }
            let chunk = ((total_decls - cur) / (4 * eff_workers)).max(1);
            let start = next_idx.fetch_add(chunk, Ordering::Relaxed);
            if start >= total_decls {
                break;
            }
            let end = (start + chunk).min(total_decls);
            let mut pos = start;
            let mut failed = false;
            while pos < end {
                if let DeferredTask::Inductive(ref d_ind) = deferred[pos].task {
                    let d = &deferred[pos];
                    let iw = ind_worker.get_or_insert_with(|| {
                        let mut w = WorkerTcSession::new(env);
                        if ext_stack {
                            w.set_extended_stack();
                        }
                        w
                    });
                    if d.decl_index < earliest_err_idx.load(Ordering::Relaxed) {
                        let snap = profile.then(|| (iw.counters(), Instant::now()));
                        let res = verify_inductive_deferred(env, iw, d_ind);
                        if let Some((base_c, t0)) = snap {
                            let dc = iw.counters().delta_from(&base_c);
                            local_timings.push(RawDeclTiming {
                                decl_idx: pos,
                                ns_id: decl_namespace(env, d.name),
                                elapsed_us: t0.elapsed().as_micros() as u64,
                                steps: dc.total_reduction_steps(),
                                def_eqs: dc.def_eq_calls,
                            });
                        }
                        if let Err(ke) = res {
                            record_err(d.decl_index, ke);
                            failed = true;
                            break;
                        }
                    }
                    pos += 1;
                    continue;
                }
                let run_end = deferred[pos..end]
                    .iter()
                    .position(|d| matches!(d.task, DeferredTask::Inductive(_)))
                    .map_or(end, |rel| pos + rel);
                let c0 = deferred[pos].order_ceiling;
                let blk = worker.with_tc(env, c0, None, true, |tc| {
                    for (off, d) in deferred[pos..run_end].iter().enumerate() {
                        if d.decl_index >= earliest_err_idx.load(Ordering::Relaxed) {
                            continue;
                        }
                        if off > 0 {
                            tc.prepare_for_decl(d.order_ceiling);
                        }
                        let snap = profile.then(|| (tc.counters, Instant::now()));
                        let r = match &d.task {
                            DeferredTask::Body {
                                ty,
                                value,
                                require_prop_ty,
                            } => tc.check_decl_body(*ty, *value, *require_prop_ty),
                            DeferredTask::Axiom { ty } => tc.ensure_type_sort(*ty).map(|_| ()),
                            DeferredTask::Done => Ok(()),
                            DeferredTask::Inductive(_) => unreachable!(),
                        };
                        if let Some((base_c, t0)) = snap {
                            let dc = tc.counters.delta_from(&base_c);
                            local_timings.push(RawDeclTiming {
                                decl_idx: pos + off,
                                ns_id: decl_namespace(env, d.name),
                                elapsed_us: t0.elapsed().as_micros() as u64,
                                steps: dc.total_reduction_steps(),
                                def_eqs: dc.def_eq_calls,
                            });
                        }
                        if let Err(e) = r {
                            return Err((
                                d.decl_index,
                                KernelError::new(Some(format_name(&env.names, d.name)), e.message),
                            ));
                        }
                    }
                    Ok(())
                });
                if let Err((didx, ke)) = blk {
                    record_err(didx, ke);
                    failed = true;
                    break;
                }
                pos = run_end;
            }
            if failed {
                break;
            }
        }
        let elapsed_ms = t_worker.elapsed().as_secs_f64() * 1000.0;
        let mut ctrs = worker.counters();
        if let Some(ref iw) = ind_worker {
            ctrs.merge(&iw.counters());
        }
        if leak_workers {
            std::mem::forget((worker, ind_worker));
        }
        per_worker_out.lock().expect("stats mutex poisoned").push((
            elapsed_ms,
            ctrs,
            local_timings,
        ));
    };

    if eff_workers == 1 && total_decls < 32 && !leak_workers {
        run_one_worker(false);
    } else {
        std::thread::scope(|sc| -> Result<(), KernelError> {
            for _ in 0..eff_workers {
                std::thread::Builder::new()
                    .stack_size(16 * 1024 * 1024)
                    .spawn_scoped(sc, || run_one_worker(true))
                    .map_err(|e| kerr(format!("worker spawn failed: {e}")))?;
            }
            Ok(())
        })?;
    }

    if let Some((_, ke)) = first_err.into_inner().expect("error mutex poisoned") {
        return Err(ke);
    }

    let collected = per_worker_out.into_inner().expect("stats mutex poisoned");
    let mut stats = ParallelRunStats {
        workers_used: workers.max(1),
        worker_min_ms: f64::MAX,
        worker_max_ms: 0.0,
        ..ParallelRunStats::default()
    };
    let mut all_timings = Vec::new();
    for (ms, ctrs, mut tms) in collected {
        stats.cpu_ms += ms;
        stats.worker_min_ms = stats.worker_min_ms.min(ms);
        stats.worker_max_ms = stats.worker_max_ms.max(ms);
        stats.counters.merge(&ctrs);
        if profile {
            all_timings.append(&mut tms);
        }
    }
    #[cfg(feature = "tc-stats")]
    stats.counters.assert_conservation();
    if stats.worker_min_ms == f64::MAX {
        stats.worker_min_ms = 0.0;
    }
    if profile {
        let (hs, ns) = finalize_profile_timings(env, deferred, all_timings, top_k);
        stats.hotspots = hs;
        stats.namespaces = ns;
    }
    Ok(stats)
}
