// SPDX-License-Identifier: BSD-2-Clause

//! Olean verify implementation.

use crate::io::olean::*;

pub(crate) fn verify_one_olean_deferred<'env>(
    tc: &mut TypeChecker<'env>,
    scratch: &mut WorkerDecodeScratch,
    env: &'env Environment,
    modules: &[LoadedModule],
    archives: &[OleanArchive<'_>],
    d: &OleanDeferred,
) -> Result<(), KernelError> {
    tc.prepare_for_decl(d.tc_ceiling);
    let val_id = match &d.payload {
        DeferredValue::Eager(eid) => *eid,
        DeferredValue::Lazy {
            mod_idx,
            value_ptr,
            level_params,
            safety,
            allowed_self,
        } => {
            let mi = *mod_idx as usize;
            scratch.levels.clear();
            scratch.exprs.clear();
            let mut wb = WorkerWfBackend {
                label: &modules[mi].label,
                mod_idx: *mod_idx,
                arch: &archives[mi],
                env,
                tc,
                scratch,
                level_params,
                caller_safety: *safety,
                wf_ceiling: d.wf_ceiling,
                allowed_self,
            };
            let vid = decode_expr_dag(&mut wb, *value_ptr)
                .map_err(|e| KernelError::new(Some(format_name(&env.names, d.name)), e.message))?;
            if tc.exprs.loose_bvar_range(vid) != 0 {
                return Err(KernelError::new(
                    Some(format_name(&env.names, d.name)),
                    "expression contains loose bound variables",
                ));
            }
            vid
        }
    };
    tc.check_decl_body(d.ty, val_id, d.require_prop_ty)
        .map_err(|e| KernelError::new(Some(format_name(&env.names, d.name)), e.message))
}

pub(crate) fn decl_ns(env: &Environment, mut id: NameId) -> NameId {
    if let NameView::Str(p, _) | NameView::Num(p, _) = name_view(&env.names, id)
        && p != 0
    {
        id = p;
    }
    id
}

pub(crate) fn verify_loaded_modules(
    modules: &[LoadedModule],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    verify_loaded_modules_with_env(Environment::for_import(syntax, 1024), modules, opts)
}

pub(crate) fn verify_loaded_modules_with_env(
    env: Environment,
    modules: &[LoadedModule],
    opts: &CheckOptions,
) -> Result<VerifiedExport, KernelError> {
    verify_modules(env, modules, opts, None).map(|(verified, _, _)| verified)
}

#[derive(Default)]
pub(super) struct AdmissionTasks {
    pub(super) decl_count: usize,
    pub(super) deferred: Vec<OleanDeferred>,
}

// Export needs the last module's admission boundary and the exact tasks that passed.
// Normal checking drops the tasks immediately without materializing proof bodies.
pub(super) fn verify_modules(
    mut env: Environment,
    modules: &[LoadedModule],
    opts: &CheckOptions,
    export: Option<&mut ModuleDecodeCaches>,
) -> Result<(VerifiedExport, u32, Vec<OleanDeferred>), KernelError> {
    let t_total = Instant::now();
    let slice_vecs: Vec<Vec<&[u8]>> = modules
        .iter()
        .map(|m| m.parts.iter().map(Vec::as_slice).collect())
        .collect();
    let mut archives = Vec::with_capacity(modules.len());
    for (m, parts) in modules.iter().zip(&slice_vecs) {
        archives.push(OleanArchive::open_parts(parts).map_err(|e| ser_err(&m.label, e))?);
    }

    let mut wf_cache = WfCache::new();
    let mut tasks = AdmissionTasks::default();
    // Pointer keys are archive-local. Binder IDs belong to the environment
    // and survive across modules when a caller reuses an imported signature.
    let mut local = ModuleDecodeCaches::default();
    let caches = export.unwrap_or(&mut local);
    let mut start_order = 0;
    for (idx, (m, arch)) in modules.iter().zip(&archives).enumerate() {
        start_order = env.len() as u32;
        ingest_olean_module(
            m,
            idx as u32,
            arch,
            &mut env,
            &mut wf_cache,
            &mut tasks,
            caches,
        )?;
    }
    drop(local);
    let AdmissionTasks {
        decl_count,
        deferred,
    } = tasks;

    let parse_intern_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    let t_seal = Instant::now();
    env.seal_shared();
    let seal_ms = t_seal.elapsed().as_secs_f64() * 1000.0;

    let workers = if opts.jobs > 0 {
        opts.jobs
    } else {
        std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
    };
    let t_par = Instant::now();
    let mut agg_counters = TcCounters::default();
    let mut cpu_ms = 0.0f64;
    let mut w_min;
    let mut w_max = 0.0f64;
    let mut w_used = 1usize;

    if workers <= 1 || deferred.len() < 2 {
        let mut tc = TypeChecker::new(&env);
        let mut scratch = WorkerDecodeScratch::default();
        for d in &deferred {
            verify_one_olean_deferred(&mut tc, &mut scratch, &env, modules, &archives, d)?;
        }
        let ms = t_par.elapsed().as_secs_f64() * 1000.0;
        cpu_ms = ms;
        w_min = ms;
        w_max = ms;
        agg_counters = tc.counters;
    } else {
        let rt = rayon::ThreadPoolBuilder::new()
            .num_threads(workers.max(1))
            .stack_size(16 * 1024 * 1024)
            .build()
            .map_err(|e| kerr(format!("engine_internal: rayon pool failed: {e}")))?;
        let order = tessera_order::argsort_by_key(&deferred, |d| {
            (
                d.mod_idx,
                decl_ns(&env, d.name),
                core::cmp::Reverse(d.tc_ceiling),
            )
        });
        let batches: Vec<&[usize]> = order.chunks(6).collect();
        let next_b = AtomicUsize::new(0);
        let earliest_err = AtomicUsize::new(usize::MAX);
        let first_err: Mutex<Option<(usize, KernelError)>> = Mutex::new(None);
        let per_w: Mutex<Vec<(f64, TcCounters)>> = Mutex::new(Vec::with_capacity(workers));
        let _ = rt.install(|| {
            (0..workers).into_par_iter().try_for_each(|_| {
                let tw = Instant::now();
                let mut tc = TypeChecker::new(&env);
                let mut scratch = WorkerDecodeScratch::default();
                loop {
                    let bi = next_b.fetch_add(1, Ordering::Relaxed);
                    if bi >= batches.len() {
                        break;
                    }
                    for &di in batches[bi] {
                        let d = &deferred[di];
                        if d.decl_index >= earliest_err.load(Ordering::Relaxed) {
                            continue;
                        }
                        if let Err(ke) = verify_one_olean_deferred(
                            &mut tc,
                            &mut scratch,
                            &env,
                            modules,
                            &archives,
                            d,
                        ) {
                            let mut guard = first_err.lock().expect("err");
                            match &*guard {
                                Some((prev, _)) if *prev <= d.decl_index => {}
                                _ => {
                                    *guard = Some((d.decl_index, ke));
                                    earliest_err.store(d.decl_index, Ordering::Relaxed);
                                }
                            }
                            break;
                        }
                    }
                }
                per_w
                    .lock()
                    .expect("stats")
                    .push((tw.elapsed().as_secs_f64() * 1000.0, tc.counters));
                Ok::<(), ()>(())
            })
        });
        if let Some((_, ke)) = first_err.into_inner().expect("err") {
            return Err(ke);
        }
        let vec = per_w.into_inner().expect("stats");
        w_used = vec.len().max(1);
        w_min = f64::MAX;
        for (ms, ctrs) in vec {
            cpu_ms += ms;
            w_min = w_min.min(ms);
            w_max = w_max.max(ms);
            agg_counters.merge(&ctrs);
        }
        if w_min == f64::MAX {
            w_min = 0.0;
        }
    }
    let parallel_wall_ms = t_par.elapsed().as_secs_f64() * 1000.0;

    opts.validate_policy(&env)?;
    let axioms = env.axiom_names();
    let profile = if opts.profile {
        Some(PerfReport {
            stages: StageTimings {
                io_read_ms: 0.0,
                parse_intern_ms,
                wf_check_ms: 0.0,
                inductive_serial_ms: 0.0,
                seal_ms,
                parallel_wall_ms,
                parallel_cpu_ms: cpu_ms,
                worker_min_ms: w_min,
                worker_max_ms: w_max,
                workers_used: w_used,
                total_wall_ms: t_total.elapsed().as_secs_f64() * 1000.0,
            },
            arena: ArenaStats {
                unique_names: env.names.len(),
                unique_levels: env.levels.len(),
                base_expr_nodes: env.exprs.len(),
                constants: env.len(),
                deferred_decls: deferred.len(),
            },
            counters: agg_counters,
            hotspots: Vec::new(),
            namespaces: Vec::new(),
        })
    } else {
        None
    };
    env.ensure_expr_intern_ready();
    let report = CheckReport {
        constants: env.len(),
        declarations: decl_count,
        axioms,
        profile,
    };
    Ok((VerifiedExport { env, report }, start_order, deferred))
}
