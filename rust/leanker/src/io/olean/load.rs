// SPDX-License-Identifier: BSD-2-Clause

//! Olean load implementation.

use crate::io::olean::*;

pub(crate) fn topo_collect_active(
    mid: usize,
    slots: &[ConeModuleSlot],
    in_stack: &mut HashSet<usize>,
    visited: &mut Vec<bool>,
    out_order: &mut Vec<usize>,
) -> Result<(), KernelError> {
    if visited[mid] {
        return Ok(());
    }
    if !in_stack.insert(mid) {
        return Err(kerr(format!(
            "cyclic .olean module import involving `{}`",
            slots[mid].label
        )));
    }
    for &imp in &slots[mid].imports {
        topo_collect_active(imp, slots, in_stack, visited, out_order)?;
    }
    in_stack.remove(&mid);
    visited[mid] = true;
    if slots[mid].active.is_some() {
        out_order.push(mid);
    }
    Ok(())
}

pub(super) fn verify_olean_cone<'a>(
    sources: impl IntoIterator<Item = ConeSource<'a>>,
    roots: &[PathBuf],
    opts: &CheckOptions,
    requested: &[String],
    seed_private: bool,
) -> Result<(VerifiedExport, HashSet<NameId>), KernelError> {
    let workers = if opts.jobs > 0 {
        opts.jobs
    } else {
        std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
    };
    let rt = rayon::ThreadPoolBuilder::new()
        .num_threads(workers.max(1))
        .stack_size(16 * 1024 * 1024)
        .build()
        .map_err(|e| kerr(format!("rayon pool failed: {e}")))?;
    let mut cb = ConeBuilder {
        env: Environment::new(),
        roots: roots.to_vec(),
        slots: Vec::new(),
        path_to_mid: HashMap::new(),
        name_to_mid: HashMap::new(),
        first_provider: FlatMap::with_capacity(65536),
        extra_providers: HashMap::new(),
        ancestors_cache: HashMap::new(),
    };

    let quot_prims = [
        intern_dotted_name(&mut cb.env.names, "Quot"),
        intern_dotted_name(&mut cb.env.names, "Quot.mk"),
        intern_dotted_name(&mut cb.env.names, "Quot.lift"),
        intern_dotted_name(&mut cb.env.names, "Quot.ind"),
        intern_dotted_name(&mut cb.env.names, "Eq"),
    ];

    let mut root_mids = Vec::new();
    for source in sources {
        let mid = match source {
            ConeSource::File(p) => {
                let canon = fs::canonicalize(&p)
                    .map_err(|e| kerr(format!("failed opening `{}`: {e}", p.display())))?;
                let label = infer_module_name_from_roots(&canon, roots)
                    .unwrap_or_else(|| canon.display().to_string());
                cb.register_slot(ConeSource::File(canon), label)
            }
            ConeSource::Emitted(_) => cb.register_slot(source, "<emitted/olean>".into()),
        };
        root_mids.push(mid);
    }

    cb.ensure_public_indexed(root_mids.clone(), workers, &rt)?;
    // Capture the public interface before activation indexes private companions.
    // These are cross-artifact requests, not mandatory per-file policy checks.
    let public: Vec<_> = requested
        .iter()
        .filter_map(|name| crate::syntax::lookup_policy_name(&cb.env.names, name))
        .filter(|id| cb.first_provider.contains_key(id))
        .collect();

    let mut worklist = VecDeque::new();
    for &rmid in &root_mids {
        cb.activate_module(rmid, true, workers, &rt)?;
        // Admission keeps every root group, so expand every body it will check.
        let act = cb.slots[rmid].active.as_mut().expect("root active");
        for (gid, expanded) in act.group_expanded.iter_mut().enumerate() {
            if !*expanded {
                *expanded = true;
                worklist.push_back((rmid, gid as u32));
            }
        }
    }

    let anchor_mid = root_mids.last().copied().unwrap_or(0);
    for &id in &public {
        cb.request_const(id, anchor_mid, &mut worklist, workers, &rt)?;
    }
    let mut pending: Vec<_> = opts.required_constants.iter().collect();
    if seed_private {
        pending.extend(requested.iter());
    }
    loop {
        // Activating modules can index import-all companions. Even an interned name
        // must wait until its provider is visible; final policy validation rejects misses.
        let mut seeds = Vec::new();
        pending.retain(|req| {
            let Some(nid) = crate::syntax::lookup_policy_name(&cb.env.names, req)
                .filter(|nid| cb.first_provider.contains_key(nid))
            else {
                return true;
            };
            seeds.push(nid);
            false
        });
        if seeds.is_empty() && worklist.is_empty() {
            break;
        }
        for nid in seeds {
            cb.request_const(nid, anchor_mid, &mut worklist, workers, &rt)?;
        }
        drain_cone_worklist(&mut cb, &mut worklist, &quot_prims, workers, &rt)?;
    }

    let mut in_stack = HashSet::new();
    let mut visited = vec![false; cb.slots.len()];
    let mut active_order = Vec::new();
    for &rmid in &root_mids {
        topo_collect_active(
            rmid,
            &cb.slots,
            &mut in_stack,
            &mut visited,
            &mut active_order,
        )?;
    }
    for mid in 0..cb.slots.len() {
        if cb.slots[mid].active.is_some() && !visited[mid] {
            topo_collect_active(
                mid,
                &cb.slots,
                &mut in_stack,
                &mut visited,
                &mut active_order,
            )?;
        }
    }

    let mut loaded = Vec::with_capacity(active_order.len());
    for mid in active_order {
        let slot = &mut cb.slots[mid];
        let act = slot.active.take().expect("active slot");
        let keep = if act.is_root {
            None
        } else {
            let mut ks = HashSet::new();
            for (gi, exp) in act.group_expanded.iter().enumerate() {
                if *exp {
                    ks.extend(act.groups[gi].members.iter().copied());
                }
            }
            Some(ks)
        };
        loaded.push(LoadedModule {
            label: slot.label.clone(),
            canon: None,
            parts: act.parts,
            keep,
        });
    }

    let verified = verify_loaded_modules_with_env(cb.env, &loaded, opts)?;
    Ok((verified, public.into_iter().collect()))
}

fn drain_cone_worklist(
    cb: &mut ConeBuilder,
    worklist: &mut VecDeque<(usize, u32)>,
    quot_prims: &[NameId],
    workers: usize,
    rt: &ThreadPool,
) -> Result<(), KernelError> {
    while let Some((mid, gid)) = worklist.pop_front() {
        let mut deps_to_request: Vec<NameId> = Vec::new();
        {
            let label = cb.slots[mid].label.clone();
            let act = cb.slots[mid].active.as_mut().expect("active");
            let grp = &act.groups[gid as usize];
            if grp.is_quot {
                deps_to_request.extend_from_slice(quot_prims);
            }
            deps_to_request.extend_from_slice(&grp.peer_names);
            let expr_roots = grp.expr_ptrs.clone();
            let refs: Vec<&[u8]> = act.parts.iter().map(Vec::as_slice).collect();
            let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
            let mut estack: Vec<u64> = expr_roots;
            while let Some(ep) = estack.pop() {
                let key = arch.node_key(ep).map_err(|e| ser_err(&label, e))?;
                if !act.visited_expr_keys.insert(key) {
                    continue;
                }
                match arch.read_expr_step(ep).map_err(|e| ser_err(&label, e))? {
                    OleanExprStep::BVar(_)
                    | OleanExprStep::FVar(_)
                    | OleanExprStep::MVar(_)
                    | OleanExprStep::Sort(_) => {}
                    OleanExprStep::NatVal(_) => deps_to_request.push(cb.env.wk.nat),
                    OleanExprStep::StrVal(_) => {
                        deps_to_request.push(cb.env.wk.nat);
                        deps_to_request.push(cb.env.wk.string_ty);
                    }
                    OleanExprStep::Const(np, _) => {
                        let cn = intern_name_mut(
                            &label,
                            &arch,
                            &mut cb.env.names,
                            &mut act.name_cache,
                            np,
                        )?;
                        deps_to_request.push(cn);
                    }
                    OleanExprStep::Proj(sn_ptr, _, inner) => {
                        let sn = intern_name_mut(
                            &label,
                            &arch,
                            &mut cb.env.names,
                            &mut act.name_cache,
                            sn_ptr,
                        )?;
                        deps_to_request.push(sn);
                        estack.push(inner);
                    }
                    OleanExprStep::MData(inner) => estack.push(inner),
                    OleanExprStep::App(f, a)
                    | OleanExprStep::Lam(_, f, a, _)
                    | OleanExprStep::ForallE(_, f, a, _) => {
                        estack.push(a);
                        estack.push(f);
                    }
                    OleanExprStep::LetE(_, t, v, b, _) => {
                        estack.push(b);
                        estack.push(v);
                        estack.push(t);
                    }
                }
            }
        }
        for dep in deps_to_request {
            cb.request_const(dep, mid, worklist, workers, rt)?;
        }
    }
    Ok(())
}

pub(crate) fn load_olean_bytes(
    bytes: &[u8],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    verify_loaded_modules(
        &[LoadedModule {
            label: "<memory.olean>".to_owned(),
            canon: None,
            parts: vec![bytes.to_vec()],
            keep: None,
        }],
        opts,
        syntax,
    )
}

/// Verifies a standalone single-file `.olean` byte buffer directly via [`flexser::OleanArchive`].
pub fn check_olean_bytes(bytes: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    Ok(load_olean_bytes(bytes, opts, None)?.report)
}

// Full bundles supply checked bodies and policy facts, but only the public
// ModuleData records determine which providers are visible to consumers.
pub(super) fn public_providers(
    env: &mut Environment,
    modules: &[LoadedModule],
    providers: &HashMap<String, PathBuf>,
    mut pending: Vec<String>,
) -> Result<HashSet<NameId>, KernelError> {
    if pending.is_empty() {
        return Ok(HashSet::new());
    }
    let mut by_name: HashMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.label.as_str(), i))
        .collect();
    let by_path: HashMap<&Path, usize> = modules
        .iter()
        .enumerate()
        .filter_map(|(i, m)| m.canon.as_deref().map(|p| (p, i)))
        .collect();
    for (alias, canon) in providers {
        if let Some(&idx) = by_path.get(canon.as_path()) {
            by_name.entry(alias.as_str()).or_insert(idx);
        }
    }
    let mut seen = HashSet::new();
    let mut public = HashSet::new();
    while let Some(label) = pending.pop() {
        let &idx = by_name
            .get(label.as_str())
            .ok_or_else(|| kerr(format!("missing_import: {label}")))?;
        if !seen.insert(idx) {
            continue;
        }
        let m = &modules[idx];
        let summary = public_summary(&m.label, &m.parts[0])?;
        public.extend(summary.providers(&mut env.names));
        pending.extend(summary.imports.into_iter().map(|(name, _)| name));
    }
    Ok(public)
}

// Per-file options are enforced here. Additional requests select public
// providers when present; the driver checks their union after verification.
pub(crate) fn load_olean_paths(
    paths: &[PathBuf],
    extra_roots: &[PathBuf],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
    requested: &[String],
) -> Result<(VerifiedExport, Option<HashSet<NameId>>), KernelError> {
    if paths.is_empty() {
        return Err(kerr("no .olean files provided"));
    }
    for p in paths {
        validate_olean_path(p)?;
    }
    let norm_paths: Vec<PathBuf> = paths.iter().map(|p| normalize_base_olean(p)).collect();
    let roots = discover_olean_roots(&norm_paths, extra_roots);

    let mut any_root_consts = !opts.required_constants.is_empty();
    let mut any_imports = false;
    let mut standalone_loaded = Vec::with_capacity(norm_paths.len());
    for p in &norm_paths {
        let canon = fs::canonicalize(p)
            .map_err(|e| kerr(format!("failed opening `{}`: {e}", p.display())))?;
        let label = infer_module_name_from_roots(&canon, &roots)
            .unwrap_or_else(|| canon.display().to_string());
        let parts = read_olean_bundle(&canon)?;
        let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
        if arch.constants_len().map_err(|e| ser_err(&label, e))? > 0 {
            any_root_consts = true;
        }
        if arch.imports_len().map_err(|e| ser_err(&label, e))? > 0 {
            any_imports = true;
        }
        standalone_loaded.push(LoadedModule {
            label,
            canon: Some(canon),
            parts,
            keep: None,
        });
    }
    let allow_private = paths
        .iter()
        .any(|p| p.to_string_lossy().ends_with(".olean.private"));
    if any_imports && any_root_consts && syntax.is_none() {
        drop(standalone_loaded);
        let (verified, public) = verify_olean_cone(
            norm_paths.into_iter().map(ConeSource::File),
            &roots,
            opts,
            requested,
            allow_private,
        )?;
        return Ok((verified, (!allow_private).then_some(public)));
    }

    let labels = if requested.is_empty() || allow_private {
        Vec::new()
    } else {
        standalone_loaded.iter().map(|m| m.label.clone()).collect()
    };
    let (modules, providers) = if any_imports {
        drop(standalone_loaded);
        let (mut in_stack, mut visited_paths, mut providers, mut modules) =
            (HashSet::new(), HashSet::new(), HashMap::new(), Vec::new());
        for p in &norm_paths {
            let inferred = fs::canonicalize(p)
                .ok()
                .and_then(|c| infer_module_name_from_roots(&c, &roots));
            dfs_load_module(
                p,
                inferred,
                &roots,
                &mut in_stack,
                &mut visited_paths,
                &mut providers,
                &mut modules,
            )?;
        }
        (modules, providers)
    } else {
        (standalone_loaded, HashMap::new())
    };
    let mut env = Environment::for_import(syntax, 1024);
    let public = if allow_private {
        None
    } else {
        Some(public_providers(&mut env, &modules, &providers, labels)?)
    };
    let verified = verify_loaded_modules_with_env(env, &modules, opts)?;
    Ok((verified, public))
}

/// Verifies one or more `.olean` (or `.olean.private`/`.olean.server`) module files and their
/// complete transitive `ModuleData.imports` DAG in a single shared kernel environment.
pub fn check_olean_paths(
    paths: &[PathBuf],
    extra_roots: &[PathBuf],
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    let (verified, _) = load_olean_paths(paths, extra_roots, opts, None, &[])?;
    Ok(verified.report)
}

pub(crate) fn load_path(
    path: &Path,
    extra_roots: &[PathBuf],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    let s = path.to_string_lossy();
    if s.ends_with(".olean") || s.ends_with(".olean.private") || s.ends_with(".olean.server") {
        return load_olean_paths(&[path.to_path_buf()], extra_roots, opts, syntax, &[])
            .map(|(verified, _)| verified);
    }
    let bytes =
        fs::read(path).map_err(|e| kerr(format!("failed reading `{}`: {e}", path.display())))?;
    crate::io::import::load_bytes(&bytes, opts, syntax)
}

/// Auto-detects `.olean` bundles (resolving multi-part `.olean.private` and transitive imports),
/// `.leanker` columnar frames, and `lean4export` NDJSON files from a filesystem path.
pub fn check_path_auto(
    path: &Path,
    extra_roots: &[PathBuf],
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    let s = path.to_string_lossy();
    if s.ends_with(".olean") || s.ends_with(".olean.private") || s.ends_with(".olean.server") {
        return check_olean_paths(&[path.to_path_buf()], extra_roots, opts);
    }
    if let Ok(meta) = fs::metadata(path)
        && meta.is_file()
        && meta.len() <= 8 * 1024 * 1024
    {
        let bytes = fs::read(path)
            .map_err(|e| kerr(format!("failed reading `{}`: {e}", path.display())))?;
        if flexser::is_olean_bytes(&bytes) {
            return check_olean_paths(&[path.to_path_buf()], extra_roots, opts);
        }
        return crate::io::import::check_bytes_auto(&bytes, opts);
    }
    let mut probe = fs::File::open(path)
        .map_err(|e| kerr(format!("failed opening `{}`: {e}", path.display())))?;
    let mut head_buf = [0u8; 96];
    let mut filled = 0usize;
    while filled < head_buf.len() {
        match std::io::Read::read(&mut probe, &mut head_buf[filled..]) {
            Ok(0) => break,
            Ok(n) => filled += n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(kerr(format!("failed reading `{}`: {e}", path.display())));
            }
        }
    }
    drop(probe);
    let head = &head_buf[..filled];
    if flexser::is_olean_bytes(head) {
        return check_olean_paths(&[path.to_path_buf()], extra_roots, opts);
    }
    if head.starts_with(&crate::io::import::LEANKER_MAGIC) {
        let bytes = fs::read(path)
            .map_err(|e| kerr(format!("failed reading `{}`: {e}", path.display())))?;
        return crate::io::import::check_leanker_frame(&bytes, opts);
    }
    let file = fs::File::open(path)
        .map_err(|e| kerr(format!("failed opening `{}`: {e}", path.display())))?;
    let file_len = file.metadata().map_or(0, |m| m.len());
    crate::io::import::check_ndjson_file(file, file_len, opts)
}

/// Decodes top-level `Def`, `Theorem`, `Axiom`, and `Opaque` declarations directly from a binary
/// Lean 4 `.olean` module bundle into `env`'s arenas without mutating `env`'s constant table.
pub fn decode_olean_path_decls(
    path: &Path,
    env: &mut Environment,
) -> Result<Vec<(ConstantInfo, Option<ExprId>)>, KernelError> {
    validate_olean_path(path)?;
    let base = normalize_base_olean(path);
    let canon = fs::canonicalize(&base)
        .map_err(|e| kerr(format!("failed opening `{}`: {e}", base.display())))?;
    let label = canon.display().to_string();
    let parts = read_olean_bundle(&canon)?;
    let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
    let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
    let n_consts = arch.constants_len().map_err(|e| ser_err(&label, e))?;
    let mut caches = ModuleDecodeCaches {
        binders: None,
        names: FlatMap::with_capacity(n_consts.max(1) * 2),
        levels: FlatMap::with_capacity(128),
        exprs: FlatMap::with_capacity(n_consts.max(1) * 4),
    };
    let mut ctx = ModBackend {
        label: &label,
        arch: &arch,
        env,
        caches: &mut caches,
    };
    let mut out = Vec::with_capacity(n_consts);
    for i in 0..n_consts {
        let entry = arch.constant_at(i).map_err(|e| ser_err(&label, e))?;
        let name = ctx.name(entry.name_ptr)?;
        let level_params = ctx.name_list(entry.level_params_list_ptr)?;
        let ty = ctx.expr(entry.type_ptr)?;
        let (safety, kind, val_opt) = match entry.kind {
            OleanConstKind::Def {
                value_ptr,
                hints,
                safety: osaf,
                ..
            } => {
                let val = ctx.expr(value_ptr)?;
                let safety = match osaf {
                    OleanSafety::Safe => Safety::Safe,
                    OleanSafety::Partial => Safety::Partial,
                    OleanSafety::Unsafe => Safety::Unsafe,
                };
                let reducibility = match hints {
                    OleanHints::Opaque => Reducibility::Opaque,
                    OleanHints::Abbrev => Reducibility::Abbrev,
                    OleanHints::Regular(h) => Reducibility::Regular(h),
                };
                (
                    safety,
                    DeclKind::Def {
                        value: Some(val),
                        reducibility,
                    },
                    Some(val),
                )
            }
            OleanConstKind::Theorem { value_ptr, .. } => {
                let val = ctx.expr(value_ptr)?;
                (Safety::Safe, DeclKind::Theorem, Some(val))
            }
            OleanConstKind::Axiom { is_unsafe: uflag } => (
                if uflag { Safety::Unsafe } else { Safety::Safe },
                DeclKind::Axiom,
                None,
            ),
            OleanConstKind::Opaque {
                value_ptr,
                is_unsafe: uflag,
                ..
            } => {
                let val = ctx.expr(value_ptr)?;
                (
                    if uflag { Safety::Unsafe } else { Safety::Safe },
                    DeclKind::Opaque,
                    Some(val),
                )
            }
            _ => continue,
        };
        out.push((
            ConstantInfo {
                name,
                level_params,
                ty,
                safety,
                order_id: 0,
                kind,
            },
            val_opt,
        ));
    }
    Ok(out)
}
