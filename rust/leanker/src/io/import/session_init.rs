// SPDX-License-Identifier: BSD-2-Clause

//! Session init operations over shared session state.

use crate::io::import::*;
impl ImporterSession {
    /// Creates a fresh [`ImporterSession`] seeded with `in:0 = Anon` and `il:0 = Zero`.
    #[inline]
    pub fn new() -> Self {
        Self::with_capacities(4096, 4096)
    }

    /// Creates a fresh [`ImporterSession`] pre-sized for `unique_cap` unique AST nodes
    /// and `export_id_cap` raw export expression IDs.
    pub fn with_capacities(unique_cap: usize, export_id_cap: usize) -> Self {
        Self::start(None, unique_cap, export_id_cap)
    }

    /// Starts an [`ImporterSession`] pre-loaded with a verified NDJSON or `.leanker` base.
    pub fn from_base(bytes: &[u8], opts: &CheckOptions) -> Result<Self, KernelError> {
        let records = export_records(bytes)?;
        let est = (records.len() / 56).clamp(64, 64_000_000);
        let mut session = Self::with_capacities(est, est * 2);
        session.ingest_ndjson(records, opts)?;
        Ok(session)
    }

    pub(crate) fn start(
        syntax: Option<&Environment>,
        unique_cap: usize,
        export_id_cap: usize,
    ) -> Self {
        let env = Environment::for_import(syntax, unique_cap);
        let mut name_map = if export_id_cap > 65_536 {
            ExportIdTable::with_dense_capacity((unique_cap / 8).max(4096))
        } else {
            ExportIdTable::default()
        };
        let _ = name_map.insert(0, 0);
        let mut level_map = ExportIdTable::default();
        let _ = level_map.insert(0, LEVEL_ZERO);
        let expr_map = ExportIdTable::default();
        let mut wf_cache = WfCache::new();
        let decl_cap = if export_id_cap > 65_536 {
            let capped_uniq = unique_cap.min(ExportIdTable::DENSE_LIMIT as usize);
            wf_cache.reserve_exact_nodes(capped_uniq);
            (unique_cap / 64).max(1024)
        } else {
            0
        };
        let mut dep_rec = DepRecorder::new(decl_cap);
        env.sync_wf_cache(&mut wf_cache);
        dep_rec.expr_start = env.exprs.len() as u32;
        Self {
            env,
            name_map,
            level_map,
            expr_map,
            binders: None,
            scratch_lparams: Vec::new(),
            scratch_names: Vec::new(),
            scratch_levels: Vec::new(),
            wf_cache,
            dep_rec,
            decl_count: 0,
            track_profile: false,
            wf_ns: 0,
            ind_serial_ns: 0,
        }
    }

    #[inline]
    pub(crate) fn check_wf_profiled(
        &mut self,
        e: ExprId,
        lparams: &[NameId],
        safety: Safety,
        ceiling: u32,
        allowed_self: &[NameId],
    ) -> Result<(), KernelError> {
        if self.track_profile {
            let t0 = Instant::now();
            let r = self.env.check_expr_wf_monotonic(
                e,
                lparams,
                safety,
                ceiling,
                allowed_self,
                &mut self.wf_cache,
            );
            self.wf_ns += t0.elapsed().as_nanos() as u64;
            r
        } else {
            self.env.check_expr_wf_monotonic(
                e,
                lparams,
                safety,
                ceiling,
                allowed_self,
                &mut self.wf_cache,
            )
        }
    }

    #[inline(always)]
    pub(crate) fn resolve_name(&self, raw: u64) -> Result<NameId, KernelError> {
        self.name_map
            .get(raw)
            .ok_or_else(|| kerr(format!("unknown export name id {raw}")))
    }

    #[inline(always)]
    pub(crate) fn resolve_level(&self, raw: u64) -> Result<LevelId, KernelError> {
        self.level_map
            .get(raw)
            .ok_or_else(|| kerr(format!("unknown export level id {raw}")))
    }

    #[inline(always)]
    pub(crate) fn resolve_expr(&self, raw: u64) -> Result<ExprId, KernelError> {
        self.expr_map
            .get(raw)
            .ok_or_else(|| kerr(format!("unknown export expr id {raw}")))
    }

    /// Releases export ID lookup tables and well-formedness cache memory after ingestion.
    pub fn clear_tables(&mut self) {
        self.name_map = ExportIdTable::default();
        self.level_map = ExportIdTable::default();
        self.expr_map = ExportIdTable::default();
        self.scratch_lparams = Vec::new();
        self.scratch_names = Vec::new();
        self.scratch_levels = Vec::new();
        self.wf_cache = WfCache::new();
        self.dep_rec = DepRecorder::default();
    }

    pub(crate) fn prepare_and_clear(
        &mut self,
        deferred: &mut Vec<DeferredBody>,
        opts: &CheckOptions,
    ) {
        if deferred.len() >= 512 {
            reorder_deferred(&self.env, deferred, &self.dep_rec);
        }
        if !opts.required_constants.is_empty() && deferred.len() > opts.required_constants.len() {
            prune_deferred_cone(&self.env, deferred, &opts.required_constants);
        }
        if !opts.exit_after_check {
            self.clear_tables();
        }
    }

    pub(crate) fn finish_checks_timed(
        &mut self,
        deferred: &[DeferredBody],
        opts: &CheckOptions,
        io_ns: u64,
        parse_ns: u64,
        t_total: Instant,
    ) -> Result<CheckReport, KernelError> {
        let t_seal = Instant::now();
        self.env.seal_shared();
        let seal_ms = t_seal.elapsed().as_secs_f64() * 1000.0;

        let workers = resolve_worker_count(opts.jobs);
        let top_k = if opts.profile {
            if opts.profile_top == 0 {
                15
            } else {
                opts.profile_top
            }
        } else {
            0
        };
        let t_par = Instant::now();
        let par_stats = run_deferred_checks_opts(
            &self.env,
            deferred,
            workers,
            opts.profile,
            top_k,
            opts.exit_after_check,
        )?;
        let parallel_wall_ms = t_par.elapsed().as_secs_f64() * 1000.0;
        opts.validate_policy(&self.env)?;
        let axioms = self.env.axiom_names();

        let profile = if opts.profile {
            let total_wall_ms = t_total.elapsed().as_secs_f64() * 1000.0;
            Some(PerfReport {
                stages: StageTimings {
                    io_read_ms: io_ns as f64 / 1_000_000.0,
                    parse_intern_ms: parse_ns as f64 / 1_000_000.0,
                    wf_check_ms: self.wf_ns as f64 / 1_000_000.0,
                    inductive_serial_ms: self.ind_serial_ns as f64 / 1_000_000.0,
                    seal_ms,
                    parallel_wall_ms,
                    parallel_cpu_ms: par_stats.cpu_ms,
                    worker_min_ms: par_stats.worker_min_ms,
                    worker_max_ms: par_stats.worker_max_ms,
                    workers_used: par_stats.workers_used,
                    total_wall_ms,
                },
                arena: ArenaStats {
                    unique_names: self.env.names.len(),
                    unique_levels: self.env.levels.len(),
                    base_expr_nodes: self.env.exprs.len(),
                    constants: self.env.len(),
                    deferred_decls: deferred.len(),
                },
                counters: par_stats.counters,
                hotspots: par_stats.hotspots,
                namespaces: par_stats.namespaces,
            })
        } else {
            None
        };

        Ok(CheckReport {
            constants: self.env.len(),
            declarations: self.decl_count,
            axioms,
            profile,
        })
    }
}
