// SPDX-License-Identifier: BSD-2-Clause

//! Built-in kernel performance telemetry (`--profile` / `PerfReport`).
//!
//! Collects zero-contention per-worker reduction/definitional-equality counters,
//! end-to-end pipeline stage timings, arena memory geometry, worker load-balance
//! ratios, and top-N declaration/namespace hotspots.

/// Per-worker kernel reduction, inference, and definitional-equality counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TcCounters {
    /// Total `whnf_run` invocations.
    pub whnf_calls: u64,
    /// Closed/open WHNF memoization table hits.
    pub whnf_cache_hits: u64,
    /// Lambda beta-reduction steps (peeled binder batches).
    pub beta_steps: u64,
    /// Definition delta-unfolding steps.
    pub delta_steps: u64,
    /// Recursor and quotient iota-reduction steps.
    pub iota_steps: u64,
    /// Let-binding zeta-reduction steps.
    pub zeta_steps: u64,
    /// Structure projection reduction steps.
    pub proj_steps: u64,
    /// Ground `Nat` evaluator invocations that produced a literal.
    pub nat_evals: u64,
    /// Total `is_def_eq` entry invocations.
    pub def_eq_calls: u64,
    /// `is_def_eq` equivalence / inequivalence cache hits.
    pub def_eq_cache_hits: u64,
    /// Proof-irrelevance short-circuits in `is_def_eq`.
    pub proof_irrel_hits: u64,
    /// Total `infer_type` + `infer_type_fast` invocations.
    pub infer_calls: u64,
    /// Closed/open type-inference cache hits.
    pub infer_cache_hits: u64,
    /// Substitution closure / thunk materializations into `ExprArena`.
    pub subst_materialized: u64,
    /// Worker `32 MiB` overlay epoch resets (`prepare_for_decl`).
    pub overlay_quota_resets: u64,
}

impl TcCounters {
    /// Accumulates `other` into `self`.
    #[inline]
    pub fn merge(&mut self, other: &Self) {
        self.whnf_calls += other.whnf_calls;
        self.whnf_cache_hits += other.whnf_cache_hits;
        self.beta_steps += other.beta_steps;
        self.delta_steps += other.delta_steps;
        self.iota_steps += other.iota_steps;
        self.zeta_steps += other.zeta_steps;
        self.proj_steps += other.proj_steps;
        self.nat_evals += other.nat_evals;
        self.def_eq_calls += other.def_eq_calls;
        self.def_eq_cache_hits += other.def_eq_cache_hits;
        self.proof_irrel_hits += other.proof_irrel_hits;
        self.infer_calls += other.infer_calls;
        self.infer_cache_hits += other.infer_cache_hits;
        self.subst_materialized += other.subst_materialized;
        self.overlay_quota_resets += other.overlay_quota_resets;
    }

    /// Computes `self - baseline` across monotonic counters.
    #[inline]
    pub fn delta_from(&self, base: &Self) -> Self {
        Self {
            whnf_calls: self.whnf_calls.saturating_sub(base.whnf_calls),
            whnf_cache_hits: self.whnf_cache_hits.saturating_sub(base.whnf_cache_hits),
            beta_steps: self.beta_steps.saturating_sub(base.beta_steps),
            delta_steps: self.delta_steps.saturating_sub(base.delta_steps),
            iota_steps: self.iota_steps.saturating_sub(base.iota_steps),
            zeta_steps: self.zeta_steps.saturating_sub(base.zeta_steps),
            proj_steps: self.proj_steps.saturating_sub(base.proj_steps),
            nat_evals: self.nat_evals.saturating_sub(base.nat_evals),
            def_eq_calls: self.def_eq_calls.saturating_sub(base.def_eq_calls),
            def_eq_cache_hits: self
                .def_eq_cache_hits
                .saturating_sub(base.def_eq_cache_hits),
            proof_irrel_hits: self.proof_irrel_hits.saturating_sub(base.proof_irrel_hits),
            infer_calls: self.infer_calls.saturating_sub(base.infer_calls),
            infer_cache_hits: self.infer_cache_hits.saturating_sub(base.infer_cache_hits),
            subst_materialized: self
                .subst_materialized
                .saturating_sub(base.subst_materialized),
            overlay_quota_resets: self
                .overlay_quota_resets
                .saturating_sub(base.overlay_quota_resets),
        }
    }

    /// Total reduction steps (`beta + delta + iota + zeta + proj + nat`).
    #[inline]
    pub fn total_reduction_steps(&self) -> u64 {
        self.beta_steps
            + self.delta_steps
            + self.iota_steps
            + self.zeta_steps
            + self.proj_steps
            + self.nat_evals
    }
}

/// End-to-end verification pipeline stage wall-clock and parallel CPU breakdown.
#[derive(Clone, Copy, Debug, Default)]
pub struct StageTimings {
    /// File read / stream buffering wall time (milliseconds).
    pub io_read_ms: f64,
    /// NDJSON / `.olean` / `.leanker` parsing and DAG interning time (milliseconds).
    pub parse_intern_ms: f64,
    /// Monotonic causal and universe well-formedness check time (milliseconds).
    pub wf_check_ms: f64,
    /// Serial inductive/quotient admission or eager verification time (milliseconds).
    pub inductive_serial_ms: f64,
    /// `Environment::seal_shared` freeze time (milliseconds).
    pub seal_ms: f64,
    /// Parallel worker verification wall-clock time (milliseconds).
    pub parallel_wall_ms: f64,
    /// Sum of active parallel worker CPU durations (milliseconds).
    pub parallel_cpu_ms: f64,
    /// Shortest active worker duration (milliseconds).
    pub worker_min_ms: f64,
    /// Longest active worker duration (milliseconds).
    pub worker_max_ms: f64,
    /// Number of parallel worker slots used.
    pub workers_used: usize,
    /// Total end-to-end wall-clock duration (milliseconds).
    pub total_wall_ms: f64,
}

/// Sealed environment arena geometry captured after ingestion.
#[derive(Clone, Copy, Debug, Default)]
pub struct ArenaStats {
    /// Unique interned hierarchical names.
    pub unique_names: usize,
    /// Unique interned universe level terms.
    pub unique_levels: usize,
    /// Unique hash-consed base expression nodes (`16 B` each + `8 B` mask).
    pub base_expr_nodes: usize,
    /// Total admitted constants (including constructors and recursors).
    pub constants: usize,
    /// Total declarations verified by parallel workers.
    pub deferred_decls: usize,
}

/// Per-declaration verification hotspot entry.
#[derive(Clone, Debug)]
pub struct DeclHotspot {
    /// Fully qualified declaration name.
    pub name: String,
    /// Parent namespace prefix (`"<root>"` for top-level names).
    pub namespace: String,
    /// Declaration category (`"thm"`, `"def"`, `"ind"`, `"opaque"`, `"axiom"`).
    pub kind: &'static str,
    /// Wall-clock verification latency on its worker (microseconds).
    pub elapsed_us: u64,
    /// Reduction steps executed while checking this declaration.
    pub reduction_steps: u64,
    /// `is_def_eq` calls executed while checking this declaration.
    pub def_eq_calls: u64,
    /// Explicit substitution closures materialized into `ExprArena`.
    pub subst_materialized: u64,
}

/// Aggregated namespace verification cost entry.
#[derive(Clone, Debug)]
pub struct NamespaceHotspot {
    /// Namespace prefix.
    pub namespace: String,
    /// Cumulative worker CPU milliseconds across declarations in this namespace.
    pub total_ms: f64,
    /// Number of verified declarations in this namespace.
    pub decl_count: usize,
}

/// Complete structured performance report emitted when profiling is enabled.
#[derive(Clone, Debug, Default)]
pub struct PerfReport {
    /// Pipeline stage timings and parallel efficiency metrics.
    pub stages: StageTimings,
    /// Sealed arena cardinality and memory geometry.
    pub arena: ArenaStats,
    /// Aggregated kernel reduction and cache counters across all threads.
    pub counters: TcCounters,
    /// Top-N slowest individual declarations (`elapsed_us` descending).
    pub hotspots: Vec<DeclHotspot>,
    /// Top-10 heaviest namespaces (`total_ms` descending).
    pub namespaces: Vec<NamespaceHotspot>,
}

fn pct(part: u64, whole: u64) -> f64 {
    if whole == 0 {
        0.0
    } else {
        (part as f64 * 100.0) / (whole as f64)
    }
}

fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl PerfReport {
    /// Formats a concise human-readable multi-section profile table for CLI output.
    pub fn format_human(&self) -> String {
        let s = &self.stages;
        let tot = s.total_wall_ms.max(0.001);
        let eff_par = if s.parallel_wall_ms > 0.001 {
            s.parallel_cpu_ms / s.parallel_wall_ms
        } else {
            1.0
        };
        let mean_w = if s.workers_used > 0 {
            s.parallel_cpu_ms / (s.workers_used as f64)
        } else {
            0.0
        };
        let imbalance = if mean_w > 0.001 {
            s.worker_max_ms / mean_w
        } else {
            1.0
        };
        let c = &self.counters;
        let a = &self.arena;
        let expr_mb = (a.base_expr_nodes as f64 * 24.0) / (1024.0 * 1024.0);

        let mut out = String::with_capacity(2048);
        out.push_str(&format!(
            "  [Profile] Stages (total {:.2} ms):\n\
             \x20   io+parse+intern : {:8.2} ms ({:5.1}%)  [io {:.2} ms]\n\
             \x20   wf_monotonic    : {:8.2} ms ({:5.1}%)\n\
             \x20   inductive_serial: {:8.2} ms ({:5.1}%)\n\
             \x20   seal_shared     : {:8.2} ms ({:5.1}%)\n\
             \x20   parallel_verify : {:8.2} ms ({:5.1}%)  [cpu {:.2} ms | {:.2}x / {}w | min {:.1}..max {:.1} ms | skew {:.2}x]\n",
            s.total_wall_ms,
            s.io_read_ms + s.parse_intern_ms,
            (s.io_read_ms + s.parse_intern_ms) * 100.0 / tot,
            s.io_read_ms,
            s.wf_check_ms,
            s.wf_check_ms * 100.0 / tot,
            s.inductive_serial_ms,
            s.inductive_serial_ms * 100.0 / tot,
            s.seal_ms,
            s.seal_ms * 100.0 / tot,
            s.parallel_wall_ms,
            s.parallel_wall_ms * 100.0 / tot,
            s.parallel_cpu_ms,
            eff_par,
            s.workers_used,
            s.worker_min_ms,
            s.worker_max_ms,
            imbalance,
        ));
        out.push_str(&format!(
            "  [Profile] Arena: {} names | {} levels | {} base exprs ({:.1} MiB) | {} consts | {} parallel decls\n",
            a.unique_names, a.unique_levels, a.base_expr_nodes, expr_mb, a.constants, a.deferred_decls
        ));
        out.push_str(&format!(
            "  [Profile] Kernel Counters:\n\
             \x20   whnf   : {:10} calls | {:10} cache hits ({:5.1}%)\n\
             \x20   steps  : {:10} total | beta {} | delta {} | iota {} | zeta {} | proj {} | nat {}\n\
             \x20   def_eq : {:10} calls | {:10} cache hits ({:5.1}%) | proof_irrel {}\n\
             \x20   infer  : {:10} calls | {:10} cache hits ({:5.1}%)\n\
             \x20   subst  : {:10} materialized | {} quota resets\n",
            c.whnf_calls,
            c.whnf_cache_hits,
            pct(c.whnf_cache_hits, c.whnf_calls),
            c.total_reduction_steps(),
            c.beta_steps,
            c.delta_steps,
            c.iota_steps,
            c.zeta_steps,
            c.proj_steps,
            c.nat_evals,
            c.def_eq_calls,
            c.def_eq_cache_hits,
            pct(c.def_eq_cache_hits, c.def_eq_calls),
            c.proof_irrel_hits,
            c.infer_calls,
            c.infer_cache_hits,
            pct(c.infer_cache_hits, c.infer_calls),
            c.subst_materialized,
            c.overlay_quota_resets,
        ));
        if !self.hotspots.is_empty() {
            out.push_str(&format!(
                "  [Profile] Top {} Slowest Declarations:\n",
                self.hotspots.len()
            ));
            for (idx, h) in self.hotspots.iter().enumerate() {
                out.push_str(&format!(
                    "    {:2}. {:8.2} ms  [{:4}] {:44} (steps={}, def_eq={}, subst={})\n",
                    idx + 1,
                    h.elapsed_us as f64 / 1000.0,
                    h.kind,
                    h.name,
                    h.reduction_steps,
                    h.def_eq_calls,
                    h.subst_materialized,
                ));
            }
        }
        if !self.namespaces.is_empty() {
            out.push_str("  [Profile] Top Namespaces by Worker CPU:\n");
            for (idx, ns) in self.namespaces.iter().enumerate() {
                out.push_str(&format!(
                    "    {:2}. {:8.2} ms  ({:5} decls)  {}\n",
                    idx + 1,
                    ns.total_ms,
                    ns.decl_count,
                    ns.namespace,
                ));
            }
        }
        out
    }

    /// Serializes this [`PerfReport`] as a compact JSON object string.
    pub fn to_json(&self) -> String {
        let s = &self.stages;
        let a = &self.arena;
        let c = &self.counters;
        let hs: Vec<String> = self
            .hotspots
            .iter()
            .map(|h| {
                format!(
                    "{{\"name\":{},\"namespace\":{},\"kind\":{},\"elapsedMs\":{:.3},\"steps\":{},\"defEqCalls\":{},\"substMaterialized\":{}}}",
                    json_esc(&h.name),
                    json_esc(&h.namespace),
                    json_esc(h.kind),
                    h.elapsed_us as f64 / 1000.0,
                    h.reduction_steps,
                    h.def_eq_calls,
                    h.subst_materialized,
                )
            })
            .collect();
        let ns: Vec<String> = self
            .namespaces
            .iter()
            .map(|n| {
                format!(
                    "{{\"namespace\":{},\"cpuMs\":{:.3},\"decls\":{}}}",
                    json_esc(&n.namespace),
                    n.total_ms,
                    n.decl_count,
                )
            })
            .collect();
        format!(
            "{{\"stages\":{{\"ioReadMs\":{:.3},\"parseInternMs\":{:.3},\"wfCheckMs\":{:.3},\"inductiveSerialMs\":{:.3},\"sealMs\":{:.3},\"parallelWallMs\":{:.3},\"parallelCpuMs\":{:.3},\"workerMinMs\":{:.3},\"workerMaxMs\":{:.3},\"workersUsed\":{},\"totalWallMs\":{:.3}}},\"arena\":{{\"uniqueNames\":{},\"uniqueLevels\":{},\"baseExprNodes\":{},\"constants\":{},\"deferredDecls\":{}}},\"counters\":{{\"whnfCalls\":{},\"whnfCacheHits\":{},\"betaSteps\":{},\"deltaSteps\":{},\"iotaSteps\":{},\"zetaSteps\":{},\"projSteps\":{},\"natEvals\":{},\"defEqCalls\":{},\"defEqCacheHits\":{},\"proofIrrelHits\":{},\"inferCalls\":{},\"inferCacheHits\":{},\"substMaterialized\":{},\"overlayQuotaResets\":{}}},\"hotspots\":[{}],\"namespaces\":[{}]}}",
            s.io_read_ms,
            s.parse_intern_ms,
            s.wf_check_ms,
            s.inductive_serial_ms,
            s.seal_ms,
            s.parallel_wall_ms,
            s.parallel_cpu_ms,
            s.worker_min_ms,
            s.worker_max_ms,
            s.workers_used,
            s.total_wall_ms,
            a.unique_names,
            a.unique_levels,
            a.base_expr_nodes,
            a.constants,
            a.deferred_decls,
            c.whnf_calls,
            c.whnf_cache_hits,
            c.beta_steps,
            c.delta_steps,
            c.iota_steps,
            c.zeta_steps,
            c.proj_steps,
            c.nat_evals,
            c.def_eq_calls,
            c.def_eq_cache_hits,
            c.proof_irrel_hits,
            c.infer_calls,
            c.infer_cache_hits,
            c.subst_materialized,
            c.overlay_quota_resets,
            hs.join(","),
            ns.join(","),
        )
    }
}
