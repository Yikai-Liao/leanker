// SPDX-License-Identifier: BSD-2-Clause

//! Built-in kernel performance telemetry (`--profile` / `PerfReport`).

#[cfg(feature = "tc-stats")]
pub(crate) mod flow_idx {
    pub(crate) const EVAL_CALLS: usize = 0;
    pub(crate) const EVAL_ATOM: usize = 1;
    pub(crate) const EVAL_CLOSED_HIT: usize = 2;
    pub(crate) const EVAL_CLOSED_MISS: usize = 3;
    pub(crate) const EVAL_OPEN_EXACT_HIT: usize = 4;
    pub(crate) const EVAL_OPEN_PROJ_HIT: usize = 5;
    pub(crate) const EVAL_OPEN_MISS_ENV: usize = 6;
    pub(crate) const EVAL_OPEN_MISS_EMPTY: usize = 7;
    pub(crate) const EVAL_OPEN_MISS_CONFLICT: usize = 8;
    pub(crate) const EVAL_OTHER_OPEN_HIT: usize = 9;
    pub(crate) const EVAL_OTHER_OPEN_MISS: usize = 10;
    pub(crate) const INFER_ATOM: usize = 11;
    pub(crate) const INFER_MONO_CONST_HIT: usize = 12;
    pub(crate) const INFER_CLOSED_HIT: usize = 13;
    pub(crate) const INFER_CLOSED_MISS: usize = 14;
    pub(crate) const INFER_OPEN_EXACT_HIT: usize = 15;
    pub(crate) const INFER_OPEN_PROJ_HIT: usize = 16;
    pub(crate) const INFER_OPEN_MISS: usize = 17;
    pub(crate) const INFER_OTHER_OPEN_HIT: usize = 18;
    pub(crate) const INFER_OTHER_OPEN_MISS: usize = 19;
    pub(crate) const CHECK_TERM_CALLS: usize = 20;
    pub(crate) const CHECK_LAM_PI: usize = 21;
    pub(crate) const CHECK_PTR_EQ_HIT: usize = 22;
    pub(crate) const CHECK_DEF_EQ_ENTERED: usize = 23;
    pub(crate) const CHECK_ERR: usize = 24;
    pub(crate) const ENV_AGREE_PROBES: usize = 25;
    pub(crate) const ENV_AGREE_OK: usize = 26;
    pub(crate) const ENV_AGREE_FAIL: usize = 27;
    pub(crate) const ENV_WALK_BITS: usize = 28;
    pub(crate) const LEN: usize = 29;
}

/// Compile-time (`--features tc-stats`) Kirchhoff flow-conserved NbE boundary counters.
#[cfg(feature = "tc-stats")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowStats(
    /// Indexed Kirchhoff boundary counters.
    pub [u64; flow_idx::LEN],
);

#[cfg(feature = "tc-stats")]
impl Default for FlowStats {
    fn default() -> Self {
        Self([0; flow_idx::LEN])
    }
}

/// Compile-time (`--features tc-stats`) `ValueBank` neutral interning and cache-reset ledger.
#[cfg(feature = "tc-stats")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BankStats {
    /// `[closed, open]` `Val::Neu` hash-consing probes.
    pub neu_probes: [u64; 2],
    /// `[closed, open]` `Val::Neu` hash-consing hits.
    pub neu_hits: [u64; 2],
    /// Spine `ValId` words copied on neutral allocation misses.
    pub spine_words_copied: u64,
    /// `verdicts` clears triggered by `finish_local_consts`.
    pub verdict_clears: u64,
}

/// Per-worker kernel reduction, inference, and definitional-equality counters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TcCounters {
    /// Total `whnf_run` invocations.
    pub whnf_calls: u64,
    /// Closed/open WHNF memoization table hits.
    pub whnf_cache_hits: u64,
    /// Lambda beta-reduction steps.
    pub beta_steps: u64,
    /// Definition delta-unfolding steps.
    pub delta_steps: u64,
    /// Recursor and quotient iota-reduction steps.
    pub iota_steps: u64,
    /// Let-binding zeta-reduction steps.
    pub zeta_steps: u64,
    /// Structure projection reduction steps.
    pub proj_steps: u64,
    /// Ground `Nat` evaluator invocations producing a literal.
    pub nat_evals: u64,
    /// Total `is_def_eq` entry invocations.
    pub def_eq_calls: u64,
    /// `is_def_eq` equivalence / inequivalence cache hits.
    pub def_eq_cache_hits: u64,
    /// Proof-irrelevance short-circuits in `is_def_eq`.
    pub proof_irrel_hits: u64,
    /// Total `infer_raw` invocations.
    pub infer_calls: u64,
    /// Closed/open type-inference cache hits.
    pub infer_cache_hits: u64,
    /// Worker `32 MiB` overlay epoch resets (`prepare_for_decl`).
    pub overlay_quota_resets: u64,
    /// Compile-time Kirchhoff flow-conserved boundary counters.
    #[cfg(feature = "tc-stats")]
    pub flow: FlowStats,
    /// Compile-time `ValueBank` neutral interning and reset counters.
    #[cfg(feature = "tc-stats")]
    pub bank: BankStats,
}

impl TcCounters {
    /// Synchronizes `SavedTcState` bank counters into `self`.
    #[cfg(feature = "tc-stats")]
    #[inline]
    pub fn sync_bank(&mut self, b: &BankStats) {
        self.bank = *b;
    }

    /// Asserts exact zero-residual Kirchhoff flow conservation across NbE gates.
    #[cfg(feature = "tc-stats")]
    pub fn assert_conservation(&self) {
        use flow_idx::*;
        let f = &self.flow.0;
        let eval_sum: u64 = f[EVAL_ATOM..=EVAL_OTHER_OPEN_MISS].iter().sum();
        assert_eq!(f[EVAL_CALLS], eval_sum, "Kirchhoff eval_raw residual != 0");
        let infer_sum: u64 = f[INFER_ATOM..=INFER_OTHER_OPEN_MISS].iter().sum();
        assert_eq!(
            self.infer_calls, infer_sum,
            "Kirchhoff infer_raw residual != 0"
        );
        let chk_sum: u64 = f[CHECK_LAM_PI..=CHECK_ERR].iter().sum();
        assert_eq!(
            f[CHECK_TERM_CALLS], chk_sum,
            "Kirchhoff check_term residual != 0"
        );
        assert_eq!(f[ENV_AGREE_PROBES], f[ENV_AGREE_OK] + f[ENV_AGREE_FAIL]);
    }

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
        self.overlay_quota_resets += other.overlay_quota_resets;
        #[cfg(feature = "tc-stats")]
        {
            for (d, &s) in self.flow.0.iter_mut().zip(&other.flow.0) {
                *d += s;
            }
            for i in 0..2 {
                self.bank.neu_probes[i] += other.bank.neu_probes[i];
                self.bank.neu_hits[i] += other.bank.neu_hits[i];
            }
            self.bank.spine_words_copied += other.bank.spine_words_copied;
            self.bank.verdict_clears += other.bank.verdict_clears;
        }
    }

    /// Computes `self - base` across monotonic counters.
    #[inline]
    pub fn delta_from(&self, base: &Self) -> Self {
        #[cfg(feature = "tc-stats")]
        let (flow, bank) = (
            FlowStats(core::array::from_fn(|i| {
                self.flow.0[i].saturating_sub(base.flow.0[i])
            })),
            BankStats {
                neu_probes: core::array::from_fn(|i| {
                    self.bank.neu_probes[i].saturating_sub(base.bank.neu_probes[i])
                }),
                neu_hits: core::array::from_fn(|i| {
                    self.bank.neu_hits[i].saturating_sub(base.bank.neu_hits[i])
                }),
                spine_words_copied: self
                    .bank
                    .spine_words_copied
                    .saturating_sub(base.bank.spine_words_copied),
                verdict_clears: self
                    .bank
                    .verdict_clears
                    .saturating_sub(base.bank.verdict_clears),
            },
        );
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
            overlay_quota_resets: self
                .overlay_quota_resets
                .saturating_sub(base.overlay_quota_resets),
            #[cfg(feature = "tc-stats")]
            flow,
            #[cfg(feature = "tc-stats")]
            bank,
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

/// Escapes `s` as a double-quoted RFC 8259 JSON string literal.
pub fn json_quote(s: &str) -> String {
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
        let (c, a) = (&self.counters, &self.arena);
        let expr_mb = (a.base_expr_nodes as f64 * 24.0) / (1024.0 * 1024.0);

        let mut out = String::with_capacity(2560);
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
            "  [Profile] Kernel Counters (unified batched path):\n\
             \x20   whnf   : {:10} calls | {:10} cache hits ({:5.1}%)\n\
             \x20   steps  : {:10} total | beta {} | delta {} | iota {} | zeta {} | proj {} | nat {}\n\
             \x20   def_eq : {:10} calls | {:10} cache hits ({:5.1}%) | proof_irrel {}\n\
             \x20   infer  : {:10} calls | {:10} cache hits ({:5.1}%) | {} quota resets\n",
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
            c.overlay_quota_resets,
        ));
        #[cfg(feature = "tc-stats")]
        {
            use flow_idx::*;
            let (f, b) = (&c.flow.0, &c.bank);
            let eval_slot: u64 = f[EVAL_OPEN_EXACT_HIT..=EVAL_OPEN_MISS_CONFLICT]
                .iter()
                .sum();
            let neu_miss = (b.neu_probes[0] - b.neu_hits[0]) + (b.neu_probes[1] - b.neu_hits[1]);
            let spine_amp = if neu_miss == 0 {
                0.0
            } else {
                b.spine_words_copied as f64 / neu_miss as f64
            };
            let bits_p = if f[ENV_AGREE_PROBES] == 0 {
                0.0
            } else {
                f[ENV_WALK_BITS] as f64 / f[ENV_AGREE_PROBES] as f64
            };
            let non_lam = f[CHECK_PTR_EQ_HIT] + f[CHECK_DEF_EQ_ENTERED];
            out.push_str(&format!(
                "  [Profile] Kirchhoff Conserved NbE Gates (residual = 0):\n\
                 \x20   eval_raw   : {:10} = atom {} + closed({}/{}) + open_slot(exact {} + proj {} | miss: env {} + empty {} + col {}) + fallback({}/{})\n\
                 \x20   infer_raw  : {:10} = atom {} + mono_c {} + closed({}/{}) + open_slot(exact {} + proj {} | miss {}) + fallback({}/{})\n\
                 \x20   check_term : {:10} = lam_pi {} + ptr_eq_1cyc {} ({:.1}% of non-lam) + def_eq_entered {} + err {}\n\
                 \x20   env_agree  : {:10} = ok {} ({:.1}%) + fail {} ({:.1}%) | {:.2} live bvars/probe | eval_slot_thrash {:.1}%\n\
                 \x20   val_bank   : neu_closed {}/{} ({:.1}%) | neu_open {}/{} ({:.1}%) | {:.2} spine_words/neu_alloc | verdict_clears {}\n",
                f[EVAL_CALLS], f[EVAL_ATOM], f[EVAL_CLOSED_HIT], f[EVAL_CLOSED_HIT] + f[EVAL_CLOSED_MISS],
                f[EVAL_OPEN_EXACT_HIT], f[EVAL_OPEN_PROJ_HIT], f[EVAL_OPEN_MISS_ENV], f[EVAL_OPEN_MISS_EMPTY], f[EVAL_OPEN_MISS_CONFLICT],
                f[EVAL_OTHER_OPEN_HIT], f[EVAL_OTHER_OPEN_HIT] + f[EVAL_OTHER_OPEN_MISS],
                c.infer_calls, f[INFER_ATOM], f[INFER_MONO_CONST_HIT], f[INFER_CLOSED_HIT], f[INFER_CLOSED_HIT] + f[INFER_CLOSED_MISS],
                f[INFER_OPEN_EXACT_HIT], f[INFER_OPEN_PROJ_HIT], f[INFER_OPEN_MISS],
                f[INFER_OTHER_OPEN_HIT], f[INFER_OTHER_OPEN_HIT] + f[INFER_OTHER_OPEN_MISS],
                f[CHECK_TERM_CALLS], f[CHECK_LAM_PI], f[CHECK_PTR_EQ_HIT], pct(f[CHECK_PTR_EQ_HIT], non_lam), f[CHECK_DEF_EQ_ENTERED], f[CHECK_ERR],
                f[ENV_AGREE_PROBES], f[ENV_AGREE_OK], pct(f[ENV_AGREE_OK], f[ENV_AGREE_PROBES]),
                f[ENV_AGREE_FAIL], pct(f[ENV_AGREE_FAIL], f[ENV_AGREE_PROBES]), bits_p, pct(f[EVAL_OPEN_MISS_ENV], eval_slot),
                b.neu_hits[0], b.neu_probes[0], pct(b.neu_hits[0], b.neu_probes[0]),
                b.neu_hits[1], b.neu_probes[1], pct(b.neu_hits[1], b.neu_probes[1]),
                spine_amp, b.verdict_clears,
            ));
        }
        if !self.hotspots.is_empty() {
            out.push_str(&format!(
                "  [Profile] Top {} Slowest Declarations:\n",
                self.hotspots.len()
            ));
            for (idx, h) in self.hotspots.iter().enumerate() {
                out.push_str(&format!(
                    "    {:2}. {:8.2} ms  [{:4}] {:44} (steps={}, def_eq={})\n",
                    idx + 1,
                    h.elapsed_us as f64 / 1000.0,
                    h.kind,
                    h.name,
                    h.reduction_steps,
                    h.def_eq_calls,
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
                    ns.namespace
                ));
            }
        }
        out
    }

    /// Serializes this [`PerfReport`] as a compact JSON object string.
    pub fn to_json(&self) -> String {
        let (s, a, c) = (&self.stages, &self.arena, &self.counters);
        let hs: Vec<String> = self.hotspots.iter().map(|h| format!(
            "{{\"name\":{},\"namespace\":{},\"kind\":{},\"elapsedMs\":{:.3},\"steps\":{},\"defEqCalls\":{}}}",
            json_quote(&h.name), json_quote(&h.namespace), json_quote(h.kind), h.elapsed_us as f64 / 1000.0, h.reduction_steps, h.def_eq_calls
        )).collect();
        let ns: Vec<String> = self
            .namespaces
            .iter()
            .map(|n| {
                format!(
                    "{{\"namespace\":{},\"cpuMs\":{:.3},\"decls\":{}}}",
                    json_quote(&n.namespace),
                    n.total_ms,
                    n.decl_count
                )
            })
            .collect();
        format!(
            "{{\"stages\":{{\"ioReadMs\":{:.3},\"parseInternMs\":{:.3},\"wfCheckMs\":{:.3},\"inductiveSerialMs\":{:.3},\"sealMs\":{:.3},\"parallelWallMs\":{:.3},\"parallelCpuMs\":{:.3},\"workerMinMs\":{:.3},\"workerMaxMs\":{:.3},\"workersUsed\":{},\"totalWallMs\":{:.3}}},\"arena\":{{\"uniqueNames\":{},\"uniqueLevels\":{},\"baseExprNodes\":{},\"constants\":{},\"deferredDecls\":{}}},\"counters\":{{\"whnfCalls\":{},\"whnfCacheHits\":{},\"betaSteps\":{},\"deltaSteps\":{},\"iotaSteps\":{},\"zetaSteps\":{},\"projSteps\":{},\"natEvals\":{},\"defEqCalls\":{},\"defEqCacheHits\":{},\"proofIrrelHits\":{},\"inferCalls\":{},\"inferCacheHits\":{},\"overlayQuotaResets\":{}}},\"hotspots\":[{}],\"namespaces\":[{}]}}",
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
            c.overlay_quota_resets,
            hs.join(","),
            ns.join(",")
        )
    }
}
