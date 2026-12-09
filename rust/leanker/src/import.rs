// SPDX-License-Identifier: BSD-2-Clause

//! Zero-staging `flexser` NDJSON & binary `.leanker` columnar importer and
//! parallel multi-worker declaration verifier.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;
use unipar::UnifiedRuntime;
use unipar::prelude::*;

use flexser::{
    ColumnFrameReader, ColumnFrameWriter, Error as SerError, ErrorCode, JsonCursor,
    for_each_ndjson_line, split_ndjson_chunks,
};
use stria::FlatMap;

use crate::env::{
    ConstantInfo, DeclKind, Environment, KernelError, RecRule, Reducibility, Safety, WfCache,
};
use crate::expr::{BinderInfo, ExprId};
use crate::induct::{
    DeferredInductive, RawCtor, RawIndType, RawRec, check_and_add_quot, has_dup_names,
    try_admit_inductive_deferred, verify_inductive_deferred,
};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::NatLit;
use crate::perf::{
    ArenaStats, DeclHotspot, NamespaceHotspot, PerfReport, StageTimings, TcCounters,
};
use crate::tc::WorkerTcSession;

/// Binary magic header for `.leanker` columnar environment frames.
pub const LEANKER_MAGIC: [u8; 4] = *b"LNKR";
const LEANKER_VERSION: u32 = 1;
const SEC_PAYLOAD: u32 = 1;

/// Configuration for [`check_ndjson`] and [`check_leanker_frame`].
#[derive(Clone, Debug, Default)]
pub struct CheckOptions {
    /// Number of parallel worker threads (`0` = auto-detect available CPU cores).
    pub jobs: usize,
    /// Optional whitelist of allowed axioms (when `Some`, using any unlisted axiom rejects).
    pub allowed_axioms: Option<Vec<String>>,
    /// Constants that must be proved/defined as `Safe` non-axiom declarations.
    pub required_constants: Vec<String>,
    /// Collect end-to-end stage timings, arena footprint, and worker reduction counters.
    pub profile: bool,
    /// Number of slowest declarations to record when `profile` is enabled (`0` = default 15).
    pub profile_top: usize,
}

/// Summary returned upon successful environment verification.
#[derive(Clone, Debug)]
pub struct CheckReport {
    /// Total admitted constants (including generated constructors & recursors).
    pub constants: usize,
    /// Total top-level declarations checked.
    pub declarations: usize,
    /// Sorted list of axiom names present in the environment.
    pub axioms: Vec<String>,
    /// Structured performance breakdown when `CheckOptions::profile` is enabled.
    pub profile: Option<PerfReport>,
}

enum DeferredTask {
    Body {
        ty: ExprId,
        value: ExprId,
        require_prop_ty: bool,
    },
    Axiom {
        ty: ExprId,
    },
    Inductive(Box<DeferredInductive>),
}

struct DeferredBody {
    decl_index: usize,
    order_ceiling: u32,
    name: NameId,
    weight_hint: u32,
    task: DeferredTask,
}

#[derive(Default)]
struct ExportIdTable {
    dense: Vec<u32>,
    sparse: FlatMap<u64, u32>,
}

impl ExportIdTable {
    const DENSE_LIMIT: u64 = 128_000_000;
    const EMPTY: u32 = u32::MAX;

    #[inline]
    fn insert(&mut self, key: u64, val: u32) -> bool {
        debug_assert_ne!(val, Self::EMPTY);
        if key < Self::DENSE_LIMIT {
            let idx = key as usize;
            if idx >= self.dense.len() {
                self.dense.resize(idx + 1, Self::EMPTY);
            }
            if self.dense[idx] != Self::EMPTY {
                return false;
            }
            self.dense[idx] = val;
            true
        } else {
            if self.sparse.contains_key(&key) {
                return false;
            }
            self.sparse.insert(key, val);
            true
        }
    }

    #[inline]
    fn get(&self, key: u64) -> Option<u32> {
        if key < Self::DENSE_LIMIT {
            self.dense
                .get(key as usize)
                .copied()
                .filter(|&x| x != Self::EMPTY)
        } else {
            self.sparse.get(&key).copied()
        }
    }
}

/// Incremental importer state holding export ID tables across streaming sessions (`--serve`).
pub struct ImporterSession {
    /// Verified kernel environment.
    pub env: Environment,
    name_map: ExportIdTable,
    level_map: ExportIdTable,
    expr_map: ExportIdTable,
    wf_cache: WfCache,
    decl_count: usize,
    pool: Option<(usize, Arc<UnifiedRuntime>)>,
    track_profile: bool,
    wf_ns: u64,
    ind_serial_ns: u64,
}

impl Default for ImporterSession {
    fn default() -> Self {
        Self::new()
    }
}

impl ImporterSession {
    /// Creates a fresh [`ImporterSession`] seeded with `in:0 = Anon` and `il:0 = Zero`.
    #[inline]
    pub fn new() -> Self {
        Self::with_capacities(4096, 4096)
    }

    /// Creates a fresh [`ImporterSession`] pre-sized for `unique_cap` unique AST nodes
    /// and `export_id_cap` raw export expression IDs.
    pub fn with_capacities(unique_cap: usize, export_id_cap: usize) -> Self {
        let env = Environment::with_expr_capacity(unique_cap);
        let mut name_map = ExportIdTable::default();
        let _ = name_map.insert(0, 0);
        let mut level_map = ExportIdTable::default();
        let _ = level_map.insert(0, LevelArena::ZERO);
        let mut expr_map = ExportIdTable::default();
        let mut wf_cache = WfCache::new();
        if export_id_cap > 65_536 {
            let capped_id = export_id_cap.min(ExportIdTable::DENSE_LIMIT as usize);
            let capped_uniq = unique_cap.min(ExportIdTable::DENSE_LIMIT as usize);
            expr_map.dense.reserve_exact(capped_id);
            name_map.dense.reserve_exact((capped_id / 32).max(4096));
            wf_cache.reserve_exact_nodes(capped_uniq);
        }
        Self {
            env,
            name_map,
            level_map,
            expr_map,
            wf_cache,
            decl_count: 0,
            pool: None,
            track_profile: false,
            wf_ns: 0,
            ind_serial_ns: 0,
        }
    }

    #[inline]
    fn check_wf_profiled(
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

    fn ensure_pool(&mut self, workers: usize) -> Arc<UnifiedRuntime> {
        if let Some((w, ref rt)) = self.pool
            && w == workers
        {
            return Arc::clone(rt);
        }
        let rt = UnifiedRuntime::new(workers);
        self.pool = Some((workers, Arc::clone(&rt)));
        rt
    }

    fn resolve_name(&self, raw: u64) -> Result<NameId, KernelError> {
        self.name_map
            .get(raw)
            .ok_or_else(|| KernelError::new(None, format!("unknown export name id {raw}")))
    }

    fn resolve_level(&self, raw: u64) -> Result<LevelId, KernelError> {
        self.level_map
            .get(raw)
            .ok_or_else(|| KernelError::new(None, format!("unknown export level id {raw}")))
    }

    fn resolve_expr(&self, raw: u64) -> Result<ExprId, KernelError> {
        self.expr_map
            .get(raw)
            .ok_or_else(|| KernelError::new(None, format!("unknown export expr id {raw}")))
    }

    /// Releases export ID lookup tables and well-formedness cache memory after ingestion.
    pub fn clear_tables(&mut self) {
        self.name_map = ExportIdTable::default();
        self.level_map = ExportIdTable::default();
        self.expr_map = ExportIdTable::default();
        self.wf_cache = WfCache::new();
    }

    fn finish_checks_timed(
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
        let par_stats = if workers <= 1 || deferred.len() < 2 {
            run_deferred_serial(&self.env, deferred, opts.profile, top_k)?
        } else {
            let rt = self.ensure_pool(workers);
            run_deferred_checks(&self.env, deferred, workers, &rt, opts.profile, top_k)?
        };
        let parallel_wall_ms = t_par.elapsed().as_secs_f64() * 1000.0;

        let axioms = self.env.axiom_names();
        if let Some(ref allowed) = opts.allowed_axioms {
            for ax in &axioms {
                if !allowed.iter().any(|a| a == ax) {
                    return Err(KernelError::new(
                        Some(ax.clone()),
                        "unauthorized axiom used outside manifest whitelist",
                    ));
                }
            }
        }
        for req in &opts.required_constants {
            let nid = self.env.names.parse_dotted(req);
            match self.env.get(nid) {
                Some(info)
                    if info.safety == Safety::Safe && !matches!(info.kind, DeclKind::Axiom) => {}
                Some(_) => {
                    return Err(KernelError::new(
                        Some(req.clone()),
                        "required constant must be a Safe non-axiom definition or theorem",
                    ));
                }
                None => {
                    return Err(KernelError::new(
                        Some(req.clone()),
                        "required constant missing from verified environment",
                    ));
                }
            }
        }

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

    /// Streams and verifies an NDJSON buffer into `self.env` using `opts`.
    pub fn ingest_ndjson(
        &mut self,
        ndjson: &[u8],
        opts: &CheckOptions,
    ) -> Result<CheckReport, KernelError> {
        let t_total = Instant::now();
        self.track_profile = opts.profile;
        self.wf_ns = 0;
        self.ind_serial_ns = 0;
        let mut scratch = Vec::with_capacity(256);
        let mut deferred: Vec<DeferredBody> = Vec::new();
        let mut kernel_err: Option<KernelError> = None;

        let parse_res = for_each_ndjson_line(ndjson, &mut scratch, |_line_no, cur| {
            if let Err(e) = self.ingest_record(cur, &mut deferred) {
                kernel_err = Some(e);
                return Err(SerError::new(ErrorCode::InvalidSyntax, cur.position()));
            }
            Ok(())
        });

        if let Some(ke) = kernel_err {
            return Err(ke);
        }
        if let Err(se) = parse_res {
            return Err(KernelError::new(
                None,
                format!("malformed NDJSON export: {se}"),
            ));
        }

        let ingest_total_ns = t_total.elapsed().as_nanos() as u64;
        let sub_ns = self.wf_ns.saturating_add(self.ind_serial_ns);
        let parse_ns = ingest_total_ns.saturating_sub(sub_ns);
        self.finish_checks_timed(&deferred, opts, 0, parse_ns, t_total)
    }
    fn ingest_record(
        &mut self,
        cur: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut rec_in: Option<u64> = None;
        let mut name_built: Option<NameId> = None;
        let mut name_num: Option<(u64, u64)> = None;
        let mut rec_il: Option<u64> = None;
        let mut lvl_succ: Option<u64> = None;
        let mut lvl_param: Option<u64> = None;
        let mut lvl_max: Option<(u64, u64)> = None;
        let mut lvl_imax: Option<(u64, u64)> = None;
        let mut rec_ie: Option<u64> = None;
        let mut expr_built: Option<ExprId> = None;
        let mut inner_err: Option<KernelError> = None;

        let ser_res = cur.read_object(|key, c| match key {
            "meta" => c.skip_value(),
            "in" => {
                rec_in = Some(c.read_u64()?);
                Ok(())
            }
            "str" => {
                let mut pre: Option<u64> = None;
                let mut deferred_s: Option<String> = None;
                let mut built: Option<NameId> = None;
                c.read_object(|k2, c2| match k2 {
                    "pre" => {
                        let p_raw = c2.read_u64()?;
                        pre = Some(p_raw);
                        if let Some(ref ds) = deferred_s {
                            match self.resolve_name(p_raw) {
                                Ok(p_id) => built = Some(self.env.names.mk_str(p_id, ds)),
                                Err(ke) => return fail_ser(c2, &mut inner_err, ke),
                            }
                        }
                        Ok(())
                    }
                    "str" => {
                        let js = c2.read_str()?;
                        if let Some(p_raw) = pre {
                            match self.resolve_name(p_raw) {
                                Ok(p_id) => built = Some(self.env.names.mk_str(p_id, js.as_str())),
                                Err(ke) => return fail_ser(c2, &mut inner_err, ke),
                            }
                        } else {
                            deferred_s = Some(js.as_str().to_owned());
                        }
                        Ok(())
                    }
                    _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                })?;
                name_built = Some(
                    built.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                );
                Ok(())
            }
            "num" => {
                let mut pre = None;
                let mut num = None;
                c.read_object(|k2, c2| match k2 {
                    "pre" => {
                        pre = Some(c2.read_u64()?);
                        Ok(())
                    }
                    "i" => {
                        num = Some(c2.read_u64()?);
                        Ok(())
                    }
                    _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                })?;
                name_num = Some((
                    pre.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                    num.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                ));
                Ok(())
            }
            "il" => {
                rec_il = Some(c.read_u64()?);
                Ok(())
            }
            "succ" => {
                lvl_succ = Some(c.read_u64()?);
                Ok(())
            }
            "param" => {
                lvl_param = Some(c.read_u64()?);
                Ok(())
            }
            "max" => {
                lvl_max = Some(read_u64_pair(c)?);
                Ok(())
            }
            "imax" => {
                lvl_imax = Some(read_u64_pair(c)?);
                Ok(())
            }
            "ie" => {
                rec_ie = Some(c.read_u64()?);
                Ok(())
            }
            "bvar" => {
                expr_built = Some(self.env.exprs.mk_bvar(c.read_u32()?));
                Ok(())
            }
            "sort" => {
                let raw_u = c.read_u64()?;
                match self.resolve_level(raw_u) {
                    Ok(u) => {
                        expr_built = Some(self.env.exprs.mk_sort(&self.env.levels, u));
                        Ok(())
                    }
                    Err(ke) => fail_ser(c, &mut inner_err, ke),
                }
            }
            "natVal" => {
                let s = c.read_str()?;
                match NatLit::from_decimal_str(s.as_str()) {
                    Some(nl) => {
                        expr_built = Some(self.env.exprs.intern_nat(nl));
                        Ok(())
                    }
                    None => fail_ser(
                        c,
                        &mut inner_err,
                        KernelError::new(None, "invalid natVal decimal string"),
                    ),
                }
            }
            "strVal" => {
                let s = c.read_str()?;
                expr_built = Some(self.env.exprs.intern_str(s.as_str()));
                Ok(())
            }
            "const" => match self.parse_expr_const(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "app" => match self.parse_expr_app(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "lam" => match self.parse_expr_binder(c, false) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "forallE" => match self.parse_expr_binder(c, true) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "letE" => match self.parse_expr_let(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "proj" => match self.parse_expr_proj(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "axiom" => {
                self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_axiom(c2, deferred))
            }
            "opaque" => {
                self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_opaque(c2, deferred))
            }
            "thm" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_thm(c2, deferred)),
            "def" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_def(c2, deferred)),
            "quot" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_quot(c2)),
            "inductive" => {
                self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_inductive(c2, deferred))
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
        });

        if let Some(ke) = inner_err {
            return Err(ke);
        }
        if let Err(se) = ser_res {
            return Err(KernelError::new(None, format!("JSON syntax error: {se}")));
        }

        if let Some(id) = rec_in {
            if id == 0 {
                return Err(KernelError::new(
                    None,
                    "cannot redefine anonymous name id 0",
                ));
            }
            let nid = if let Some(built) = name_built {
                built
            } else if let Some((pre_raw, num)) = name_num {
                let pre = self.resolve_name(pre_raw)?;
                self.env.names.mk_num(pre, num)
            } else {
                return Err(KernelError::new(None, "incomplete `in` record"));
            };
            if !self.name_map.insert(id, nid) {
                return Err(KernelError::new(
                    None,
                    format!("duplicate export name id {id}"),
                ));
            }
        } else if let Some(id) = rec_il {
            if id == 0 {
                return Err(KernelError::new(None, "cannot redefine zero level id 0"));
            }
            let lid = if let Some(u_raw) = lvl_succ {
                let u = self.resolve_level(u_raw)?;
                self.env.levels.mk_succ(u)
            } else if let Some(p_raw) = lvl_param {
                let p = self.resolve_name(p_raw)?;
                if p == 0 {
                    return Err(KernelError::new(None, "anonymous universe parameter"));
                }
                self.env.levels.mk_param(p)
            } else if let Some((a_raw, b_raw)) = lvl_max {
                let a = self.resolve_level(a_raw)?;
                let b = self.resolve_level(b_raw)?;
                self.env.levels.mk_max(a, b)
            } else if let Some((a_raw, b_raw)) = lvl_imax {
                let a = self.resolve_level(a_raw)?;
                let b = self.resolve_level(b_raw)?;
                self.env.levels.mk_imax(a, b)
            } else {
                return Err(KernelError::new(None, "incomplete `il` record"));
            };
            if !self.level_map.insert(id, lid) {
                return Err(KernelError::new(
                    None,
                    format!("duplicate export level id {id}"),
                ));
            }
        } else if let Some(id) = rec_ie {
            let eid = expr_built.ok_or_else(|| KernelError::new(None, "incomplete `ie` record"))?;
            if !self.expr_map.insert(id, eid) {
                return Err(KernelError::new(
                    None,
                    format!("duplicate export expr id {id}"),
                ));
            }
        }
        Ok(())
    }

    fn wrap_decl_parse<'de, 's>(
        &mut self,
        c: &mut JsonCursor<'de, 's>,
        inner_err: &mut Option<KernelError>,
        f: impl FnOnce(&mut Self, &mut JsonCursor<'de, 's>) -> Result<(), KernelError>,
    ) -> flexser::Result<()> {
        match f(self, c) {
            Ok(()) => {
                self.decl_count += 1;
                Ok(())
            }
            Err(ke) => fail_ser(c, inner_err, ke),
        }
    }
    fn parse_expr_const(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut us = Vec::new();
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "us" => c2.read_array(|c3| match self.resolve_level(c3.read_u64()?) {
                Ok(u) => {
                    us.push(u);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
        let n = name.ok_or_else(|| KernelError::new(None, "missing const.name"))?;
        Ok(self.env.exprs.mk_const(&self.env.levels, n, &us))
    }

    fn parse_expr_app(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<ExprId, KernelError> {
        let mut func = None;
        let mut arg = None;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "fn" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    func = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "arg" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    arg = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
        Ok(self.env.exprs.mk_app(
            func.ok_or_else(|| KernelError::new(None, "missing app.fn"))?,
            arg.ok_or_else(|| KernelError::new(None, "missing app.arg"))?,
        ))
    }

    fn parse_expr_binder(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        is_pi: bool,
    ) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut ty = None;
        let mut body = None;
        let mut bi = BinderInfo::Default;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "body" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    body = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "binderInfo" => {
                bi = match c2.read_str()?.as_str() {
                    "default" => BinderInfo::Default,
                    "implicit" => BinderInfo::Implicit,
                    "strictImplicit" => BinderInfo::StrictImplicit,
                    "instImplicit" => BinderInfo::InstImplicit,
                    _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                };
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
        let n = name.unwrap_or(0);
        let t = ty.ok_or_else(|| KernelError::new(None, "missing binder.type"))?;
        let b = body.ok_or_else(|| KernelError::new(None, "missing binder.body"))?;
        Ok(if is_pi {
            self.env.exprs.mk_pi(n, bi, t, b)
        } else {
            self.env.exprs.mk_lam(n, bi, t, b)
        })
    }

    fn parse_expr_let(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut ty = None;
        let mut val = None;
        let mut body = None;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "value" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    val = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "body" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    body = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "nondep" => {
                let _ = c2.read_bool()?;
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
        Ok(self.env.exprs.mk_let(
            name.unwrap_or(0),
            ty.ok_or_else(|| KernelError::new(None, "missing letE.type"))?,
            val.ok_or_else(|| KernelError::new(None, "missing letE.value"))?,
            body.ok_or_else(|| KernelError::new(None, "missing letE.body"))?,
        ))
    }

    fn parse_expr_proj(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<ExprId, KernelError> {
        let mut sname = None;
        let mut idx = None;
        let mut s = None;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "typeName" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    sname = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "idx" => {
                idx = Some(c2.read_u32()?);
                Ok(())
            }
            "struct" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    s = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
        Ok(self.env.exprs.mk_proj(
            sname.ok_or_else(|| KernelError::new(None, "missing proj.typeName"))?,
            idx.ok_or_else(|| KernelError::new(None, "missing proj.idx"))?,
            s.ok_or_else(|| KernelError::new(None, "missing proj.struct"))?,
        ))
    }

    fn read_name_array(
        &self,
        c: &mut JsonCursor<'_, '_>,
        err: &mut Option<KernelError>,
    ) -> flexser::Result<Vec<NameId>> {
        let mut out = Vec::new();
        c.read_array(|c2| match self.resolve_name(c2.read_u64()?) {
            Ok(n) => {
                out.push(n);
                Ok(())
            }
            Err(ke) => fail_ser(c2, err, ke),
        })?;
        Ok(out)
    }

    fn validate_decl_header(
        &self,
        name: NameId,
        lparams: &[NameId],
    ) -> Result<String, KernelError> {
        if name == 0 {
            return Err(KernelError::new(None, "anonymous declaration name"));
        }
        let dname = self.env.names.display(name);
        if lparams.contains(&0) || has_dup_names(lparams) {
            return Err(KernelError::new(
                Some(dname),
                "invalid or duplicate universe parameters",
            ));
        }
        Ok(dname)
    }

    fn ingest_axiom(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut unsafe_decl = false;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "isUnsafe" => {
                unsafe_decl = c2.read_bool()?;
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing axiom.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing axiom.type"))?;
        let dname = self.validate_decl_header(n, &lparams)?;
        let safety = if unsafe_decl {
            Safety::Unsafe
        } else {
            Safety::Safe
        };
        let pre_ceiling = self.env.len() as u32;
        self.check_wf_profiled(t, &lparams, safety, pre_ceiling, &[])
            .map_err(|e| KernelError::new(Some(dname.clone()), e.message))?;
        self.env.insert(ConstantInfo {
            name: n,
            level_params: lparams,
            ty: t,
            safety,
            order_id: 0,
            kind: DeclKind::Axiom,
        })?;
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling: pre_ceiling,
            name: n,
            weight_hint: t,
            task: DeferredTask::Axiom { ty: t },
        });
        Ok(())
    }

    fn ingest_opaque(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut val = None;
        let mut unsafe_decl = false;
        let mut all = Vec::new();
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "value" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    val = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "isUnsafe" => {
                unsafe_decl = c2.read_bool()?;
                Ok(())
            }
            "all" => {
                all = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing opaque.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing opaque.type"))?;
        let v = val.ok_or_else(|| KernelError::new(None, "missing opaque.value"))?;
        let dname = self.validate_decl_header(n, &lparams)?;
        let safety = if unsafe_decl {
            Safety::Unsafe
        } else {
            Safety::Safe
        };

        self.check_wf_profiled(t, &lparams, safety, u32::MAX, &[])
            .map_err(|e| KernelError::new(Some(dname.clone()), e.message))?;
        let pre_ceiling = self.env.len() as u32;
        let allowed_self = if unsafe_decl {
            if all.is_empty() { vec![n] } else { all }
        } else {
            Vec::new()
        };
        self.env.insert(ConstantInfo {
            name: n,
            level_params: lparams.clone(),
            ty: t,
            safety,
            order_id: 0,
            kind: DeclKind::Opaque,
        })?;
        let tc_ceiling = if unsafe_decl {
            self.env.len() as u32
        } else {
            pre_ceiling
        };
        self.check_wf_profiled(v, &lparams, safety, pre_ceiling, &allowed_self)
            .map_err(|e| KernelError::new(Some(dname), e.message))?;
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling: tc_ceiling,
            name: n,
            weight_hint: v,
            task: DeferredTask::Body {
                ty: t,
                value: v,
                require_prop_ty: false,
            },
        });
        Ok(())
    }

    fn ingest_thm(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut val = None;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "value" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    val = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "all" => {
                let _ = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing thm.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing thm.type"))?;
        let v = val.ok_or_else(|| KernelError::new(None, "missing thm.value"))?;
        let dname = self.validate_decl_header(n, &lparams)?;

        self.check_wf_profiled(t, &lparams, Safety::Safe, u32::MAX, &[])
            .map_err(|e| KernelError::new(Some(dname.clone()), e.message))?;
        let order_ceiling = self.env.len() as u32;
        self.env.insert(ConstantInfo {
            name: n,
            level_params: lparams.clone(),
            ty: t,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Theorem,
        })?;
        self.check_wf_profiled(v, &lparams, Safety::Safe, order_ceiling, &[])
            .map_err(|e| KernelError::new(Some(dname), e.message))?;
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling,
            name: n,
            weight_hint: v,
            task: DeferredTask::Body {
                ty: t,
                value: v,
                require_prop_ty: true,
            },
        });
        Ok(())
    }

    fn ingest_def(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut val = None;
        let mut reducibility = Reducibility::Opaque;
        let mut safety = Safety::Safe;
        let mut all = Vec::new();
        let mut err = None;

        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "value" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    val = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "hints" => {
                if c2.peek_ws()? == b'"' {
                    reducibility = match c2.read_str()?.as_str() {
                        "abbrev" => Reducibility::Abbrev,
                        "opaque" => Reducibility::Opaque,
                        _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                    };
                } else {
                    let mut h_opt = None;
                    c2.read_object(|hk, hc| match hk {
                        "regular" => {
                            h_opt = Some(hc.read_u32()?);
                            Ok(())
                        }
                        _ => Err(SerError::new(ErrorCode::InvalidSyntax, hc.position())),
                    })?;
                    let h = h_opt
                        .ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c2.position()))?;
                    reducibility = Reducibility::Regular(h);
                }
                Ok(())
            }
            "safety" => {
                safety = match c2.read_str()?.as_str() {
                    "safe" => Safety::Safe,
                    "partial" => Safety::Partial,
                    "unsafe" => Safety::Unsafe,
                    _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                };
                Ok(())
            }
            "all" => {
                all = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing def.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing def.type"))?;
        let v = val.ok_or_else(|| KernelError::new(None, "missing def.value"))?;
        let dname = self.validate_decl_header(n, &lparams)?;

        self.check_wf_profiled(t, &lparams, safety, u32::MAX, &[])
            .map_err(|e| KernelError::new(Some(dname.clone()), e.message))?;
        let pre_ceiling = self.env.len() as u32;
        let allowed_self = if safety != Safety::Safe {
            if all.is_empty() { vec![n] } else { all }
        } else {
            Vec::new()
        };
        let stored_val = if safety == Safety::Safe {
            Some(v)
        } else {
            None
        };
        let stored_red = if safety == Safety::Safe {
            reducibility
        } else {
            Reducibility::Opaque
        };
        self.env.insert(ConstantInfo {
            name: n,
            level_params: lparams.clone(),
            ty: t,
            safety,
            order_id: 0,
            kind: DeclKind::Def {
                value: stored_val,
                reducibility: stored_red,
            },
        })?;
        let tc_ceiling = if safety != Safety::Safe {
            self.env.len() as u32
        } else {
            pre_ceiling
        };
        self.check_wf_profiled(v, &lparams, safety, pre_ceiling, &allowed_self)
            .map_err(|e| KernelError::new(Some(dname), e.message))?;
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling: tc_ceiling,
            name: n,
            weight_hint: v,
            task: DeferredTask::Body {
                ty: t,
                value: v,
                require_prop_ty: false,
            },
        });
        Ok(())
    }

    fn ingest_quot(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<(), KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut kind_str = None;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "kind" => {
                kind_str = Some(c2.read_str()?.as_str().to_owned());
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing quot.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing quot.type"))?;
        let ks = kind_str.ok_or_else(|| KernelError::new(None, "missing quot.kind"))?;
        let _ = self.validate_decl_header(n, &lparams)?;
        check_and_add_quot(&mut self.env, n, lparams, t, &ks)
    }

    fn ingest_inductive(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut types = Vec::new();
        let mut ctors = Vec::new();
        let mut recs = Vec::new();
        let mut err = None;

        c.read_object(|k, c2| match k {
            "types" => c2.read_array(|c3| match self.parse_raw_ind_type(c3) {
                Ok(t) => {
                    types.push(t);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            "ctors" => c2.read_array(|c3| match self.parse_raw_ctor(c3) {
                Ok(ct) => {
                    ctors.push(ct);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            "recs" => c2.read_array(|c3| match self.parse_raw_rec(c3) {
                Ok(rc) => {
                    recs.push(rc);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let t0 = if self.track_profile {
            Some(Instant::now())
        } else {
            None
        };
        let maybe_def =
            try_admit_inductive_deferred(&mut self.env, types, ctors, recs, &mut self.wf_cache)?;
        if let Some(st) = t0 {
            self.ind_serial_ns += st.elapsed().as_nanos() as u64;
        }
        if let Some(d_ind) = maybe_def {
            let first_name = d_ind.types[0].name;
            let weight = d_ind
                .recs
                .last()
                .map_or(d_ind.types[0].ty, |r| r.ty)
                .saturating_add((d_ind.ordered_ctors.len() as u32) * 32);
            deferred.push(DeferredBody {
                decl_index: self.decl_count,
                order_ceiling: d_ind.order_ceiling,
                name: first_name,
                weight_hint: weight,
                task: DeferredTask::Inductive(Box::new(d_ind)),
            });
        }
        Ok(())
    }

    fn parse_raw_ind_type(&self, c: &mut JsonCursor<'_, '_>) -> Result<RawIndType, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut num_params = 0u32;
        let mut num_indices = 0u32;
        let mut all = Vec::new();
        let mut ctors = Vec::new();
        let mut num_nested = 0u32;
        let mut is_rec = false;
        let mut is_reflexive = false;
        let mut unsafe_decl = false;
        let mut err = None;

        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "numParams" => {
                num_params = c2.read_u32()?;
                Ok(())
            }
            "numIndices" => {
                num_indices = c2.read_u32()?;
                Ok(())
            }
            "all" => {
                all = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "ctors" => {
                ctors = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "numNested" => {
                num_nested = c2.read_u32()?;
                Ok(())
            }
            "isRec" => {
                is_rec = c2.read_bool()?;
                Ok(())
            }
            "isReflexive" => {
                is_reflexive = c2.read_bool()?;
                Ok(())
            }
            "isUnsafe" => {
                unsafe_decl = c2.read_bool()?;
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing indType.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing indType.type"))?;
        let _ = self.validate_decl_header(n, &lparams)?;
        Ok(RawIndType {
            name: n,
            level_params: lparams,
            ty: t,
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_reflexive,
            unsafe_decl,
        })
    }

    fn parse_raw_ctor(&self, c: &mut JsonCursor<'_, '_>) -> Result<RawCtor, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut induct = None;
        let mut cidx = 0u32;
        let mut num_params = 0u32;
        let mut num_fields = 0u32;
        let mut unsafe_decl = false;
        let mut err = None;

        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "induct" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    induct = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "cidx" => {
                cidx = c2.read_u32()?;
                Ok(())
            }
            "numParams" => {
                num_params = c2.read_u32()?;
                Ok(())
            }
            "numFields" => {
                num_fields = c2.read_u32()?;
                Ok(())
            }
            "isUnsafe" => {
                unsafe_decl = c2.read_bool()?;
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing ctor.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing ctor.type"))?;
        let ind = induct.ok_or_else(|| KernelError::new(None, "missing ctor.induct"))?;
        let _ = self.validate_decl_header(n, &lparams)?;
        Ok(RawCtor {
            name: n,
            level_params: lparams,
            ty: t,
            induct: ind,
            cidx,
            num_params,
            num_fields,
            unsafe_decl,
        })
    }

    fn parse_raw_rec(&self, c: &mut JsonCursor<'_, '_>) -> Result<RawRec, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut all = Vec::new();
        let mut num_params = 0u32;
        let mut num_indices = 0u32;
        let mut num_motives = 0u32;
        let mut num_minors = 0u32;
        let mut rules = Vec::new();
        let mut k_flag = false;
        let mut unsafe_decl = false;
        let mut err = None;

        c.read_object(|k, c2| match k {
            "name" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    name = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    ty = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "all" => {
                all = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "numParams" => {
                num_params = c2.read_u32()?;
                Ok(())
            }
            "numIndices" => {
                num_indices = c2.read_u32()?;
                Ok(())
            }
            "numMotives" => {
                num_motives = c2.read_u32()?;
                Ok(())
            }
            "numMinors" => {
                num_minors = c2.read_u32()?;
                Ok(())
            }
            "rules" => c2.read_array(|c3| match self.parse_rec_rule(c3) {
                Ok(r) => {
                    rules.push(r);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            "k" => {
                k_flag = c2.read_bool()?;
                Ok(())
            }
            "isUnsafe" => {
                unsafe_decl = c2.read_bool()?;
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing rec.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing rec.type"))?;
        let _ = self.validate_decl_header(n, &lparams)?;
        Ok(RawRec {
            name: n,
            level_params: lparams,
            ty: t,
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k: k_flag,
            unsafe_decl,
        })
    }

    fn parse_rec_rule(&self, c: &mut JsonCursor<'_, '_>) -> Result<RecRule, KernelError> {
        let mut ctor = None;
        let mut nfields = 0u32;
        let mut rhs = None;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "ctor" => match self.resolve_name(c2.read_u64()?) {
                Ok(n) => {
                    ctor = Some(n);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            "nfields" => {
                nfields = c2.read_u32()?;
                Ok(())
            }
            "rhs" => match self.resolve_expr(c2.read_u64()?) {
                Ok(e) => {
                    rhs = Some(e);
                    Ok(())
                }
                Err(ke) => fail_ser(c2, &mut err, ke),
            },
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
        Ok(RecRule {
            ctor: ctor.ok_or_else(|| KernelError::new(None, "missing rule.ctor"))?,
            nfields,
            rhs: rhs.ok_or_else(|| KernelError::new(None, "missing rule.rhs"))?,
        })
    }
}

fn decl_namespace(env: &Environment, name: NameId) -> NameId {
    match env.names.get(name) {
        crate::env::NameData::Anon => 0,
        crate::env::NameData::Str(p, _) | crate::env::NameData::Num(p, _) => *p,
    }
}

fn decl_kind_tag(env: &Environment, d: &DeferredBody) -> &'static str {
    match d.task {
        DeferredTask::Axiom { .. } => "axm",
        DeferredTask::Inductive(_) => "ind",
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

fn verify_one_deferred(
    worker: &mut WorkerTcSession,
    env: &Environment,
    d: &DeferredBody,
) -> Result<(), KernelError> {
    match &d.task {
        DeferredTask::Body {
            ty,
            value,
            require_prop_ty,
        } => worker
            .with_tc(env, d.order_ceiling, None, true, |tc| {
                tc.check_decl_body(*ty, *value, *require_prop_ty)
            })
            .map_err(|e| KernelError::new(Some(env.names.display(d.name)), e.message)),
        DeferredTask::Axiom { ty } => worker
            .with_tc(env, d.order_ceiling, None, true, |tc| {
                tc.ensure_type_sort(*ty).map(|_| ())
            })
            .map_err(|e| KernelError::new(Some(env.names.display(d.name)), e.message)),
        DeferredTask::Inductive(d_ind) => verify_inductive_deferred(env, worker, d_ind),
    }
}

fn resolve_worker_count(jobs: usize) -> usize {
    if jobs == 0 {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    } else {
        jobs
    }
}

#[derive(Default)]
struct ParallelRunStats {
    cpu_ms: f64,
    worker_min_ms: f64,
    worker_max_ms: f64,
    workers_used: usize,
    counters: TcCounters,
    hotspots: Vec<DeclHotspot>,
    namespaces: Vec<NamespaceHotspot>,
}

struct RawDeclTiming {
    decl_idx: usize,
    ns_id: NameId,
    elapsed_us: u64,
    steps: u64,
    def_eqs: u64,
    substs: u64,
}

fn finalize_profile_timings(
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
    raw.sort_unstable_by(|a, b| b.elapsed_us.cmp(&a.elapsed_us));
    let hotspots: Vec<DeclHotspot> = raw
        .into_iter()
        .take(top_k)
        .map(|r| {
            let d = &deferred[r.decl_idx];
            let ns_str = if r.ns_id == 0 {
                "<root>".to_owned()
            } else {
                env.names.display(r.ns_id)
            };
            DeclHotspot {
                name: env.names.display(d.name),
                namespace: ns_str,
                kind: decl_kind_tag(env, d),
                elapsed_us: r.elapsed_us,
                reduction_steps: r.steps,
                def_eq_calls: r.def_eqs,
                subst_materialized: r.substs,
            }
        })
        .collect();

    let mut ns_vec: Vec<(NameId, u64, usize)> =
        ns_acc.iter().map(|(&k, &(us, c))| (k, us, c)).collect();
    ns_vec.sort_unstable_by(|a, b| b.1.cmp(&a.1));
    let namespaces: Vec<NamespaceHotspot> = ns_vec
        .into_iter()
        .take(10)
        .map(|(nid, us, cnt)| NamespaceHotspot {
            namespace: if nid == 0 {
                "<root>".to_owned()
            } else {
                env.names.display(nid)
            },
            total_ms: us as f64 / 1000.0,
            decl_count: cnt,
        })
        .collect();
    (hotspots, namespaces)
}

fn run_deferred_serial(
    env: &Environment,
    deferred: &[DeferredBody],
    profile: bool,
    top_k: usize,
) -> Result<ParallelRunStats, KernelError> {
    let t_w = Instant::now();
    let mut worker = WorkerTcSession::new(env);
    let mut timings = if profile {
        Vec::with_capacity(deferred.len())
    } else {
        Vec::new()
    };
    for (idx, d) in deferred.iter().enumerate() {
        if profile {
            let c0 = worker.counters();
            let t0 = Instant::now();
            verify_one_deferred(&mut worker, env, d)?;
            let us = t0.elapsed().as_micros() as u64;
            let dc = worker.counters().delta_from(&c0);
            timings.push(RawDeclTiming {
                decl_idx: idx,
                ns_id: decl_namespace(env, d.name),
                elapsed_us: us,
                steps: dc.total_reduction_steps(),
                def_eqs: dc.def_eq_calls,
                substs: dc.subst_materialized,
            });
        } else {
            verify_one_deferred(&mut worker, env, d)?;
        }
    }
    let ms = t_w.elapsed().as_secs_f64() * 1000.0;
    let (hotspots, namespaces) = if profile {
        finalize_profile_timings(env, deferred, timings, top_k)
    } else {
        (Vec::new(), Vec::new())
    };
    Ok(ParallelRunStats {
        cpu_ms: ms,
        worker_min_ms: ms,
        worker_max_ms: ms,
        workers_used: 1,
        counters: worker.counters(),
        hotspots,
        namespaces,
    })
}

fn run_deferred_checks(
    env: &Environment,
    deferred: &[DeferredBody],
    workers: usize,
    rt: &UnifiedRuntime,
    profile: bool,
    top_k: usize,
) -> Result<ParallelRunStats, KernelError> {
    if deferred.is_empty() {
        return Ok(ParallelRunStats {
            workers_used: workers,
            ..ParallelRunStats::default()
        });
    }
    let mut order: Vec<usize> = (0..deferred.len()).collect();
    if deferred.len() >= workers * 8 {
        order.sort_unstable_by(|&a, &b| {
            let nsa = decl_namespace(env, deferred[a].name);
            let nsb = decl_namespace(env, deferred[b].name);
            nsa.cmp(&nsb)
                .then_with(|| deferred[b].weight_hint.cmp(&deferred[a].weight_hint))
        });
    } else {
        order.sort_unstable_by(|&a, &b| deferred[b].weight_hint.cmp(&deferred[a].weight_hint));
    }

    // Group same-namespace declarations into cache-friendly micro-batches (<= 6),
    // then sort micro-batches LPT (heaviest max weight first) to eliminate tail stragglers.
    let micro_cap = if deferred.len() >= workers * 32 { 6 } else { 1 };
    let mut batches: Vec<(&[usize], u32, usize)> =
        Vec::with_capacity(order.len().div_ceil(micro_cap));
    let mut cur_start = 0usize;
    while cur_start < order.len() {
        let ns0 = decl_namespace(env, deferred[order[cur_start]].name);
        let mut end = cur_start + 1;
        let mut max_w = deferred[order[cur_start]].weight_hint;
        let mut min_didx = deferred[order[cur_start]].decl_index;
        while end < order.len()
            && (end - cur_start) < micro_cap
            && decl_namespace(env, deferred[order[end]].name) == ns0
        {
            let d = &deferred[order[end]];
            max_w = max_w.max(d.weight_hint);
            min_didx = min_didx.min(d.decl_index);
            end += 1;
        }
        batches.push((&order[cur_start..end], max_w, min_didx));
        cur_start = end;
    }
    batches.sort_unstable_by(|a, b| b.1.cmp(&a.1));

    let next_batch = AtomicUsize::new(0);
    let earliest_err_idx = AtomicUsize::new(usize::MAX);
    let first_err: Mutex<Option<(usize, KernelError)>> = Mutex::new(None);
    let worker_slots: Vec<usize> = (0..workers).collect();
    let per_worker_out: Mutex<Vec<(f64, TcCounters, Vec<RawDeclTiming>)>> =
        Mutex::new(Vec::with_capacity(workers));

    let _ = worker_slots
        .par_iter()
        .with_min_len(1)
        .try_for_each_on(rt, |_slot| {
            let t_worker = Instant::now();
            let mut worker = WorkerTcSession::new(env);
            let mut local_timings = Vec::new();

            loop {
                let bidx = next_batch.fetch_add(1, Ordering::Relaxed);
                if bidx >= batches.len() {
                    break;
                }
                let (slice, _, batch_min_didx) = batches[bidx];
                if batch_min_didx >= earliest_err_idx.load(Ordering::Relaxed) {
                    continue;
                }
                for &decl_idx in slice {
                    let d = &deferred[decl_idx];
                    if d.decl_index >= earliest_err_idx.load(Ordering::Relaxed) {
                        continue;
                    }
                    let res = if profile {
                        let c0 = worker.counters();
                        let t0 = Instant::now();
                        let r = verify_one_deferred(&mut worker, env, d);
                        let us = t0.elapsed().as_micros() as u64;
                        let dc = worker.counters().delta_from(&c0);
                        local_timings.push(RawDeclTiming {
                            decl_idx,
                            ns_id: decl_namespace(env, d.name),
                            elapsed_us: us,
                            steps: dc.total_reduction_steps(),
                            def_eqs: dc.def_eq_calls,
                            substs: dc.subst_materialized,
                        });
                        r
                    } else {
                        verify_one_deferred(&mut worker, env, d)
                    };
                    if let Err(ke) = res {
                        let mut guard = first_err.lock().expect("error mutex poisoned");
                        match &*guard {
                            Some((prev_idx, _)) if *prev_idx <= d.decl_index => {}
                            _ => {
                                *guard = Some((d.decl_index, ke));
                                earliest_err_idx.store(d.decl_index, Ordering::Relaxed);
                            }
                        }
                        break;
                    }
                }
            }

            let elapsed_ms = t_worker.elapsed().as_secs_f64() * 1000.0;
            per_worker_out.lock().expect("stats mutex poisoned").push((
                elapsed_ms,
                worker.counters(),
                local_timings,
            ));
            Ok::<(), ()>(())
        });

    if let Some((_, ke)) = first_err.into_inner().expect("error mutex poisoned") {
        return Err(ke);
    }

    let collected = per_worker_out.into_inner().expect("stats mutex poisoned");
    let mut stats = ParallelRunStats {
        workers_used: collected.len().max(1),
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

fn fail_ser<'de, 's>(
    c: &JsonCursor<'de, 's>,
    slot: &mut Option<KernelError>,
    err: KernelError,
) -> flexser::Result<()> {
    if slot.is_none() {
        *slot = Some(err);
    }
    Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
}

fn read_u64_pair(c: &mut JsonCursor<'_, '_>) -> flexser::Result<(u64, u64)> {
    let mut vals = Vec::with_capacity(2);
    c.read_array(|c2| {
        vals.push(c2.read_u64()?);
        Ok(())
    })?;
    if vals.len() != 2 {
        return Err(SerError::new(ErrorCode::InvalidSyntax, c.position()));
    }
    Ok((vals[0], vals[1]))
}

const SEC_RECORD_OFFSETS: u32 = 2;

/// Packs a verified `lean4export` NDJSON stream into an 8-byte aligned `.leanker`
/// columnar binary frame (`LNKR` v1) via `flexser::ColumnFrameWriter`.
pub fn pack_ndjson_to_leanker(ndjson: &[u8], opts: &CheckOptions) -> Result<Vec<u8>, KernelError> {
    let mut session = ImporterSession::new();
    let _ = session.ingest_ndjson(ndjson, opts)?;
    let workers = resolve_worker_count(opts.jobs);
    let chunks = split_ndjson_chunks(ndjson, workers * 4);

    let chunk_parts: Vec<(Vec<u8>, Vec<u32>)> = chunks
        .par_iter()
        .with_min_len(1)
        .map(|&window| {
            let mut local_bytes = Vec::with_capacity(window.len());
            let mut local_lens = Vec::new();
            for raw_line in window.split(|&b| b == b'\n') {
                let line = raw_line.strip_suffix(b"\r").unwrap_or(raw_line);
                if line.is_empty() || line.iter().all(|b| matches!(b, b' ' | b'\t')) {
                    continue;
                }
                local_bytes.extend_from_slice(line);
                local_bytes.push(b'\n');
                local_lens.push((line.len() + 1) as u32);
            }
            (local_bytes, local_lens)
        })
        .collect();

    let total_bytes: usize = chunk_parts.iter().map(|(b, _)| b.len()).sum();
    let total_recs: usize = chunk_parts.iter().map(|(_, l)| l.len()).sum();
    let _ = u32::try_from(total_bytes)
        .map_err(|_| KernelError::new(None, "leanker frame exceeds 4 GiB section limit"))?;
    let mut payload = Vec::with_capacity(total_bytes);
    let mut offsets = Vec::with_capacity(total_recs + 1);
    for (b, lens) in chunk_parts {
        let base = payload.len() as u32;
        let mut cursor = base;
        for len in lens {
            offsets.push(cursor);
            cursor += len;
        }
        payload.extend_from_slice(&b);
    }
    offsets.push(payload.len() as u32);

    let mut writer = ColumnFrameWriter::new();
    writer.add_bytes_section(SEC_PAYLOAD, total_recs as u32, payload);
    writer.add_u32_column(SEC_RECORD_OFFSETS, &offsets);
    Ok(writer.finish(LEANKER_MAGIC, LEANKER_VERSION))
}

/// Verifies a raw `lean4export` NDJSON stream in a fresh kernel environment.
pub fn check_ndjson(ndjson: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    let mut session = ImporterSession::new();
    session.ingest_ndjson(ndjson, opts)
}

/// Streams and verifies a `lean4export` NDJSON [`std::io::BufRead`] line by line,
/// releasing export ID lookup tables before sealing and parallel proof verification.
#[inline]
pub fn check_ndjson_reader(
    reader: impl std::io::BufRead,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    check_ndjson_reader_sized(reader, 0, opts)
}

/// Streams and verifies a `lean4export` NDJSON stream with an optional byte-size hint
/// to pre-size expression tables in a single allocation without doubling fragmentation.
pub fn check_ndjson_reader_sized(
    mut reader: impl std::io::BufRead,
    file_bytes_hint: u64,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    let t_total = Instant::now();
    let (unique_cap, export_id_cap) = if file_bytes_hint >= 64 * 1024 * 1024 {
        (
            ((file_bytes_hint / 82) as usize).min(64_000_000),
            ((file_bytes_hint / 54) as usize).min(96_000_000),
        )
    } else {
        (4096, 4096)
    };
    let mut session = ImporterSession::with_capacities(unique_cap, export_id_cap);
    session.track_profile = opts.profile;
    let mut deferred: Vec<DeferredBody> = Vec::new();
    let chunk_cap = if file_bytes_hint >= 8 * 1024 * 1024 {
        16 * 1024 * 1024
    } else {
        256 * 1024
    };
    let mut buf = vec![0u8; chunk_cap];
    let mut filled = 0usize;
    let mut scratch = Vec::with_capacity(256);
    let mut io_ns = 0u64;
    let mut ingest_loop_ns = 0u64;

    loop {
        if filled == buf.len() {
            buf.resize(buf.len() * 2, 0);
        }
        let t_io = Instant::now();
        let n = reader
            .read(&mut buf[filled..])
            .map_err(|e| KernelError::new(None, format!("failed reading NDJSON stream: {e}")))?;
        io_ns += t_io.elapsed().as_nanos() as u64;

        if n == 0 {
            if filled > 0 {
                let t_p = Instant::now();
                let mut kernel_err: Option<KernelError> = None;
                let parse_res = for_each_ndjson_line(&buf[..filled], &mut scratch, |_ln, cur| {
                    if let Err(e) = session.ingest_record(cur, &mut deferred) {
                        kernel_err = Some(e);
                        return Err(SerError::new(ErrorCode::InvalidSyntax, cur.position()));
                    }
                    Ok(())
                });
                ingest_loop_ns += t_p.elapsed().as_nanos() as u64;
                if let Some(ke) = kernel_err {
                    return Err(ke);
                }
                if let Err(se) = parse_res {
                    return Err(KernelError::new(
                        None,
                        format!("malformed NDJSON export: {se}"),
                    ));
                }
            }
            break;
        }

        filled += n;
        let Some(nl_pos) = buf[..filled].iter().rposition(|&b| b == b'\n') else {
            continue;
        };
        let consume = nl_pos + 1;
        let t_p = Instant::now();
        let mut kernel_err: Option<KernelError> = None;
        let parse_res = for_each_ndjson_line(&buf[..consume], &mut scratch, |_ln, cur| {
            if let Err(e) = session.ingest_record(cur, &mut deferred) {
                kernel_err = Some(e);
                return Err(SerError::new(ErrorCode::InvalidSyntax, cur.position()));
            }
            Ok(())
        });
        ingest_loop_ns += t_p.elapsed().as_nanos() as u64;
        if let Some(ke) = kernel_err {
            return Err(ke);
        }
        if let Err(se) = parse_res {
            return Err(KernelError::new(
                None,
                format!("malformed NDJSON export: {se}"),
            ));
        }
        let rem = filled - consume;
        if rem > 0 {
            buf.copy_within(consume..filled, 0);
        }
        filled = rem;
    }

    drop(buf);
    session.clear_tables();
    let sub_ns = session.wf_ns.saturating_add(session.ind_serial_ns);
    let parse_ns = ingest_loop_ns.saturating_sub(sub_ns);
    session.finish_checks_timed(&deferred, opts, io_ns, parse_ns, t_total)
}

/// Verifies a zero-copy `.leanker` binary columnar frame (`LNKR` v1).
pub fn check_leanker_frame(frame: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    let reader = ColumnFrameReader::open(frame, LEANKER_MAGIC)
        .map_err(|e| KernelError::new(None, format!("invalid .leanker columnar frame: {e}")))?;
    if reader.version() != LEANKER_VERSION {
        return Err(KernelError::new(
            None,
            format!("unsupported .leanker version {}", reader.version()),
        ));
    }
    let payload = reader
        .section_by_tag(SEC_PAYLOAD)
        .map_err(|e| KernelError::new(None, format!("missing .leanker payload section: {e}")))?;
    let offsets = reader
        .section_by_tag(SEC_RECORD_OFFSETS)
        .map_err(|e| KernelError::new(None, format!("missing .leanker offsets section: {e}")))?;
    if offsets.count != payload.count + 1 && offsets.count != payload.count {
        return Err(KernelError::new(None, "mismatched .leanker record count"));
    }
    check_ndjson(payload.bytes, opts)
}

/// Auto-detects `.leanker` binary frames (`LNKR` magic), Lean 4 `.olean` images,
/// and `lean4export` NDJSON streams.
pub fn check_bytes_auto(bytes: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    if bytes.starts_with(&LEANKER_MAGIC) {
        check_leanker_frame(bytes, opts)
    } else if flexser::is_olean_bytes(bytes) {
        crate::olean::check_olean_bytes(bytes, opts)
    } else {
        check_ndjson(bytes, opts)
    }
}
