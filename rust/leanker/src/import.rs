// SPDX-License-Identifier: BSD-2-Clause

//! Zero-staging `flexser` NDJSON & binary `.leanker` columnar importer and
//! parallel multi-worker declaration verifier.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use unipar::UnifiedRuntime;

use flexser::{
    ColumnFrameReader, ColumnFrameWriter, Error as SerError, ErrorCode, JsonCursor,
    for_each_ndjson_line, split_ndjson_chunks,
};
use stria::FlatMap;

use crate::env::{
    ConstantInfo, DeclKind, Environment, KernelError, RecRule, Reducibility, Safety, WfCache,
};
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::induct::{
    RawCtor, RawIndType, RawRec, check_and_add_inductive, check_and_add_quot, has_dup_names,
};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::NatLit;
use crate::tc::TypeChecker;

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
}

/// Carries a kernel-checked environment to the independent claim check.
pub(crate) struct VerifiedExport {
    pub(crate) env: Environment,
    pub(crate) report: CheckReport,
}

impl CheckOptions {
    pub(crate) fn report(
        &self,
        env: &Environment,
        declarations: usize,
    ) -> Result<CheckReport, KernelError> {
        if let Some(allowed) = &self.allowed_axioms {
            for id in env.axiom_ids() {
                if !allowed
                    .iter()
                    .any(|name| env.names.lookup_dotted(name) == Some(id))
                {
                    return Err(KernelError::new(
                        Some(env.names.display(id)),
                        "unauthorized axiom used outside manifest whitelist",
                    ));
                }
            }
        }
        for name in &self.required_constants {
            let info = env
                .names
                .lookup_dotted(name)
                .and_then(|id| env.get(id))
                .ok_or_else(|| {
                    KernelError::new(
                        Some(name.clone()),
                        "required constant missing from verified environment",
                    )
                })?;
            if info.safety != Safety::Safe || matches!(info.kind, DeclKind::Axiom) {
                return Err(KernelError::new(
                    Some(name.clone()),
                    "required constant must be a Safe non-axiom declaration",
                ));
            }
        }
        Ok(CheckReport {
            constants: env.len(),
            declarations,
            axioms: env.axiom_names(),
        })
    }
}

struct DeferredBody {
    decl_index: usize,
    order_ceiling: u32,
    name: NameId,
    ty: ExprId,
    value: ExprId,
    require_prop_ty: bool,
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
    rejected: bool,
    pool: Option<(usize, Arc<UnifiedRuntime>)>,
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
        Self::start(None, unique_cap, export_id_cap)
    }

    fn start(syntax: Option<&Environment>, unique_cap: usize, export_id_cap: usize) -> Self {
        let env = Environment::for_import(syntax, unique_cap);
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
            rejected: false,
            pool: None,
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

    fn finish_checks(
        &mut self,
        deferred: &[DeferredBody],
        opts: &CheckOptions,
    ) -> Result<CheckReport, KernelError> {
        self.env.seal_shared();
        let workers = resolve_worker_count(opts.jobs);
        if workers <= 1 || deferred.len() < 2 {
            let mut tc = TypeChecker::new(&self.env);
            for d in deferred {
                verify_one_deferred(&mut tc, &self.env, d)?;
            }
        } else {
            let rt = self.ensure_pool(workers);
            run_deferred_checks(&self.env, deferred, workers, &rt)?;
        }

        opts.report(&self.env, self.decl_count)
    }

    /// Starts a session with a verified NDJSON or packed export, including
    /// its export IDs, so subsequent declarations can refer to the base.
    pub fn from_base(bytes: &[u8], opts: &CheckOptions) -> Result<Self, KernelError> {
        let mut session = Self::new();
        session.ingest_batch(export_records(bytes)?, opts)?;
        Ok(session)
    }

    /// Verifies one batch against previously accepted declarations.
    /// Any error discards the entire environment. Start a new session to retry.
    pub fn ingest_ndjson(
        &mut self,
        ndjson: &[u8],
        opts: &CheckOptions,
    ) -> Result<CheckReport, KernelError> {
        if self.rejected {
            return Err(KernelError::new(
                None,
                "previous import failed, start a new session",
            ));
        }
        let result = self.ingest_batch(ndjson, opts);
        if result.is_err() {
            // Bodies are checked after insertion. Drop all provisional entries,
            // export IDs and cached facts together, including earlier batches.
            *self = Self {
                rejected: true,
                ..Self::new()
            };
        }
        result
    }

    fn ingest_batch(
        &mut self,
        ndjson: &[u8],
        opts: &CheckOptions,
    ) -> Result<CheckReport, KernelError> {
        self.ingest_batch_mode(ndjson, opts, None, false)
    }

    fn ingest_batch_mode(
        &mut self,
        ndjson: &[u8],
        opts: &CheckOptions,
        pinned: Option<&Environment>,
        oneshot: bool,
    ) -> Result<CheckReport, KernelError> {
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

        if oneshot {
            self.clear_tables();
            if !opts.required_constants.is_empty() && deferred.len() > opts.required_constants.len()
            {
                prune_deferred_cone(&self.env, &mut deferred, &opts.required_constants, pinned);
            }
        }
        self.finish_checks(&deferred, opts)
    }
    fn ingest_record(
        &mut self,
        cur: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut rec_in: Option<u64> = None;
        let mut name_str: Option<(u64, String)> = None;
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
                let mut pre = None;
                let mut s = None;
                c.read_object(|k2, c2| match k2 {
                    "pre" => {
                        pre = Some(c2.read_u64()?);
                        Ok(())
                    }
                    "str" => {
                        s = Some(c2.read_str()?.as_str().to_owned());
                        Ok(())
                    }
                    _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                })?;
                name_str = Some((
                    pre.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                    s.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                ));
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
            "axiom" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_axiom(c2)),
            "opaque" => {
                self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_opaque(c2, deferred))
            }
            "thm" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_thm(c2, deferred)),
            "def" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_def(c2, deferred)),
            "quot" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_quot(c2)),
            "inductive" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_inductive(c2)),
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
            let nid = if let Some((pre_raw, s)) = name_str {
                let pre = self.resolve_name(pre_raw)?;
                self.env.names.mk_str(pre, &s)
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

    fn validate_decl_header(&self, name: NameId, lparams: &[NameId]) -> Result<(), KernelError> {
        if name == 0 {
            return Err(KernelError::new(None, "anonymous declaration name"));
        }
        if lparams.contains(&0) || has_dup_names(lparams) {
            return Err(KernelError::new(
                Some(self.env.names.display(name)),
                "invalid or duplicate universe parameters",
            ));
        }
        Ok(())
    }

    fn ingest_axiom(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<(), KernelError> {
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
        self.validate_decl_header(n, &lparams)?;
        let safety = if unsafe_decl {
            Safety::Unsafe
        } else {
            Safety::Safe
        };
        self.env
            .check_expr_wf_monotonic(t, &lparams, safety, u32::MAX, &[], &mut self.wf_cache)
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
        self.env
            .with_transient_tc(|tc| tc.ensure_type_sort(t))
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
        self.env.insert(ConstantInfo {
            name: n,
            level_params: lparams,
            ty: t,
            safety,
            order_id: 0,
            kind: DeclKind::Axiom,
        })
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
        self.validate_decl_header(n, &lparams)?;
        let safety = if unsafe_decl {
            Safety::Unsafe
        } else {
            Safety::Safe
        };

        self.env
            .check_expr_wf_monotonic(t, &lparams, safety, u32::MAX, &[], &mut self.wf_cache)
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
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
        self.env
            .check_expr_wf_monotonic(
                v,
                &lparams,
                safety,
                pre_ceiling,
                &allowed_self,
                &mut self.wf_cache,
            )
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling: tc_ceiling,
            name: n,
            ty: t,
            value: v,
            require_prop_ty: false,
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
        self.validate_decl_header(n, &lparams)?;

        self.env
            .check_expr_wf_monotonic(t, &lparams, Safety::Safe, u32::MAX, &[], &mut self.wf_cache)
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
        let order_ceiling = self.env.len() as u32;
        self.env.insert(ConstantInfo {
            name: n,
            level_params: lparams.clone(),
            ty: t,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Theorem,
        })?;
        self.env
            .check_expr_wf_monotonic(
                v,
                &lparams,
                Safety::Safe,
                order_ceiling,
                &[],
                &mut self.wf_cache,
            )
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling,
            name: n,
            ty: t,
            value: v,
            require_prop_ty: true,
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
        self.validate_decl_header(n, &lparams)?;

        self.env
            .check_expr_wf_monotonic(t, &lparams, safety, u32::MAX, &[], &mut self.wf_cache)
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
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
        self.env
            .check_expr_wf_monotonic(
                v,
                &lparams,
                safety,
                pre_ceiling,
                &allowed_self,
                &mut self.wf_cache,
            )
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling: tc_ceiling,
            name: n,
            ty: t,
            value: v,
            require_prop_ty: false,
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
        self.validate_decl_header(n, &lparams)?;
        check_and_add_quot(&mut self.env, n, lparams, t, &ks)
    }

    fn ingest_inductive(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<(), KernelError> {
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

        check_and_add_inductive(&mut self.env, types, ctors, recs)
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
        self.validate_decl_header(n, &lparams)?;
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
        self.validate_decl_header(n, &lparams)?;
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
        self.validate_decl_header(n, &lparams)?;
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

fn verify_one_deferred(
    tc: &mut TypeChecker<'_>,
    env: &Environment,
    d: &DeferredBody,
) -> Result<(), KernelError> {
    tc.prepare_for_decl(d.order_ceiling);
    tc.check_decl_body(d.ty, d.value, d.require_prop_ty)
        .map_err(|e| KernelError::new(Some(env.names.display(d.name)), e.message))
}

fn resolve_worker_count(jobs: usize) -> usize {
    if jobs == 0 {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    } else {
        jobs
    }
}

fn run_deferred_checks(
    env: &Environment,
    deferred: &[DeferredBody],
    workers: usize,
    rt: &UnifiedRuntime,
) -> Result<(), KernelError> {
    if deferred.is_empty() {
        return Ok(());
    }
    let mut order: Vec<usize> = (0..deferred.len()).collect();
    if deferred.len() >= workers * 16 {
        order.sort_unstable_by(|&a, &b| {
            let nsa = decl_namespace(env, deferred[a].name);
            let nsb = decl_namespace(env, deferred[b].name);
            nsa.cmp(&nsb)
                .then_with(|| deferred[b].value.cmp(&deferred[a].value))
        });
    } else {
        order.sort_unstable_by(|&a, &b| deferred[b].value.cmp(&deferred[a].value));
    }

    let batch_len = (order.len() / (workers * 12)).clamp(1, 24);
    let batches: Vec<&[usize]> = order.chunks(batch_len).collect();
    let tc_pool: Mutex<Vec<TypeChecker<'_>>> = Mutex::new(Vec::with_capacity(workers));
    check_batches(rt, &batches, |batch| {
        let mut tc = tc_pool
            .lock()
            .expect("tc pool poisoned")
            .pop()
            .unwrap_or_else(|| TypeChecker::new(env));
        for &decl_idx in *batch {
            let d = &deferred[decl_idx];
            verify_one_deferred(&mut tc, env, d).map_err(|err| (d.decl_index, err))?;
        }
        tc_pool.lock().expect("tc pool poisoned").push(tc);
        Ok(())
    })
}

/// Use the caller's worker budget. Keep the lowest index among failures
/// already in flight and stop admitting work once a batch fails.
pub(crate) fn check_batches<T: Sync>(
    rt: &UnifiedRuntime,
    batches: &[T],
    check: impl Fn(&T) -> Result<(), (usize, KernelError)> + Sync,
) -> Result<(), KernelError> {
    let failed = AtomicBool::new(false);
    let first = Mutex::new(None::<(usize, KernelError)>);
    rt.parallel_for_chunks(batches.len(), |i| {
        if failed.load(Ordering::Relaxed) {
            return;
        }
        if let Err((index, error)) = check(&batches[i]) {
            failed.store(true, Ordering::Relaxed);
            let mut slot = first.lock().expect("error mutex poisoned");
            if slot.as_ref().is_none_or(|(prev, _)| index < *prev) {
                *slot = Some((index, error));
            }
        }
    });
    match first.into_inner().expect("error mutex poisoned") {
        Some((_, error)) => Err(error),
        None => Ok(()),
    }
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
    session.ingest_batch(ndjson, opts)?;
    let workers = resolve_worker_count(opts.jobs);
    let chunks = split_ndjson_chunks(ndjson, workers * 4);

    let parts: Vec<_> = chunks.iter().map(|_| OnceLock::new()).collect();
    session
        .ensure_pool(workers)
        .parallel_for_chunks(chunks.len(), |index| {
            let window = chunks[index];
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
            parts[index]
                .set((local_bytes, local_lens))
                .expect("duplicate chunk");
        });
    let chunk_parts: Vec<_> = parts
        .into_iter()
        .map(|part| part.into_inner().expect("unprocessed chunk"))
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

fn capacities_for_bytes(file_bytes_hint: u64) -> (usize, usize) {
    if file_bytes_hint >= 64 * 1024 * 1024 {
        (
            ((file_bytes_hint / 82) as usize).min(64_000_000),
            ((file_bytes_hint / 54) as usize).min(96_000_000),
        )
    } else {
        (4096, 4096)
    }
}

fn push_cone_name(nm: NameId, seen: &mut Vec<u64>, stack: &mut Vec<NameId>) {
    let i = nm as usize;
    let word = i >> 6;
    if word >= seen.len() {
        seen.resize(word + 1, 0);
    }
    let bit = 1u64 << (i & 63);
    if (seen[word] & bit) == 0 {
        seen[word] |= bit;
        stack.push(nm);
    }
}

fn push_cone_expr(eid: ExprId, seen: &mut Vec<u64>, stack: &mut Vec<ExprId>) {
    let i = eid as usize;
    let word = i >> 6;
    if word >= seen.len() {
        seen.resize(word + 1, 0);
    }
    let bit = 1u64 << (i & 63);
    if (seen[word] & bit) == 0 {
        seen[word] |= bit;
        stack.push(eid);
    }
}

fn prune_deferred_cone(
    env: &Environment,
    deferred: &mut Vec<DeferredBody>,
    required: &[String],
    pinned: Option<&Environment>,
) {
    let mut seeds = Vec::with_capacity(required.len());
    for req in required {
        let Some(nid) = env.names.lookup_dotted(req) else {
            return;
        };
        if env.get(nid).is_none() {
            return;
        }
        seeds.push(nid);
    }
    if let Some(ref_env) = pinned {
        for decl in ref_env.declarations() {
            seeds.push(decl.name);
        }
    }

    let n_names = deferred
        .iter()
        .map(|d| d.name as usize)
        .chain(seeds.iter().map(|&n| n as usize))
        .max()
        .map_or(64, |m| m + 1);
    let mut owner_decl = vec![u32::MAX; n_names];
    for (idx, d) in deferred.iter().enumerate() {
        owner_decl[d.name as usize] = idx as u32;
    }

    let mut keep_decl = vec![false; deferred.len()];
    let mut seen_const = vec![0u64; n_names.div_ceil(64)];
    let mut seen_expr = vec![0u64; env.exprs.len().div_ceil(64)];
    let mut cstack = Vec::with_capacity(1024);
    let mut estack = Vec::with_capacity(4096);

    for nm in seeds {
        push_cone_name(nm, &mut seen_const, &mut cstack);
    }

    while !cstack.is_empty() || !estack.is_empty() {
        while let Some(cname) = cstack.pop() {
            if let Some(&u) = owner_decl.get(cname as usize)
                && u != u32::MAX
                && !keep_decl[u as usize]
            {
                keep_decl[u as usize] = true;
                let d = &deferred[u as usize];
                push_cone_expr(d.ty, &mut seen_expr, &mut estack);
                push_cone_expr(d.value, &mut seen_expr, &mut estack);
            }
            if let Some(info) = env.get(cname) {
                push_cone_expr(info.ty, &mut seen_expr, &mut estack);
                match &info.kind {
                    DeclKind::Def { value: Some(v), .. } => {
                        push_cone_expr(*v, &mut seen_expr, &mut estack);
                    }
                    DeclKind::Inductive { ctors, all, .. } => {
                        for &t in all {
                            push_cone_name(t, &mut seen_const, &mut cstack);
                            if let Some(rn) = env.names.lookup_str(t, "rec") {
                                push_cone_name(rn, &mut seen_const, &mut cstack);
                            }
                        }
                        for &c in ctors {
                            push_cone_name(c, &mut seen_const, &mut cstack);
                        }
                    }
                    DeclKind::Constructor { induct, .. } => {
                        push_cone_name(*induct, &mut seen_const, &mut cstack);
                    }
                    DeclKind::Recursor { all, rules, .. } => {
                        for &t in all {
                            push_cone_name(t, &mut seen_const, &mut cstack);
                        }
                        for rl in rules {
                            push_cone_name(rl.ctor, &mut seen_const, &mut cstack);
                            push_cone_expr(rl.rhs, &mut seen_expr, &mut estack);
                        }
                    }
                    DeclKind::Quot(_) => {
                        for qn in [
                            env.wk.quot,
                            env.wk.quot_mk,
                            env.wk.quot_lift,
                            env.wk.quot_ind,
                        ] {
                            push_cone_name(qn, &mut seen_const, &mut cstack);
                        }
                        if let Some(eq_id) = env.names.lookup_str(0, "Eq") {
                            push_cone_name(eq_id, &mut seen_const, &mut cstack);
                        }
                    }
                    _ => {}
                }
            }
        }
        while let Some(eid) = estack.pop() {
            match env.exprs.kind(eid) {
                ExprKind::Const(nm, _) => push_cone_name(nm, &mut seen_const, &mut cstack),
                ExprKind::App(a, b) => {
                    push_cone_expr(a, &mut seen_expr, &mut estack);
                    push_cone_expr(b, &mut seen_expr, &mut estack);
                }
                ExprKind::Lam(_, _, a, b) => {
                    push_cone_expr(a, &mut seen_expr, &mut estack);
                    push_cone_expr(b, &mut seen_expr, &mut estack);
                }
                ExprKind::Pi(_, _, a, b) => {
                    push_cone_expr(a, &mut seen_expr, &mut estack);
                    push_cone_expr(b, &mut seen_expr, &mut estack);
                }
                ExprKind::Let(_, a, b, c) => {
                    push_cone_expr(a, &mut seen_expr, &mut estack);
                    push_cone_expr(b, &mut seen_expr, &mut estack);
                    push_cone_expr(c, &mut seen_expr, &mut estack);
                }
                ExprKind::Proj(nm, _, inner) => {
                    push_cone_name(nm, &mut seen_const, &mut cstack);
                    push_cone_expr(inner, &mut seen_expr, &mut estack);
                }
                ExprKind::NatVal(_) => push_cone_name(env.wk.nat, &mut seen_const, &mut cstack),
                ExprKind::StrVal(_) => {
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
                        push_cone_name(nm, &mut seen_const, &mut cstack);
                    }
                }
                _ => {}
            }
        }
    }

    let mut kept = Vec::with_capacity(deferred.len());
    for (idx, body) in deferred.drain(..).enumerate() {
        if keep_decl[idx] {
            kept.push(body);
        }
    }
    *deferred = kept;
}

/// Verifies a raw `lean4export` NDJSON stream in a fresh kernel environment.
pub fn check_ndjson(ndjson: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    let (unique_cap, export_id_cap) = capacities_for_bytes(ndjson.len() as u64);
    let mut session = ImporterSession::with_capacities(unique_cap, export_id_cap);
    session.ingest_batch_mode(ndjson, opts, None, true)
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
    reader: impl std::io::BufRead,
    file_bytes_hint: u64,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    Ok(load_ndjson_reader(reader, file_bytes_hint, opts, None)?.report)
}

pub(crate) fn load_ndjson_reader(
    mut reader: impl std::io::BufRead,
    file_bytes_hint: u64,
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    let (unique_cap, export_id_cap) = capacities_for_bytes(file_bytes_hint);
    let mut session = ImporterSession::start(syntax, unique_cap, export_id_cap);
    let mut deferred: Vec<DeferredBody> = Vec::new();
    let mut line = Vec::with_capacity(8192);
    let mut scratch = Vec::with_capacity(256);

    loop {
        line.clear();
        let n = reader
            .read_until(b'\n', &mut line)
            .map_err(|e| KernelError::new(None, format!("failed reading NDJSON stream: {e}")))?;
        if n == 0 {
            break;
        }
        let mut kernel_err: Option<KernelError> = None;
        let parse_res = for_each_ndjson_line(&line, &mut scratch, |_line_no, cur| {
            if let Err(e) = session.ingest_record(cur, &mut deferred) {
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
    }

    session.clear_tables();
    if !opts.required_constants.is_empty() && deferred.len() > opts.required_constants.len() {
        prune_deferred_cone(
            &session.env,
            &mut deferred,
            &opts.required_constants,
            syntax,
        );
    }
    let report = session.finish_checks(&deferred, opts)?;
    Ok(VerifiedExport {
        env: session.env,
        report,
    })
}

/// Verifies a zero-copy `.leanker` binary columnar frame (`LNKR` v1).
pub fn check_leanker_frame(frame: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    check_ndjson(frame_payload(frame)?, opts)
}

fn frame_payload(frame: &[u8]) -> Result<&[u8], KernelError> {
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
    // Early v1 frames store record starts. Current writers also append the
    // final payload length. Both encodings must match the actual line breaks.
    let count = payload.count as usize;
    let entries = offsets.count as usize;
    if reader.section_count() != 2
        || entries.checked_mul(4) != Some(offsets.bytes.len())
        || !matches!(entries.checked_sub(count), Some(0 | 1))
        || payload.bytes.len() > u32::MAX as usize
    {
        return Err(KernelError::new(None, "invalid .leanker record directory"));
    }
    let mut lines = payload.bytes.split_inclusive(|&byte| byte == b'\n');
    let mut start = 0;
    for index in 0..count {
        if offsets.read_u32(index) != Ok(start) {
            return Err(KernelError::new(None, "invalid .leanker record offset"));
        }
        let line = lines
            .next()
            .ok_or_else(|| KernelError::new(None, "missing .leanker record"))?;
        start += line.len() as u32;
    }
    if start as usize != payload.bytes.len()
        || (entries > count && offsets.read_u32(count) != Ok(start))
    {
        return Err(KernelError::new(
            None,
            "incomplete .leanker record directory",
        ));
    }
    Ok(payload.bytes)
}

/// Auto-detects `.leanker` binary frames (`LNKR` magic), Lean 4 `.olean` images,
/// and `lean4export` NDJSON streams.
pub fn check_bytes_auto(bytes: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    Ok(load_bytes(bytes, opts, None)?.report)
}

fn export_records(bytes: &[u8]) -> Result<&[u8], KernelError> {
    if bytes.starts_with(&LEANKER_MAGIC) {
        frame_payload(bytes)
    } else {
        Ok(bytes)
    }
}

pub(crate) fn load_bytes(
    bytes: &[u8],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    if flexser::is_olean_bytes(bytes) {
        return crate::olean::load_olean_bytes(bytes, opts, syntax);
    }
    let records = export_records(bytes)?;
    let (unique_cap, export_id_cap) = capacities_for_bytes(records.len() as u64);
    let mut session = ImporterSession::start(syntax, unique_cap, export_id_cap);
    let report = session.ingest_batch_mode(records, opts, syntax, true)?;
    Ok(VerifiedExport {
        env: session.env,
        report,
    })
}
