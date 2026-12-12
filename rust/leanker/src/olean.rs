// SPDX-License-Identifier: BSD-2-Clause

//! Native zero-copy Lean 4 `.olean` (`v1`/`v2`/`v3` and Lean 4.35+ 3-part
//! `[.olean, .olean.server, .olean.private]`) verifier built directly over
//! [`flexser::OleanArchive`] with O(|G|) Tarjan topological sorting and
//! zero-retention worker-overlay theorem proof streaming.

use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use flexser::{
    OleanArchive, OleanConstEntry, OleanConstKind, OleanExprStep, OleanHints, OleanLevelStep,
    OleanNameStep, OleanNat, OleanQuotKind, OleanSafety,
};
use rayon::ThreadPool;
use rayon::prelude::*;
use stria::FlatMap;

use crate::env::{
    ConstantInfo, DeclKind, Environment, KernelError, RecRule, Reducibility, Safety, WfCache,
};
use crate::expr::{BinderInfo, ExprArena, ExprId};
use crate::import::{CheckOptions, CheckReport, VerifiedExport};
use crate::induct::{
    RawCtor, RawIndType, RawRec, check_and_add_inductive, check_and_add_quot, has_dup_names,
};
use crate::level::{LevelArena, LevelId, NameId};
use crate::perf::{ArenaStats, PerfReport, StageTimings, TcCounters};
use crate::syntax::{
    ANON_NAME, NameBank, NameView, NatLit, format_name, intern_dotted_name, intern_name_num,
    intern_name_str, lookup_name_num, lookup_name_str, name_view, nat_from_u32_limbs,
};
use crate::tc::TypeChecker;

struct LoadedModule {
    label: String,
    parts: Vec<Vec<u8>>,
    keep: Option<HashSet<NameId>>,
}

enum DeferredValue {
    Eager(ExprId),
    Lazy {
        mod_idx: u32,
        value_ptr: u64,
        level_params: Vec<NameId>,
        safety: Safety,
        allowed_self: Vec<NameId>,
    },
}

struct OleanDeferred {
    decl_index: usize,
    mod_idx: u32,
    wf_ceiling: u32,
    tc_ceiling: u32,
    name: NameId,
    ty: ExprId,
    payload: DeferredValue,
    require_prop_ty: bool,
}

#[derive(Default)]
struct ModuleDecodeCaches {
    names: FlatMap<u64, NameId>,
    levels: FlatMap<u64, LevelId>,
    exprs: FlatMap<u64, ExprId>,
}

#[derive(Default)]
struct WorkerDecodeScratch {
    names: FlatMap<(u32, u64), Option<NameId>>,
    levels: FlatMap<u64, LevelId>,
    exprs: FlatMap<u64, ExprId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DepSummary {
    Empty,
    One(u32),
    Two(u32, u32),
    Many,
}

impl DepSummary {
    #[inline]
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, x) | (x, Self::Empty) => x,
            (Self::Many, _) | (_, Self::Many) => Self::Many,
            (Self::One(a), Self::One(b)) => {
                if a == b {
                    Self::One(a)
                } else {
                    Self::Two(a, b)
                }
            }
            (Self::One(x), Self::Two(a, b)) | (Self::Two(a, b), Self::One(x)) => {
                if x == a || x == b {
                    Self::Two(a, b)
                } else {
                    Self::Many
                }
            }
            (Self::Two(a, b), Self::Two(c, d)) => {
                if (a == c && b == d) || (a == d && b == c) {
                    Self::Two(a, b)
                } else {
                    Self::Many
                }
            }
        }
    }
}

enum ModuleUnit {
    Single {
        name: NameId,
        entry: OleanConstEntry,
    },
    InductiveBlock {
        leader: NameId,
        expected_all: Vec<NameId>,
        inds: Vec<(NameId, OleanConstEntry)>,
        ctors: Vec<(NameId, OleanConstEntry)>,
        recs: Vec<(NameId, OleanConstEntry)>,
    },
}

#[inline]
fn ser_err(label: &str, err: flexser::Error) -> KernelError {
    KernelError::new(None, format!("malformed .olean `{label}`: {err}"))
}

#[inline]
fn decode_binder_info(raw: u8) -> Result<BinderInfo, KernelError> {
    match raw {
        0 => Ok(BinderInfo::Default),
        1 => Ok(BinderInfo::Implicit),
        2 => Ok(BinderInfo::StrictImplicit),
        3 => Ok(BinderInfo::InstImplicit),
        other => Err(KernelError::new(
            None,
            format!("invalid .olean BinderInfo tag {other}"),
        )),
    }
}

#[inline]
fn olean_nat_to_lit(n: OleanNat) -> NatLit {
    match n {
        OleanNat::Small(v) => NatLit::Small(v),
        OleanNat::Big(limbs) => nat_from_u32_limbs(&limbs),
    }
}

fn intern_name_mut(
    label: &str,
    arch: &OleanArchive<'_>,
    names: &mut NameBank,
    cache: &mut FlatMap<u64, NameId>,
    root_ptr: u64,
) -> Result<NameId, KernelError> {
    enum Seg<'a> {
        Str(&'a str),
        Num(u64),
    }
    let root_key = arch.node_key(root_ptr).map_err(|e| ser_err(label, e))?;
    if let Some(&id) = cache.get(&root_key) {
        return Ok(id);
    }
    let mut chain: Vec<(u64, Seg<'_>)> = Vec::new();
    let mut cur_ptr = root_ptr;
    let mut base_id = ANON_NAME;
    loop {
        let key = arch.node_key(cur_ptr).map_err(|e| ser_err(label, e))?;
        if let Some(&id) = cache.get(&key) {
            base_id = id;
            break;
        }
        match arch
            .read_name_step(cur_ptr)
            .map_err(|e| ser_err(label, e))?
        {
            OleanNameStep::Anon => {
                cache.insert(key, ANON_NAME);
                break;
            }
            OleanNameStep::Str(pre, s) => {
                chain.push((key, Seg::Str(s)));
                cur_ptr = pre;
            }
            OleanNameStep::Num(pre, n) => {
                let v = n.to_u64().ok_or_else(|| {
                    KernelError::new(None, format!("oversized >64-bit Name.num in `{label}`"))
                })?;
                chain.push((key, Seg::Num(v)));
                cur_ptr = pre;
            }
        }
        if chain.len() > 4096 {
            return Err(KernelError::new(
                None,
                format!("cyclic Name chain in `{label}`"),
            ));
        }
    }
    for (key, seg) in chain.into_iter().rev() {
        base_id = match seg {
            Seg::Str(s) => intern_name_str(names, base_id, s),
            Seg::Num(v) => intern_name_num(names, base_id, v),
        };
        cache.insert(key, base_id);
    }
    Ok(base_id)
}

fn lookup_name_readonly(
    label: &str,
    mod_idx: u32,
    arch: &OleanArchive<'_>,
    names: &NameBank,
    cache: &mut FlatMap<(u32, u64), Option<NameId>>,
    root_ptr: u64,
) -> Result<Option<NameId>, KernelError> {
    enum Seg<'a> {
        Str(&'a str),
        Num(u64),
    }
    let root_key = arch.node_key(root_ptr).map_err(|e| ser_err(label, e))?;
    if let Some(&ans) = cache.get(&(mod_idx, root_key)) {
        return Ok(ans);
    }
    let mut chain: Vec<(u64, Seg<'_>)> = Vec::new();
    let mut cur_ptr = root_ptr;
    let mut base_opt = Some(ANON_NAME);
    loop {
        let key = arch.node_key(cur_ptr).map_err(|e| ser_err(label, e))?;
        if let Some(&ans) = cache.get(&(mod_idx, key)) {
            base_opt = ans;
            break;
        }
        match arch
            .read_name_step(cur_ptr)
            .map_err(|e| ser_err(label, e))?
        {
            OleanNameStep::Anon => {
                cache.insert((mod_idx, key), Some(ANON_NAME));
                break;
            }
            OleanNameStep::Str(pre, s) => {
                chain.push((key, Seg::Str(s)));
                cur_ptr = pre;
            }
            OleanNameStep::Num(pre, n) => {
                let Some(v) = n.to_u64() else {
                    base_opt = None;
                    break;
                };
                chain.push((key, Seg::Num(v)));
                cur_ptr = pre;
            }
        }
        if chain.len() > 4096 {
            return Err(KernelError::new(
                None,
                format!("cyclic Name chain in `{label}`"),
            ));
        }
    }
    for (key, seg) in chain.into_iter().rev() {
        base_opt = base_opt.and_then(|pre| match seg {
            Seg::Str(s) => lookup_name_str(names, pre, s),
            Seg::Num(v) => lookup_name_num(names, pre, v),
        });
        cache.insert((mod_idx, key), base_opt);
    }
    Ok(base_opt)
}

trait OleanDecodeBackend {
    fn label(&self) -> &str;
    fn arch(&self) -> &OleanArchive<'_>;
    fn arenas_mut(&mut self) -> (&mut LevelArena, &mut ExprArena);
    fn level_cached(&self, key: u64) -> Option<LevelId>;
    fn cache_level(&mut self, key: u64, id: LevelId);
    fn expr_cached(&self, key: u64) -> Option<ExprId>;
    fn cache_expr(&mut self, key: u64, id: ExprId);
    fn resolve_level_param(&mut self, name_ptr: u64) -> Result<NameId, KernelError>;
    fn check_nat_lit(&self) -> Result<(), KernelError>;
    fn check_str_lit(&self) -> Result<(), KernelError>;
    fn resolve_const(&mut self, name_ptr: u64, num_levels: usize) -> Result<NameId, KernelError>;
    fn resolve_proj_struct(&mut self, name_ptr: u64) -> Result<NameId, KernelError>;
}

fn decode_level_dag(
    b: &mut impl OleanDecodeBackend,
    root_ptr: u64,
) -> Result<LevelId, KernelError> {
    let mut stack: Vec<(u64, bool)> = vec![(root_ptr, false)];
    while let Some((lp, post)) = stack.pop() {
        let key = b.arch().node_key(lp).map_err(|e| ser_err(b.label(), e))?;
        if b.level_cached(key).is_some() {
            continue;
        }
        let step = b
            .arch()
            .read_level_step(lp)
            .map_err(|e| ser_err(b.label(), e))?;
        if !post {
            match step {
                OleanLevelStep::Zero => b.cache_level(key, LevelArena::ZERO),
                OleanLevelStep::Param(np) => {
                    let pid = b.resolve_level_param(np)?;
                    let lid = b.arenas_mut().0.mk_param(pid);
                    b.cache_level(key, lid);
                }
                OleanLevelStep::MVar(_) => {
                    return Err(KernelError::new(None, "universe metavariable in .olean"));
                }
                OleanLevelStep::Succ(u) => {
                    stack.push((lp, true));
                    stack.push((u, false));
                }
                OleanLevelStep::Max(u, v) | OleanLevelStep::IMax(u, v) => {
                    stack.push((lp, true));
                    stack.push((v, false));
                    stack.push((u, false));
                }
            }
        } else {
            let lid = match step {
                OleanLevelStep::Succ(u) => {
                    let uk = b.arch().node_key(u).map_err(|e| ser_err(b.label(), e))?;
                    let cu = b.level_cached(uk).expect("level child");
                    b.arenas_mut().0.mk_succ(cu)
                }
                OleanLevelStep::Max(u, v) => {
                    let uk = b.arch().node_key(u).map_err(|e| ser_err(b.label(), e))?;
                    let vk = b.arch().node_key(v).map_err(|e| ser_err(b.label(), e))?;
                    let (cu, cv) = (
                        b.level_cached(uk).expect("lhs"),
                        b.level_cached(vk).expect("rhs"),
                    );
                    b.arenas_mut().0.mk_max(cu, cv)
                }
                OleanLevelStep::IMax(u, v) => {
                    let uk = b.arch().node_key(u).map_err(|e| ser_err(b.label(), e))?;
                    let vk = b.arch().node_key(v).map_err(|e| ser_err(b.label(), e))?;
                    let (cu, cv) = (
                        b.level_cached(uk).expect("lhs"),
                        b.level_cached(vk).expect("rhs"),
                    );
                    b.arenas_mut().0.mk_imax(cu, cv)
                }
                _ => unreachable!(),
            };
            b.cache_level(key, lid);
        }
    }
    let rk = b
        .arch()
        .node_key(root_ptr)
        .map_err(|e| ser_err(b.label(), e))?;
    Ok(b.level_cached(rk).expect("root level"))
}

fn decode_expr_dag(b: &mut impl OleanDecodeBackend, root_ptr: u64) -> Result<ExprId, KernelError> {
    let mut stack: Vec<(u64, bool)> = vec![(root_ptr, false)];
    while let Some((ep, post)) = stack.pop() {
        let key = b.arch().node_key(ep).map_err(|e| ser_err(b.label(), e))?;
        if b.expr_cached(key).is_some() {
            continue;
        }
        let step = b
            .arch()
            .read_expr_step(ep)
            .map_err(|e| ser_err(b.label(), e))?;
        if !post {
            match step {
                OleanExprStep::BVar(n) => {
                    let idx = n.to_u32().map_err(|_| {
                        KernelError::new(None, "de Bruijn index exceeds u32 in .olean")
                    })?;
                    let eid = b.arenas_mut().1.mk_bvar(idx);
                    b.cache_expr(key, eid);
                }
                OleanExprStep::FVar(_) => {
                    return Err(KernelError::new(
                        None,
                        "unexpected FVar in .olean expression",
                    ));
                }
                OleanExprStep::MVar(_) => {
                    return Err(KernelError::new(
                        None,
                        "unexpected MVar in .olean expression",
                    ));
                }
                OleanExprStep::NatVal(n) => {
                    b.check_nat_lit()?;
                    let eid = b.arenas_mut().1.intern_nat(olean_nat_to_lit(n));
                    b.cache_expr(key, eid);
                }
                OleanExprStep::StrVal(s) => {
                    b.check_str_lit()?;
                    let sr = s.to_owned();
                    let eid = b.arenas_mut().1.intern_str(&sr);
                    b.cache_expr(key, eid);
                }
                OleanExprStep::Sort(lp) => {
                    let u = decode_level_dag(b, lp)?;
                    let (levels, exprs) = b.arenas_mut();
                    let eid = exprs.mk_sort(levels, u);
                    b.cache_expr(key, eid);
                }
                OleanExprStep::Const(np, us_ptr) => {
                    let mut lvl_ptrs = Vec::new();
                    b.arch()
                        .for_each_list(us_ptr, |lp| {
                            lvl_ptrs.push(lp);
                            Ok(())
                        })
                        .map_err(|e| ser_err(b.label(), e))?;
                    let mut us = Vec::with_capacity(lvl_ptrs.len());
                    for lp in lvl_ptrs {
                        us.push(decode_level_dag(b, lp)?);
                    }
                    let cname = b.resolve_const(np, us.len())?;
                    let (levels, exprs) = b.arenas_mut();
                    let eid = exprs.mk_const(levels, cname, &us);
                    b.cache_expr(key, eid);
                }
                OleanExprStep::MData(inner) | OleanExprStep::Proj(_, _, inner) => {
                    stack.push((ep, true));
                    stack.push((inner, false));
                }
                OleanExprStep::App(f, a)
                | OleanExprStep::Lam(_, f, a, _)
                | OleanExprStep::ForallE(_, f, a, _) => {
                    stack.push((ep, true));
                    stack.push((a, false));
                    stack.push((f, false));
                }
                OleanExprStep::LetE(_, t, v, body, _) => {
                    stack.push((ep, true));
                    stack.push((body, false));
                    stack.push((v, false));
                    stack.push((t, false));
                }
            }
        } else {
            let eid = match step {
                OleanExprStep::MData(inner) => {
                    let ik = b
                        .arch()
                        .node_key(inner)
                        .map_err(|e| ser_err(b.label(), e))?;
                    b.expr_cached(ik).expect("mdata child")
                }
                OleanExprStep::Proj(sn_ptr, idx_nat, inner) => {
                    let sname = b.resolve_proj_struct(sn_ptr)?;
                    let idx = idx_nat
                        .to_u32()
                        .map_err(|_| KernelError::new(None, "projection index exceeds u32"))?;
                    let ik = b
                        .arch()
                        .node_key(inner)
                        .map_err(|e| ser_err(b.label(), e))?;
                    let ie = b.expr_cached(ik).expect("proj child");
                    b.arenas_mut().1.mk_proj(sname, idx, ie)
                }
                OleanExprStep::App(f, a) => {
                    let fk = b.arch().node_key(f).map_err(|e| ser_err(b.label(), e))?;
                    let ak = b.arch().node_key(a).map_err(|e| ser_err(b.label(), e))?;
                    let (fe, ae) = (
                        b.expr_cached(fk).expect("fn"),
                        b.expr_cached(ak).expect("arg"),
                    );
                    b.arenas_mut().1.mk_app(fe, ae)
                }
                OleanExprStep::Lam(_, d, body, bi_raw) => {
                    let bi = decode_binder_info(bi_raw)?;
                    let dk = b.arch().node_key(d).map_err(|e| ser_err(b.label(), e))?;
                    let bk = b.arch().node_key(body).map_err(|e| ser_err(b.label(), e))?;
                    let (de, be) = (
                        b.expr_cached(dk).expect("dom"),
                        b.expr_cached(bk).expect("body"),
                    );
                    b.arenas_mut().1.mk_lam(ANON_NAME, bi, de, be)
                }
                OleanExprStep::ForallE(_, d, body, bi_raw) => {
                    let bi = decode_binder_info(bi_raw)?;
                    let dk = b.arch().node_key(d).map_err(|e| ser_err(b.label(), e))?;
                    let bk = b.arch().node_key(body).map_err(|e| ser_err(b.label(), e))?;
                    let (de, be) = (
                        b.expr_cached(dk).expect("dom"),
                        b.expr_cached(bk).expect("body"),
                    );
                    b.arenas_mut().1.mk_pi(ANON_NAME, bi, de, be)
                }
                OleanExprStep::LetE(_, t, v, body, _) => {
                    let tk = b.arch().node_key(t).map_err(|e| ser_err(b.label(), e))?;
                    let vk = b.arch().node_key(v).map_err(|e| ser_err(b.label(), e))?;
                    let bk = b.arch().node_key(body).map_err(|e| ser_err(b.label(), e))?;
                    let (te, ve, be) = (
                        b.expr_cached(tk).expect("ty"),
                        b.expr_cached(vk).expect("val"),
                        b.expr_cached(bk).expect("body"),
                    );
                    b.arenas_mut().1.mk_let(ANON_NAME, te, ve, be)
                }
                _ => unreachable!(),
            };
            b.cache_expr(key, eid);
        }
    }
    let rk = b
        .arch()
        .node_key(root_ptr)
        .map_err(|e| ser_err(b.label(), e))?;
    Ok(b.expr_cached(rk).expect("root expr"))
}

struct ModBackend<'a, 'm> {
    label: &'a str,
    arch: &'a OleanArchive<'m>,
    env: &'a mut Environment,
    caches: &'a mut ModuleDecodeCaches,
}

impl<'a, 'm> ModBackend<'a, 'm> {
    #[inline]
    fn name(&mut self, ptr: u64) -> Result<NameId, KernelError> {
        intern_name_mut(
            self.label,
            self.arch,
            &mut self.env.names,
            &mut self.caches.names,
            ptr,
        )
    }

    fn name_list(&mut self, list_ptr: u64) -> Result<Vec<NameId>, KernelError> {
        let mut ptrs = Vec::new();
        self.arch
            .for_each_list(list_ptr, |np| {
                ptrs.push(np);
                Ok(())
            })
            .map_err(|e| ser_err(self.label, e))?;
        ptrs.into_iter().map(|np| self.name(np)).collect()
    }

    #[inline]
    fn expr(&mut self, ptr: u64) -> Result<ExprId, KernelError> {
        decode_expr_dag(self, ptr)
    }
}

impl OleanDecodeBackend for ModBackend<'_, '_> {
    fn label(&self) -> &str {
        self.label
    }
    fn arch(&self) -> &OleanArchive<'_> {
        self.arch
    }
    fn arenas_mut(&mut self) -> (&mut LevelArena, &mut ExprArena) {
        (&mut self.env.levels, &mut self.env.exprs)
    }
    fn level_cached(&self, key: u64) -> Option<LevelId> {
        self.caches.levels.get(&key).copied()
    }
    fn cache_level(&mut self, key: u64, id: LevelId) {
        self.caches.levels.insert(key, id);
    }
    fn expr_cached(&self, key: u64) -> Option<ExprId> {
        self.caches.exprs.get(&key).copied()
    }
    fn cache_expr(&mut self, key: u64, id: ExprId) {
        self.caches.exprs.insert(key, id);
    }
    fn resolve_level_param(&mut self, name_ptr: u64) -> Result<NameId, KernelError> {
        let pid = self.name(name_ptr)?;
        if pid == ANON_NAME {
            return Err(KernelError::new(
                None,
                "anonymous universe parameter in .olean",
            ));
        }
        Ok(pid)
    }
    fn check_nat_lit(&self) -> Result<(), KernelError> {
        Ok(())
    }
    fn check_str_lit(&self) -> Result<(), KernelError> {
        Ok(())
    }
    fn resolve_const(&mut self, name_ptr: u64, _num_levels: usize) -> Result<NameId, KernelError> {
        self.name(name_ptr)
    }
    fn resolve_proj_struct(&mut self, name_ptr: u64) -> Result<NameId, KernelError> {
        self.name(name_ptr)
    }
}

struct WorkerWfBackend<'a, 'env, 'm> {
    label: &'a str,
    mod_idx: u32,
    arch: &'a OleanArchive<'m>,
    env: &'env Environment,
    tc: &'a mut TypeChecker<'env>,
    scratch: &'a mut WorkerDecodeScratch,
    level_params: &'a [NameId],
    caller_safety: Safety,
    wf_ceiling: u32,
    allowed_self: &'a [NameId],
}

impl OleanDecodeBackend for WorkerWfBackend<'_, '_, '_> {
    fn label(&self) -> &str {
        self.label
    }
    fn arch(&self) -> &OleanArchive<'_> {
        self.arch
    }
    fn arenas_mut(&mut self) -> (&mut LevelArena, &mut ExprArena) {
        (&mut self.tc.levels, &mut self.tc.exprs)
    }
    fn level_cached(&self, key: u64) -> Option<LevelId> {
        self.scratch.levels.get(&key).copied()
    }
    fn cache_level(&mut self, key: u64, id: LevelId) {
        self.scratch.levels.insert(key, id);
    }
    fn expr_cached(&self, key: u64) -> Option<ExprId> {
        self.scratch.exprs.get(&key).copied()
    }
    fn cache_expr(&mut self, key: u64, id: ExprId) {
        self.scratch.exprs.insert(key, id);
    }
    fn resolve_level_param(&mut self, name_ptr: u64) -> Result<NameId, KernelError> {
        let Some(pid) = lookup_name_readonly(
            self.label,
            self.mod_idx,
            self.arch,
            &self.env.names,
            &mut self.scratch.names,
            name_ptr,
        )?
        else {
            return Err(KernelError::new(
                None,
                "undeclared universe parameter in .olean body",
            ));
        };
        if pid == ANON_NAME || !self.level_params.contains(&pid) {
            return Err(KernelError::new(
                None,
                "undeclared universe parameter in .olean body",
            ));
        }
        Ok(pid)
    }
    fn check_nat_lit(&self) -> Result<(), KernelError> {
        if !self.env.nat_verified {
            return Err(KernelError::new(
                None,
                "Nat literal used before valid Nat type",
            ));
        }
        Ok(())
    }
    fn check_str_lit(&self) -> Result<(), KernelError> {
        if !self.env.nat_verified || !self.env.contains(self.env.wk.string_ty) {
            return Err(KernelError::new(
                None,
                "String literal used before String/Nat types",
            ));
        }
        Ok(())
    }
    fn resolve_const(&mut self, name_ptr: u64, num_levels: usize) -> Result<NameId, KernelError> {
        let Some(cname) = lookup_name_readonly(
            self.label,
            self.mod_idx,
            self.arch,
            &self.env.names,
            &mut self.scratch.names,
            name_ptr,
        )?
        else {
            let raw = self
                .arch
                .format_name(name_ptr)
                .unwrap_or_else(|_| "<unknown>".to_owned());
            return Err(KernelError::new(None, format!("unknown constant `{raw}`")));
        };
        let fail_c = |msg: String| Err(KernelError::new(None, msg));
        let Some(info) = self.env.get(cname) else {
            return fail_c(format!(
                "unknown constant `{}`",
                format_name(&self.env.names, cname)
            ));
        };
        if info.order_id >= self.wf_ceiling && !self.allowed_self.contains(&cname) {
            return fail_c(format!(
                "forward reference to constant `{}`",
                format_name(&self.env.names, cname)
            ));
        }
        if self.caller_safety == Safety::Safe && info.safety == Safety::Partial {
            return fail_c(format!(
                "safe declaration references partial constant `{}`",
                format_name(&self.env.names, cname)
            ));
        }
        if self.caller_safety != Safety::Unsafe && info.safety == Safety::Unsafe {
            return fail_c(format!(
                "non-unsafe declaration references unsafe constant `{}`",
                format_name(&self.env.names, cname)
            ));
        }
        if num_levels != info.level_params.len() {
            return fail_c(format!(
                "universe level arity mismatch on `{}`: expected {}, got {num_levels}",
                format_name(&self.env.names, cname),
                info.level_params.len(),
            ));
        }
        Ok(cname)
    }
    fn resolve_proj_struct(&mut self, name_ptr: u64) -> Result<NameId, KernelError> {
        lookup_name_readonly(
            self.label,
            self.mod_idx,
            self.arch,
            &self.env.names,
            &mut self.scratch.names,
            name_ptr,
        )?
        .ok_or_else(|| {
            let raw = self
                .arch
                .format_name(name_ptr)
                .unwrap_or_else(|_| "<unknown>".to_owned());
            KernelError::new(None, format!("unknown projection structure `{raw}`"))
        })
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "module-wide summary and stamp maps avoid per-unit allocations"
)]
fn scan_local_deps_expr(
    label: &str,
    mod_idx: u32,
    arch: &OleanArchive<'_>,
    names: &NameBank,
    const_to_unit: &FlatMap<NameId, u32>,
    name_cache: &mut FlatMap<(u32, u64), Option<NameId>>,
    summaries: &mut FlatMap<u64, DepSummary>,
    visit_stamp: &mut FlatMap<u64, u32>,
    cur_unit: u32,
    stamp_id: u32,
    root_ptr: u64,
    out_deps: &mut Vec<u32>,
) -> Result<(), KernelError> {
    let mut emit = |target: u32| {
        if target != cur_unit && !out_deps.contains(&target) {
            out_deps.push(target);
        }
    };
    let mut stack: Vec<(u64, bool)> = vec![(root_ptr, false)];
    while let Some((ep, post)) = stack.pop() {
        let key = arch.node_key(ep).map_err(|e| ser_err(label, e))?;
        if !post {
            if let Some(&sum) = summaries.get(&key) {
                match sum {
                    DepSummary::Empty => continue,
                    DepSummary::One(a) => {
                        emit(a);
                        continue;
                    }
                    DepSummary::Two(a, b) => {
                        emit(a);
                        emit(b);
                        continue;
                    }
                    DepSummary::Many => {
                        if visit_stamp.get(&key) == Some(&stamp_id) {
                            continue;
                        }
                        visit_stamp.insert(key, stamp_id);
                        match arch.read_expr_step(ep).map_err(|e| ser_err(label, e))? {
                            OleanExprStep::App(f, a)
                            | OleanExprStep::Lam(_, f, a, _)
                            | OleanExprStep::ForallE(_, f, a, _) => {
                                stack.push((a, false));
                                stack.push((f, false));
                            }
                            OleanExprStep::LetE(_, t, v, b, _) => {
                                stack.push((b, false));
                                stack.push((v, false));
                                stack.push((t, false));
                            }
                            OleanExprStep::MData(inner) => stack.push((inner, false)),
                            OleanExprStep::Proj(sn_ptr, _, inner) => {
                                if let Some(sn) = lookup_name_readonly(
                                    label, mod_idx, arch, names, name_cache, sn_ptr,
                                )? && let Some(&v) = const_to_unit.get(&sn)
                                {
                                    emit(v);
                                }
                                stack.push((inner, false));
                            }
                            _ => {}
                        }
                        continue;
                    }
                }
            }
            if visit_stamp.get(&key) == Some(&stamp_id) {
                continue;
            }
            visit_stamp.insert(key, stamp_id);
            match arch.read_expr_step(ep).map_err(|e| ser_err(label, e))? {
                OleanExprStep::BVar(_)
                | OleanExprStep::FVar(_)
                | OleanExprStep::MVar(_)
                | OleanExprStep::Sort(_)
                | OleanExprStep::NatVal(_)
                | OleanExprStep::StrVal(_) => {
                    summaries.insert(key, DepSummary::Empty);
                }
                OleanExprStep::Const(np, _) => {
                    let sum = if let Some(cn) =
                        lookup_name_readonly(label, mod_idx, arch, names, name_cache, np)?
                        && let Some(&v) = const_to_unit.get(&cn)
                    {
                        emit(v);
                        DepSummary::One(v)
                    } else {
                        DepSummary::Empty
                    };
                    summaries.insert(key, sum);
                }
                OleanExprStep::MData(inner) | OleanExprStep::Proj(_, _, inner) => {
                    stack.push((ep, true));
                    stack.push((inner, false));
                }
                OleanExprStep::App(f, a)
                | OleanExprStep::Lam(_, f, a, _)
                | OleanExprStep::ForallE(_, f, a, _) => {
                    stack.push((ep, true));
                    stack.push((a, false));
                    stack.push((f, false));
                }
                OleanExprStep::LetE(_, t, v, b, _) => {
                    stack.push((ep, true));
                    stack.push((b, false));
                    stack.push((v, false));
                    stack.push((t, false));
                }
            }
        } else {
            let csum =
                |p: u64, sums: &FlatMap<u64, DepSummary>| -> Result<DepSummary, KernelError> {
                    let ck = arch.node_key(p).map_err(|e| ser_err(label, e))?;
                    Ok(sums.get(&ck).copied().unwrap_or(DepSummary::Many))
                };
            let sum = match arch.read_expr_step(ep).map_err(|e| ser_err(label, e))? {
                OleanExprStep::MData(inner) => csum(inner, summaries)?,
                OleanExprStep::Proj(sn_ptr, _, inner) => {
                    let mut s = csum(inner, summaries)?;
                    if let Some(sn) =
                        lookup_name_readonly(label, mod_idx, arch, names, name_cache, sn_ptr)?
                        && let Some(&v) = const_to_unit.get(&sn)
                    {
                        emit(v);
                        s = s.merge(DepSummary::One(v));
                    }
                    s
                }
                OleanExprStep::App(f, a)
                | OleanExprStep::Lam(_, f, a, _)
                | OleanExprStep::ForallE(_, f, a, _) => {
                    csum(f, summaries)?.merge(csum(a, summaries)?)
                }
                OleanExprStep::LetE(_, t, v, b, _) => csum(t, summaries)?
                    .merge(csum(v, summaries)?)
                    .merge(csum(b, summaries)?),
                _ => DepSummary::Empty,
            };
            summaries.insert(key, sum);
        }
    }
    Ok(())
}

fn tarjan_scc(adj: &[Vec<u32>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let (mut index, mut lowlink, mut on_stack) = (vec![u32::MAX; n], vec![0u32; n], vec![false; n]);
    let (mut tstack, mut cstack, mut next_idx, mut sccs) =
        (Vec::new(), Vec::new(), 0u32, Vec::new());
    for start in 0..n {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_idx;
        lowlink[start] = next_idx;
        next_idx += 1;
        on_stack[start] = true;
        tstack.push(start);
        cstack.push((start, 0usize));
        while let Some((v, ei)) = cstack.pop() {
            if ei < adj[v].len() {
                cstack.push((v, ei + 1));
                let w = adj[v][ei] as usize;
                if index[w] == u32::MAX {
                    index[w] = next_idx;
                    lowlink[w] = next_idx;
                    next_idx += 1;
                    on_stack[w] = true;
                    tstack.push(w);
                    cstack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(index[w]);
                }
            } else {
                if lowlink[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = tstack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
                if let Some(&(parent, _)) = cstack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
            }
        }
    }
    sccs
}

fn validate_header_names(
    env: &Environment,
    name: NameId,
    lparams: &[NameId],
) -> Result<String, KernelError> {
    if name == ANON_NAME {
        return Err(KernelError::new(
            None,
            "anonymous declaration name in .olean",
        ));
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
fn ingest_olean_module(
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
                    return Err(KernelError::new(
                        None,
                        format!("cyclic inductive dependency in `{label}`"),
                    ));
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

fn verify_one_olean_deferred<'env>(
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

fn decl_ns(env: &Environment, mut id: NameId) -> NameId {
    if let NameView::Str(p, _) | NameView::Num(p, _) = name_view(&env.names, id)
        && p != 0
    {
        id = p;
    }
    id
}

fn verify_loaded_modules(
    modules: &[LoadedModule],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    verify_loaded_modules_with_env(Environment::for_import(syntax, 1024), modules, opts)
}

fn verify_loaded_modules_with_env(
    mut env: Environment,
    modules: &[LoadedModule],
    opts: &CheckOptions,
) -> Result<VerifiedExport, KernelError> {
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
    let mut decl_count = 0usize;
    let mut deferred: Vec<OleanDeferred> = Vec::new();
    for (idx, (m, arch)) in modules.iter().zip(&archives).enumerate() {
        ingest_olean_module(
            &m.label,
            idx as u32,
            arch,
            m.keep.as_ref(),
            &mut env,
            &mut wf_cache,
            &mut decl_count,
            &mut deferred,
        )?;
    }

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
            .map_err(|e| KernelError::new(None, format!("rayon pool failed: {e}")))?;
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
    Ok(VerifiedExport { env, report })
}

fn normalize_base_olean(path: &Path) -> PathBuf {
    let s = path.to_string_lossy();
    if let Some(st) = s.strip_suffix(".olean.private") {
        PathBuf::from(format!("{st}.olean"))
    } else if let Some(st) = s.strip_suffix(".olean.server") {
        PathBuf::from(format!("{st}.olean"))
    } else {
        path.to_path_buf()
    }
}

fn sibling_part(base_olean: &Path, suffix: &str) -> PathBuf {
    let mut os = base_olean.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

fn read_olean_bundle(base_olean: &Path) -> Result<Vec<Vec<u8>>, KernelError> {
    let b0 = fs::read(base_olean).map_err(|e| {
        KernelError::new(
            None,
            format!("failed reading `{}`: {e}", base_olean.display()),
        )
    })?;
    let (srv, prv) = (
        sibling_part(base_olean, ".server"),
        sibling_part(base_olean, ".private"),
    );
    if srv.is_file() && prv.is_file() {
        let b1 = fs::read(&srv).map_err(|e| {
            KernelError::new(None, format!("failed reading `{}`: {e}", srv.display()))
        })?;
        let b2 = fs::read(&prv).map_err(|e| {
            KernelError::new(None, format!("failed reading `{}`: {e}", prv.display()))
        })?;
        Ok(vec![b0, b1, b2])
    } else if srv.is_file() {
        let b1 = fs::read(&srv).map_err(|e| {
            KernelError::new(None, format!("failed reading `{}`: {e}", srv.display()))
        })?;
        Ok(vec![b0, b1])
    } else {
        Ok(vec![b0])
    }
}

fn push_unique_dir(roots: &mut Vec<PathBuf>, dir: PathBuf) {
    if dir.is_dir() {
        let canon = fs::canonicalize(&dir).unwrap_or(dir);
        if !roots.contains(&canon) {
            roots.push(canon);
        }
    }
}

fn discover_olean_roots(paths: &[PathBuf], extra_roots: &[PathBuf]) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    for r in extra_roots {
        push_unique_dir(&mut roots, r.clone());
    }
    if let Some(lp) = std::env::var_os("LEAN_PATH") {
        for r in std::env::split_paths(&lp) {
            push_unique_dir(&mut roots, r);
        }
    }
    for p in paths {
        let abs = fs::canonicalize(p).unwrap_or_else(|_| p.clone());
        for (depth, anc) in abs.ancestors().skip(1).enumerate() {
            if depth < 6 {
                push_unique_dir(&mut roots, anc.to_path_buf());
            }
            let lake_dir = anc.join(".lake");
            if lake_dir.is_dir() {
                push_unique_dir(&mut roots, lake_dir.join("build/lib/lean"));
                push_unique_dir(&mut roots, lake_dir.join("build/lib"));
                if let Ok(entries) = fs::read_dir(lake_dir.join("packages")) {
                    for ent in entries.flatten() {
                        let pkg = ent.path();
                        push_unique_dir(&mut roots, pkg.join(".lake/build/lib/lean"));
                        push_unique_dir(&mut roots, pkg.join(".lake/build/lib"));
                    }
                }
                if let Ok(tc_raw) = fs::read_to_string(anc.join("lean-toolchain"))
                    && let Some(home) = std::env::var_os("HOME")
                {
                    let san = tc_raw.trim().replace('/', "--").replace(':', "---");
                    push_unique_dir(
                        &mut roots,
                        PathBuf::from(home)
                            .join(".elan/toolchains")
                            .join(san)
                            .join("lib/lean"),
                    );
                }
            }
        }
    }
    if let Some(path_env) = std::env::var_os("PATH") {
        for bin_dir in std::env::split_paths(&path_env) {
            if bin_dir.join("lean").is_file()
                && let Some(prefix) = bin_dir.parent()
            {
                push_unique_dir(&mut roots, prefix.join("lib/lean"));
            }
        }
    }
    roots
}

fn module_rel_path(
    label: &str,
    arch: &OleanArchive<'_>,
    mut raw: u64,
) -> Result<(String, PathBuf), KernelError> {
    let mut segs: Vec<String> = Vec::new();
    for _ in 0..512 {
        match arch.read_name_step(raw).map_err(|e| ser_err(label, e))? {
            OleanNameStep::Anon => {
                segs.reverse();
                if segs.is_empty() {
                    return Err(KernelError::new(None, "anonymous import module name"));
                }
                let mod_name = segs.join(".");
                let mut rel = PathBuf::new();
                for (i, seg) in segs.iter().enumerate() {
                    if i + 1 == segs.len() {
                        rel.push(format!("{seg}.olean"));
                    } else {
                        rel.push(seg);
                    }
                }
                return Ok((mod_name, rel));
            }
            OleanNameStep::Str(pre, s) => {
                segs.push(s.to_owned());
                raw = pre;
            }
            OleanNameStep::Num(pre, n) => {
                let v = n
                    .to_u64()
                    .ok_or_else(|| KernelError::new(None, "oversized module Name.num"))?;
                segs.push(v.to_string());
                raw = pre;
            }
        }
    }
    Err(KernelError::new(None, "cyclic import module Name"))
}

fn infer_module_name_from_roots(canon_base: &Path, roots: &[PathBuf]) -> Option<String> {
    let mut best: Option<String> = None;
    for r in roots {
        if let Ok(rel) = canon_base.strip_prefix(r) {
            let mut segs: Vec<String> = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect();
            if let Some(last) = segs.last_mut()
                && let Some(stem) = last.strip_suffix(".olean")
            {
                *last = stem.to_owned();
                let cand = segs.join(".");
                if best.as_ref().is_none_or(|b| cand.len() < b.len()) {
                    best = Some(cand);
                }
            }
        }
    }
    best
}

fn dfs_load_module(
    base_olean: &Path,
    opt_mod_name: Option<String>,
    roots: &[PathBuf],
    in_stack: &mut HashSet<PathBuf>,
    visited_paths: &mut HashSet<PathBuf>,
    visited_names: &mut HashSet<String>,
    out: &mut Vec<LoadedModule>,
) -> Result<(), KernelError> {
    let canon = fs::canonicalize(base_olean).unwrap_or_else(|_| base_olean.to_path_buf());
    if visited_paths.contains(&canon) {
        return Ok(());
    }
    if let Some(ref mn) = opt_mod_name
        && visited_names.contains(mn)
    {
        return Ok(());
    }
    if !in_stack.insert(canon.clone()) {
        return Err(KernelError::new(
            None,
            format!(
                "cyclic .olean module import involving `{}`",
                canon.display()
            ),
        ));
    }
    let label = opt_mod_name
        .or_else(|| infer_module_name_from_roots(&canon, roots))
        .unwrap_or_else(|| canon.display().to_string());
    let parts = read_olean_bundle(&canon)?;
    let imports: Vec<(String, PathBuf)> = {
        let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
        let n_imp = arch.imports_len().map_err(|e| ser_err(&label, e))?;
        let mut list = Vec::with_capacity(n_imp);
        for i in 0..n_imp {
            let imp = arch.import_at(i).map_err(|e| ser_err(&label, e))?;
            if !imp.runtime_only {
                list.push(module_rel_path(&label, &arch, imp.module_name_ptr)?);
            }
        }
        list
    };
    for (imp_name, rel_path) in imports {
        if visited_names.contains(&imp_name) {
            continue;
        }
        let Some(found) = roots
            .iter()
            .map(|r| r.join(&rel_path))
            .find(|cand| cand.is_file())
        else {
            return Err(KernelError::new(
                None,
                format!(
                    "cannot locate imported module `{imp_name}` (`{}`) required by `{label}`; pass --olean-root <DIR> or set LEAN_PATH",
                    rel_path.display()
                ),
            ));
        };
        dfs_load_module(
            &found,
            Some(imp_name),
            roots,
            in_stack,
            visited_paths,
            visited_names,
            out,
        )?;
    }
    in_stack.remove(&canon);
    visited_paths.insert(canon);
    visited_names.insert(label.clone());
    out.push(LoadedModule {
        label,
        parts,
        keep: None,
    });
    Ok(())
}

enum RawNameNode {
    Str(u32, String),
    Num(u32, u64),
}

struct PublicModSummary {
    imports: Vec<(String, PathBuf)>,
    nodes: Vec<RawNameNode>,
    const_locals: Vec<u32>,
}

fn extract_public_summary(label: &str, canon: &Path) -> Result<PublicModSummary, KernelError> {
    let b0 = fs::read(canon).map_err(|e| {
        KernelError::new(None, format!("failed reading `{}`: {e}", canon.display()))
    })?;
    let arch = OleanArchive::open_single(&b0).map_err(|e| ser_err(label, e))?;
    let n_imp = arch.imports_len().map_err(|e| ser_err(label, e))?;
    let mut imports = Vec::with_capacity(n_imp);
    for i in 0..n_imp {
        let imp = arch.import_at(i).map_err(|e| ser_err(label, e))?;
        if !imp.runtime_only {
            imports.push(module_rel_path(label, &arch, imp.module_name_ptr)?);
        }
    }
    let n_consts = arch.constants_len().map_err(|e| ser_err(label, e))?;
    let mut key_to_local: FlatMap<u64, u32> = FlatMap::with_capacity(n_consts * 2);
    let mut nodes: Vec<RawNameNode> = Vec::with_capacity(n_consts * 2);
    let mut const_locals: Vec<u32> = Vec::with_capacity(n_consts);
    let mut chain: Vec<(u64, Result<&str, u64>)> = Vec::new();

    for i in 0..n_consts {
        let entry = arch.constant_at(i).map_err(|e| ser_err(label, e))?;
        let mut cur_ptr = entry.name_ptr;
        let mut base_id = 0u32;
        chain.clear();
        loop {
            let key = arch.node_key(cur_ptr).map_err(|e| ser_err(label, e))?;
            if let Some(&lid) = key_to_local.get(&key) {
                base_id = lid;
                break;
            }
            match arch
                .read_name_step(cur_ptr)
                .map_err(|e| ser_err(label, e))?
            {
                OleanNameStep::Anon => {
                    key_to_local.insert(key, 0);
                    break;
                }
                OleanNameStep::Str(pre, s) => {
                    chain.push((key, Ok(s)));
                    cur_ptr = pre;
                }
                OleanNameStep::Num(pre, n) => {
                    let v = n.to_u64().ok_or_else(|| {
                        KernelError::new(None, format!("oversized >64-bit Name.num in `{label}`"))
                    })?;
                    chain.push((key, Err(v)));
                    cur_ptr = pre;
                }
            }
            if chain.len() > 4096 {
                return Err(KernelError::new(
                    None,
                    format!("cyclic Name chain in `{label}`"),
                ));
            }
        }
        for &(key, seg) in chain.iter().rev() {
            let node = match seg {
                Ok(s) => RawNameNode::Str(base_id, s.to_owned()),
                Err(v) => RawNameNode::Num(base_id, v),
            };
            nodes.push(node);
            base_id = nodes.len() as u32;
            key_to_local.insert(key, base_id);
        }
        const_locals.push(base_id);
    }
    Ok(PublicModSummary {
        imports,
        nodes,
        const_locals,
    })
}

struct ConeGroup {
    members: Vec<NameId>,
    peer_names: Vec<NameId>,
    expr_ptrs: Vec<u64>,
    is_quot: bool,
}

struct ActiveConeModule {
    parts: Vec<Vec<u8>>,
    is_root: bool,
    name_cache: FlatMap<u64, NameId>,
    visited_expr_keys: HashSet<u64>,
    const_to_group: FlatMap<NameId, u32>,
    groups: Vec<ConeGroup>,
    group_expanded: Vec<bool>,
}

struct ConeModuleSlot {
    canon: PathBuf,
    label: String,
    imports: Vec<usize>,
    public_indexed: bool,
    private_indexed: bool,
    active: Option<ActiveConeModule>,
}

struct ConeBuilder {
    env: Environment,
    roots: Vec<PathBuf>,
    slots: Vec<ConeModuleSlot>,
    path_to_mid: HashMap<PathBuf, usize>,
    name_to_mid: HashMap<String, usize>,
    first_provider: FlatMap<NameId, u32>,
    extra_providers: HashMap<NameId, Vec<u32>>,
    ancestors_cache: HashMap<usize, HashSet<usize>>,
}

impl ConeBuilder {
    fn register_slot(&mut self, canon: PathBuf, opt_name: Option<String>) -> usize {
        if let Some(&mid) = self.path_to_mid.get(&canon) {
            return mid;
        }
        if let Some(ref mn) = opt_name
            && let Some(&mid) = self.name_to_mid.get(mn)
        {
            return mid;
        }
        let label = opt_name
            .or_else(|| infer_module_name_from_roots(&canon, &self.roots))
            .unwrap_or_else(|| canon.display().to_string());
        let mid = self.slots.len();
        self.path_to_mid.insert(canon.clone(), mid);
        self.name_to_mid.insert(label.clone(), mid);
        self.slots.push(ConeModuleSlot {
            canon,
            label,
            imports: Vec::new(),
            public_indexed: false,
            private_indexed: false,
            active: None,
        });
        mid
    }

    fn resolve_import_slot(
        &mut self,
        req_by: &str,
        imp_name: String,
        rel_path: &Path,
    ) -> Result<usize, KernelError> {
        if let Some(&mid) = self.name_to_mid.get(&imp_name) {
            return Ok(mid);
        }
        let Some(found) = self
            .roots
            .iter()
            .map(|r| r.join(rel_path))
            .find(|cand| cand.is_file())
        else {
            return Err(KernelError::new(
                None,
                format!(
                    "cannot locate imported module `{imp_name}` (`{}`) required by `{req_by}`; pass --olean-root <DIR> or set LEAN_PATH",
                    rel_path.display()
                ),
            ));
        };
        let canon = fs::canonicalize(&found).unwrap_or(found);
        Ok(self.register_slot(canon, Some(imp_name)))
    }

    #[inline]
    fn record_provider(&mut self, nid: NameId, mid: u32) {
        if let Some(&first) = self.first_provider.get(&nid) {
            if first != mid {
                let list = self.extra_providers.entry(nid).or_default();
                if !list.contains(&mid) {
                    list.push(mid);
                }
            }
        } else {
            self.first_provider.insert(nid, mid);
        }
    }

    fn ensure_public_indexed(
        &mut self,
        seeds: Vec<usize>,
        workers: usize,
        rt: &ThreadPool,
    ) -> Result<(), KernelError> {
        let mut wave: Vec<usize> = Vec::new();
        for mid in seeds {
            if !self.slots[mid].public_indexed {
                self.slots[mid].public_indexed = true;
                wave.push(mid);
            }
        }
        while !wave.is_empty() {
            let tasks: Vec<(usize, String, PathBuf)> = wave
                .iter()
                .map(|&m| (m, self.slots[m].label.clone(), self.slots[m].canon.clone()))
                .collect();
            let mut results: Vec<(usize, PublicModSummary)> = Vec::with_capacity(tasks.len());
            if workers <= 1 || tasks.len() < 4 {
                for (m, lbl, can) in &tasks {
                    results.push((*m, extract_public_summary(lbl, can)?));
                }
            } else {
                let out_mu: Mutex<Vec<(usize, PublicModSummary)>> =
                    Mutex::new(Vec::with_capacity(tasks.len()));
                let err_mu: Mutex<Option<KernelError>> = Mutex::new(None);
                let chunk_sz = (tasks.len() / (workers * 4)).clamp(1, 32);
                let chunks: Vec<&[(usize, String, PathBuf)]> = tasks.chunks(chunk_sz).collect();
                let _ = rt.install(|| {
                    chunks.par_iter().try_for_each(|chunk| {
                        let mut local = Vec::with_capacity(chunk.len());
                        for (m, lbl, can) in *chunk {
                            match extract_public_summary(lbl, can) {
                                Ok(sum) => local.push((*m, sum)),
                                Err(ke) => {
                                    let mut g = err_mu.lock().expect("err");
                                    if g.is_none() {
                                        *g = Some(ke);
                                    }
                                    return Err(());
                                }
                            }
                        }
                        out_mu.lock().expect("out").extend(local);
                        Ok::<(), ()>(())
                    })
                });
                if let Some(ke) = err_mu.into_inner().expect("err") {
                    return Err(ke);
                }
                results = out_mu.into_inner().expect("out");
                tessera_order::sort_by_key(&mut results, |(m, _)| *m);
            }

            let mut next_wave = Vec::new();
            for (mid, sum) in results {
                let mut mapped = Vec::with_capacity(sum.nodes.len() + 1);
                mapped.push(ANON_NAME);
                for node in sum.nodes {
                    let nid = match node {
                        RawNameNode::Str(p, s) => {
                            intern_name_str(&mut self.env.names, mapped[p as usize], &s)
                        }
                        RawNameNode::Num(p, v) => {
                            intern_name_num(&mut self.env.names, mapped[p as usize], v)
                        }
                    };
                    mapped.push(nid);
                }
                for loc in sum.const_locals {
                    self.record_provider(mapped[loc as usize], mid as u32);
                }
                let req_by = self.slots[mid].label.clone();
                for (imp_name, rel_path) in sum.imports {
                    let imp_mid = self.resolve_import_slot(&req_by, imp_name, &rel_path)?;
                    if !self.slots[mid].imports.contains(&imp_mid) {
                        self.slots[mid].imports.push(imp_mid);
                    }
                    if !self.slots[imp_mid].public_indexed {
                        self.slots[imp_mid].public_indexed = true;
                        next_wave.push(imp_mid);
                    }
                }
            }
            wave = next_wave;
        }
        Ok(())
    }

    fn index_private_bundle(&mut self, mid: usize, parts: &[Vec<u8>]) -> Result<(), KernelError> {
        if self.slots[mid].private_indexed {
            return Ok(());
        }
        self.slots[mid].private_indexed = true;
        let label = self.slots[mid].label.clone();
        let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
        let n_consts = arch.constants_len().map_err(|e| ser_err(&label, e))?;
        let mut ncache = FlatMap::with_capacity(n_consts * 2);
        let mut names_out = Vec::with_capacity(n_consts);
        for i in 0..n_consts {
            let entry = arch.constant_at(i).map_err(|e| ser_err(&label, e))?;
            let cn = intern_name_mut(
                &label,
                &arch,
                &mut self.env.names,
                &mut ncache,
                entry.name_ptr,
            )?;
            names_out.push(cn);
        }
        for cn in names_out {
            self.record_provider(cn, mid as u32);
        }
        Ok(())
    }

    fn activate_module(
        &mut self,
        mid: usize,
        is_root: bool,
        workers: usize,
        rt: &ThreadPool,
    ) -> Result<(), KernelError> {
        if let Some(ref mut act) = self.slots[mid].active {
            if is_root {
                act.is_root = true;
            }
            return Ok(());
        }
        let canon = self.slots[mid].canon.clone();
        let label = self.slots[mid].label.clone();
        let parts = read_olean_bundle(&canon)?;
        let raw_imports: Vec<(String, PathBuf, bool)> = {
            let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
            let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
            let n_imp = arch.imports_len().map_err(|e| ser_err(&label, e))?;
            let mut list = Vec::with_capacity(n_imp);
            for i in 0..n_imp {
                let imp = arch.import_at(i).map_err(|e| ser_err(&label, e))?;
                if !imp.runtime_only {
                    let (imn, rel) = module_rel_path(&label, &arch, imp.module_name_ptr)?;
                    list.push((imn, rel, imp.import_all));
                }
            }
            list
        };

        let mut new_public = Vec::new();
        let mut import_alls = Vec::new();
        let mut imports_changed = false;
        for (imn, rel, imp_all) in raw_imports {
            let imp_mid = self.resolve_import_slot(&label, imn, &rel)?;
            if !self.slots[mid].imports.contains(&imp_mid) {
                self.slots[mid].imports.push(imp_mid);
                imports_changed = true;
            }
            if !self.slots[imp_mid].public_indexed {
                new_public.push(imp_mid);
            }
            if imp_all {
                import_alls.push(imp_mid);
            }
        }
        if imports_changed {
            self.ancestors_cache.remove(&mid);
        }
        if !new_public.is_empty() {
            self.ensure_public_indexed(new_public, workers, rt)?;
        }
        for ia_mid in import_alls {
            if !self.slots[ia_mid].private_indexed {
                let p = read_olean_bundle(&self.slots[ia_mid].canon.clone())?;
                self.index_private_bundle(ia_mid, &p)?;
            }
        }

        let (name_cache, const_to_group, groups, provider_names) = {
            let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
            let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
            let n_consts = arch.constants_len().map_err(|e| ser_err(&label, e))?;
            let mut ncache = FlatMap::with_capacity(n_consts * 2);
            let mut ind_leader: FlatMap<NameId, u32> = FlatMap::new();
            let mut c2g: FlatMap<NameId, u32> = FlatMap::with_capacity(n_consts);
            let mut groups: Vec<ConeGroup> = Vec::with_capacity(n_consts);
            let mut raw_entries = Vec::with_capacity(n_consts);
            let mut pnames = Vec::with_capacity(n_consts);

            let read_nlist = |lp: u64,
                              names: &mut NameBank,
                              nc: &mut FlatMap<u64, NameId>|
             -> Result<Vec<NameId>, KernelError> {
                let mut ptrs = Vec::new();
                arch.for_each_list(lp, |np| {
                    ptrs.push(np);
                    Ok(())
                })
                .map_err(|e| ser_err(&label, e))?;
                ptrs.into_iter()
                    .map(|np| intern_name_mut(&label, &arch, names, nc, np))
                    .collect()
            };

            for i in 0..n_consts {
                let entry = arch.constant_at(i).map_err(|e| ser_err(&label, e))?;
                let cname = intern_name_mut(
                    &label,
                    &arch,
                    &mut self.env.names,
                    &mut ncache,
                    entry.name_ptr,
                )?;
                pnames.push(cname);
                if let OleanConstKind::Inductive { all_list_ptr, .. } = entry.kind {
                    let all = read_nlist(all_list_ptr, &mut self.env.names, &mut ncache)?;
                    if all.is_empty() {
                        return Err(KernelError::new(
                            Some(format_name(&self.env.names, cname)),
                            "empty `all` list on .olean inductive",
                        ));
                    }
                    let leader = all[0];
                    let gid = if let Some(&ex) = ind_leader.get(&leader) {
                        ex
                    } else {
                        let id = groups.len() as u32;
                        for &m in &all {
                            ind_leader.insert(m, id);
                            c2g.insert(m, id);
                        }
                        groups.push(ConeGroup {
                            members: Vec::new(),
                            peer_names: Vec::new(),
                            expr_ptrs: Vec::new(),
                            is_quot: false,
                        });
                        id
                    };
                    groups[gid as usize].members.push(cname);
                    groups[gid as usize].expr_ptrs.push(entry.type_ptr);
                }
                raw_entries.push((cname, entry));
            }

            for (cname, entry) in raw_entries {
                match entry.kind {
                    OleanConstKind::Inductive { .. } => {}
                    OleanConstKind::Constructor {
                        induct_name_ptr, ..
                    } => {
                        let ind_name = intern_name_mut(
                            &label,
                            &arch,
                            &mut self.env.names,
                            &mut ncache,
                            induct_name_ptr,
                        )?;
                        let Some(&gid) = ind_leader.get(&ind_name) else {
                            return Err(KernelError::new(
                                Some(format_name(&self.env.names, cname)),
                                "orphan constructor in .olean module",
                            ));
                        };
                        c2g.insert(cname, gid);
                        groups[gid as usize].members.push(cname);
                        groups[gid as usize].expr_ptrs.push(entry.type_ptr);
                    }
                    OleanConstKind::Recursor {
                        all_list_ptr,
                        rules_list_ptr,
                        ..
                    } => {
                        let all = read_nlist(all_list_ptr, &mut self.env.names, &mut ncache)?;
                        let Some(&gid) = all.first().and_then(|l| ind_leader.get(l)) else {
                            return Err(KernelError::new(
                                Some(format_name(&self.env.names, cname)),
                                "orphan recursor in .olean module",
                            ));
                        };
                        c2g.insert(cname, gid);
                        groups[gid as usize].members.push(cname);
                        groups[gid as usize].expr_ptrs.push(entry.type_ptr);
                        let mut rps = Vec::new();
                        arch.for_each_list(rules_list_ptr, |rp| {
                            rps.push(rp);
                            Ok(())
                        })
                        .map_err(|e| ser_err(&label, e))?;
                        for rp in rps {
                            let rr = arch.read_rec_rule(rp).map_err(|e| ser_err(&label, e))?;
                            groups[gid as usize].expr_ptrs.push(rr.rhs_expr_ptr);
                        }
                    }
                    OleanConstKind::Axiom { .. } => {
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: Vec::new(),
                            expr_ptrs: vec![entry.type_ptr],
                            is_quot: false,
                        });
                    }
                    OleanConstKind::Quot { .. } => {
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: Vec::new(),
                            expr_ptrs: vec![entry.type_ptr],
                            is_quot: true,
                        });
                    }
                    OleanConstKind::Theorem { value_ptr, .. } => {
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: Vec::new(),
                            expr_ptrs: vec![entry.type_ptr, value_ptr],
                            is_quot: false,
                        });
                    }
                    OleanConstKind::Opaque {
                        value_ptr,
                        is_unsafe: uflag,
                        all_list_ptr,
                    } => {
                        let peers = if uflag {
                            read_nlist(all_list_ptr, &mut self.env.names, &mut ncache)?
                        } else {
                            Vec::new()
                        };
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: peers,
                            expr_ptrs: vec![entry.type_ptr, value_ptr],
                            is_quot: false,
                        });
                    }
                    OleanConstKind::Def {
                        value_ptr,
                        safety,
                        all_list_ptr,
                        ..
                    } => {
                        let peers = if safety != OleanSafety::Safe {
                            read_nlist(all_list_ptr, &mut self.env.names, &mut ncache)?
                        } else {
                            Vec::new()
                        };
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: peers,
                            expr_ptrs: vec![entry.type_ptr, value_ptr],
                            is_quot: false,
                        });
                    }
                }
            }
            (ncache, c2g, groups, pnames)
        };

        self.slots[mid].private_indexed = true;
        for cn in provider_names {
            self.record_provider(cn, mid as u32);
        }
        let ng = groups.len();
        self.slots[mid].active = Some(ActiveConeModule {
            parts,
            is_root,
            name_cache,
            visited_expr_keys: HashSet::new(),
            const_to_group,
            groups,
            group_expanded: vec![false; ng],
        });
        Ok(())
    }

    fn ancestors_of(&mut self, start_mid: usize) -> &HashSet<usize> {
        if !self.ancestors_cache.contains_key(&start_mid) {
            let mut vis = HashSet::new();
            let mut q = VecDeque::new();
            for &imp in &self.slots[start_mid].imports {
                if vis.insert(imp) {
                    q.push_back(imp);
                }
            }
            while let Some(cur) = q.pop_front() {
                for &imp in &self.slots[cur].imports {
                    if vis.insert(imp) {
                        q.push_back(imp);
                    }
                }
            }
            self.ancestors_cache.insert(start_mid, vis);
        }
        self.ancestors_cache.get(&start_mid).expect("cached")
    }

    fn resolve_provider(&mut self, cname: NameId, from_mid: usize) -> Option<usize> {
        if let Some(ref act) = self.slots[from_mid].active
            && act.const_to_group.contains_key(&cname)
        {
            return Some(from_mid);
        }
        let p0 = *self.first_provider.get(&cname)? as usize;
        let Some(extras) = self.extra_providers.get(&cname).cloned() else {
            return Some(p0);
        };
        let anc = self.ancestors_of(from_mid).clone();
        let mut best_active: Option<usize> = None;
        let mut best_any: Option<usize> = None;
        for cand in std::iter::once(p0).chain(extras.into_iter().map(|x| x as usize)) {
            if anc.contains(&cand) {
                if self.slots[cand].active.is_some() && best_active.is_none_or(|b| cand < b) {
                    best_active = Some(cand);
                }
                if best_any.is_none_or(|b| cand < b) {
                    best_any = Some(cand);
                }
            }
        }
        Some(best_active.or(best_any).unwrap_or(p0))
    }

    fn request_const(
        &mut self,
        cname: NameId,
        from_mid: usize,
        worklist: &mut VecDeque<(usize, u32)>,
        workers: usize,
        rt: &ThreadPool,
    ) -> Result<(), KernelError> {
        let Some(target_mid) = self.resolve_provider(cname, from_mid) else {
            return Ok(());
        };
        self.activate_module(target_mid, false, workers, rt)?;
        let act = self.slots[target_mid].active.as_mut().expect("activated");
        if let Some(&gid) = act.const_to_group.get(&cname)
            && !act.group_expanded[gid as usize]
        {
            act.group_expanded[gid as usize] = true;
            worklist.push_back((target_mid, gid));
        }
        Ok(())
    }
}

fn topo_collect_active(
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
        return Err(KernelError::new(
            None,
            format!(
                "cyclic .olean module import involving `{}`",
                slots[mid].label
            ),
        ));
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

fn verify_olean_cone(
    norm_paths: &[PathBuf],
    roots: &[PathBuf],
    opts: &CheckOptions,
) -> Result<VerifiedExport, KernelError> {
    let workers = if opts.jobs > 0 {
        opts.jobs
    } else {
        std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
    };
    let rt = rayon::ThreadPoolBuilder::new()
        .num_threads(workers.max(1))
        .stack_size(16 * 1024 * 1024)
        .build()
        .map_err(|e| KernelError::new(None, format!("rayon pool failed: {e}")))?;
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

    let mut root_mids = Vec::with_capacity(norm_paths.len());
    for p in norm_paths {
        let canon = fs::canonicalize(p).map_err(|e| {
            KernelError::new(None, format!("failed opening `{}`: {e}", p.display()))
        })?;
        let inferred = infer_module_name_from_roots(&canon, roots);
        root_mids.push(cb.register_slot(canon, inferred));
    }

    cb.ensure_public_indexed(root_mids.clone(), workers, &rt)?;

    let mut worklist: VecDeque<(usize, u32)> = VecDeque::new();
    for &rmid in &root_mids {
        cb.activate_module(rmid, true, workers, &rt)?;
        if opts.required_constants.is_empty() {
            let act = cb.slots[rmid].active.as_mut().expect("root active");
            for gid in 0..act.groups.len() {
                if !act.group_expanded[gid] {
                    act.group_expanded[gid] = true;
                    worklist.push_back((rmid, gid as u32));
                }
            }
        }
    }

    let anchor_mid = root_mids.last().copied().unwrap_or(0);
    for req in &opts.required_constants {
        let req_nid = intern_dotted_name(&mut cb.env.names, req);
        cb.request_const(req_nid, anchor_mid, &mut worklist, workers, &rt)?;
    }

    while let Some((mid, gid)) = worklist.pop_front() {
        let mut deps_to_request: Vec<NameId> = Vec::new();
        {
            let label = cb.slots[mid].label.clone();
            let act = cb.slots[mid].active.as_mut().expect("active");
            let grp = &act.groups[gid as usize];
            if grp.is_quot {
                deps_to_request.extend_from_slice(&quot_prims);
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
            cb.request_const(dep, mid, &mut worklist, workers, &rt)?;
        }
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
            parts: act.parts,
            keep,
        });
    }

    verify_loaded_modules_with_env(cb.env, &loaded, opts)
}

pub(crate) fn load_olean_bytes(
    bytes: &[u8],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    verify_loaded_modules(
        &[LoadedModule {
            label: "<memory.olean>".to_owned(),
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

pub(crate) fn load_olean_paths(
    paths: &[PathBuf],
    extra_roots: &[PathBuf],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    if paths.is_empty() {
        return Err(KernelError::new(None, "no .olean files provided"));
    }
    let norm_paths: Vec<PathBuf> = paths.iter().map(|p| normalize_base_olean(p)).collect();
    let roots = discover_olean_roots(&norm_paths, extra_roots);

    let mut any_root_consts = !opts.required_constants.is_empty();
    let mut any_imports = false;
    let mut standalone_loaded = Vec::with_capacity(norm_paths.len());
    for p in &norm_paths {
        let canon = fs::canonicalize(p).map_err(|e| {
            KernelError::new(None, format!("failed opening `{}`: {e}", p.display()))
        })?;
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
            parts,
            keep: None,
        });
    }
    if !any_imports {
        return verify_loaded_modules(&standalone_loaded, opts, syntax);
    }
    drop(standalone_loaded);
    if any_root_consts && syntax.is_none() {
        return verify_olean_cone(&norm_paths, &roots, opts);
    }

    let (mut in_stack, mut visited_paths, mut visited_names, mut modules) =
        (HashSet::new(), HashSet::new(), HashSet::new(), Vec::new());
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
            &mut visited_names,
            &mut modules,
        )?;
    }
    verify_loaded_modules(&modules, opts, syntax)
}

/// Verifies one or more `.olean` (or `.olean.private`/`.olean.server`) module files and their
/// complete transitive `ModuleData.imports` DAG in a single shared kernel environment.
pub fn check_olean_paths(
    paths: &[PathBuf],
    extra_roots: &[PathBuf],
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    Ok(load_olean_paths(paths, extra_roots, opts, None)?.report)
}

pub(crate) fn load_path(
    path: &Path,
    extra_roots: &[PathBuf],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    let s = path.to_string_lossy();
    if s.ends_with(".olean") || s.ends_with(".olean.private") || s.ends_with(".olean.server") {
        return load_olean_paths(&[path.to_path_buf()], extra_roots, opts, syntax);
    }
    let bytes = fs::read(path)
        .map_err(|e| KernelError::new(None, format!("failed reading `{}`: {e}", path.display())))?;
    crate::import::load_bytes(&bytes, opts, syntax)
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
        let bytes = fs::read(path).map_err(|e| {
            KernelError::new(None, format!("failed reading `{}`: {e}", path.display()))
        })?;
        if flexser::is_olean_bytes(&bytes) {
            return check_olean_paths(&[path.to_path_buf()], extra_roots, opts);
        }
        return crate::import::check_bytes_auto(&bytes, opts);
    }
    let mut probe = fs::File::open(path)
        .map_err(|e| KernelError::new(None, format!("failed opening `{}`: {e}", path.display())))?;
    let mut head_buf = [0u8; 96];
    let mut filled = 0usize;
    while filled < head_buf.len() {
        match std::io::Read::read(&mut probe, &mut head_buf[filled..]) {
            Ok(0) => break,
            Ok(n) => filled += n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(KernelError::new(
                    None,
                    format!("failed reading `{}`: {e}", path.display()),
                ));
            }
        }
    }
    drop(probe);
    let head = &head_buf[..filled];
    if flexser::is_olean_bytes(head) {
        return check_olean_paths(&[path.to_path_buf()], extra_roots, opts);
    }
    if head.starts_with(&crate::import::LEANKER_MAGIC) {
        let bytes = fs::read(path).map_err(|e| {
            KernelError::new(None, format!("failed reading `{}`: {e}", path.display()))
        })?;
        return crate::import::check_leanker_frame(&bytes, opts);
    }
    let file = fs::File::open(path)
        .map_err(|e| KernelError::new(None, format!("failed opening `{}`: {e}", path.display())))?;
    let file_len = file.metadata().map_or(0, |m| m.len());
    crate::import::check_ndjson_file(file, file_len, opts)
}

/// Decodes top-level `Def`, `Theorem`, `Axiom`, and `Opaque` declarations directly from a binary
/// Lean 4 `.olean` module bundle into `env`'s arenas without mutating `env`'s constant table.
pub fn decode_olean_path_decls(
    path: &Path,
    env: &mut Environment,
) -> Result<Vec<(ConstantInfo, Option<ExprId>)>, KernelError> {
    let base = normalize_base_olean(path);
    let canon = fs::canonicalize(&base)
        .map_err(|e| KernelError::new(None, format!("failed opening `{}`: {e}", base.display())))?;
    let label = canon.display().to_string();
    let parts = read_olean_bundle(&canon)?;
    let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
    let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
    let n_consts = arch.constants_len().map_err(|e| ser_err(&label, e))?;
    let mut caches = ModuleDecodeCaches {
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
