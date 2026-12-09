// SPDX-License-Identifier: BSD-2-Clause

//! Unified 16-byte hash-consed expression & explicit-substitution DAG (`ExprArena`)
//! backed by `dct8::TypedBank` and `stria::InternTable`.
//!
//! Enforces the single-representation invariant: every syntactic term and every
//! lazy `BVar`-closed substitution closure `ExprKind::Subst(inner, env_id)` is an
//! interned 16-byte [`ExprId`] (`[u32; 4]`, 4 nodes per 64B cache line).

use std::sync::Arc;

use dct8::{BankId, BankSlice, TypedBank};
use stria::{FlatMap, InternTable, hash_u64_pair};

use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::NatLit;

/// Identifier of an interned expression node.
pub type ExprId = u32;
/// Identifier of a local free variable created during binder opening.
pub type FVarId = u32;
/// Identifier of an interned, FV-pruned `BVar`-closed substitution environment (`0` = empty).
pub type EnvId = u32;

/// Canonical empty substitution environment handle.
pub const EMPTY_ENV: EnvId = 0;

/// Binder annotation (`default`, `implicit`, `strictImplicit`, `instImplicit`).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinderInfo {
    /// Explicit `(x : A)`.
    Default = 0,
    /// Implicit `{x : A}`.
    Implicit = 1,
    /// Strict implicit `{{x : A}}`.
    StrictImplicit = 2,
    /// Typeclass instance `[x : A]`.
    InstImplicit = 3,
}

/// Canonical expression constructor stored in [`ExprArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExprKind {
    /// Bound de Bruijn index `#idx`.
    BVar(u32),
    /// Local free variable `fvar_id`.
    FVar(FVarId),
    /// Universe `Sort u`.
    Sort(LevelId),
    /// Global constant `c.{u_1, ...}`.
    Const(NameId, BankSlice<LevelId>),
    /// Application `f a`.
    App(ExprId, ExprId),
    /// Lambda `fun (x : ty) => body`.
    Lam(NameId, BinderInfo, ExprId, ExprId),
    /// Dependent product `forall (x : ty), body`.
    Pi(NameId, BinderInfo, ExprId, ExprId),
    /// Let-binding `let x : ty := val; body`.
    Let(NameId, ExprId, ExprId, ExprId),
    /// Native natural number literal.
    NatVal(u32),
    /// Native UTF-8 string literal.
    StrVal(u32),
    /// Structure projection `struct_expr.idx` on `struct_name`.
    Proj(NameId, u32, ExprId),
    /// Explicit `BVar`-closed substitution closure `inner[env_id]` (`loose_bvar_range == 0`).
    Subst(ExprId, EnvId),
}

pub(crate) const FLAG_HAS_FVAR: u8 = 1 << 0;
pub(crate) const FLAG_HAS_LEVEL_PARAM: u8 = 1 << 1;
pub(crate) const FLAG_OVERLAY: u8 = 1 << 2;
pub(crate) const FLAG_HAS_UNSAFE: u8 = 1 << 3;
const CONTENT_FLAGS_MASK: u8 = FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM | FLAG_HAS_UNSAFE;

const LAZY_MEMO_THRESHOLD: u32 = 32;
pub(crate) const MAX_PACKED_BVAR_RANGE: u32 = 0x00FF_FFFF;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TransientScope {
    UnsealOnExit,
    ResetEmptyOverlay,
    KeepOverlay,
}

const TAG_BVAR: u8 = 0;
const TAG_FVAR: u8 = 1;
const TAG_SORT: u8 = 2;
const TAG_CONST: u8 = 3;
const TAG_APP: u8 = 4;
const TAG_LAM: u8 = 5;
const TAG_PI: u8 = 6;
const TAG_LET: u8 = 7;
const TAG_NAT: u8 = 8;
const TAG_STR: u8 = 9;
const TAG_PROJ: u8 = 10;
const TAG_SUBST: u8 = 11;

const MASK_EXT_BIT: u64 = 1u64 << 63;
const MASK_DENSE_BIT: u64 = 1u64 << 62;
const MAX_BITSET_WORDS: usize = 16; // Exact FV-pruning up to binder depth 1024; O(1) Dense above 1024.

/// Compact 16-byte expression node (`4` nodes per 64B cache line, zero padding).
/// `w0`: `[3..0] = tag`, `[7..4] = flags`, `[31..8] = saturating_bvar_range` (24-bit).
#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct ExprEntry {
    w0: u32,
    w1: u32,
    w2: u32,
    w3: u32,
}

const _: () = assert!(std::mem::size_of::<ExprEntry>() == 16);

impl ExprEntry {
    #[inline(always)]
    pub(crate) fn pack(tag: u8, flags: u8, bvar_range: u32, w1: u32, w2: u32, w3: u32) -> Self {
        let r = bvar_range.min(MAX_PACKED_BVAR_RANGE);
        let w0 = (tag as u32) | (((flags & 0xF) as u32) << 4) | (r << 8);
        Self { w0, w1, w2, w3 }
    }

    #[inline(always)]
    fn tag(self) -> u8 {
        (self.w0 & 0xF) as u8
    }

    #[inline(always)]
    fn flags(self) -> u8 {
        ((self.w0 >> 4) & 0xF) as u8
    }

    #[inline(always)]
    fn clear_overlay_flag(&mut self) {
        self.w0 &= !((FLAG_OVERLAY as u32) << 4);
    }

    #[inline(always)]
    fn packed_bvar_range(self) -> u32 {
        self.w0 >> 8
    }

    #[inline(always)]
    fn same_non_const(self, other: Self) -> bool {
        self.tag() == other.tag()
            && self.w1 == other.w1
            && self.w2 == other.w2
            && self.w3 == other.w3
    }

    #[inline(always)]
    fn hash_non_const(self) -> u64 {
        let a = ((self.tag() as u64) << 32) | (self.w3 as u64);
        let b = ((self.w1 as u64) << 32) | (self.w2 as u64);
        hash_u64_pair(a, b)
    }

    #[inline(always)]
    fn hash_const(name: NameId, us: &[LevelId]) -> u64 {
        let mut acc = hash_u64_pair(TAG_CONST as u64, name as u64);
        for &u in us {
            acc = hash_u64_pair(acc, u as u64);
        }
        acc
    }

    #[inline(always)]
    fn hash_in(self, llists: &TypedBank<LevelId>, ll_offset: u32) -> u64 {
        if self.tag() == TAG_CONST {
            let us = if self.w3 == 0 {
                &[][..]
            } else {
                llists.slice(BankSlice::from_raw(self.w2 - ll_offset, self.w3))
            };
            Self::hash_const(self.w1, us)
        } else {
            self.hash_non_const()
        }
    }

    #[inline(always)]
    fn kind(self) -> ExprKind {
        match self.tag() {
            TAG_BVAR => ExprKind::BVar(self.w1),
            TAG_FVAR => ExprKind::FVar(self.w1),
            TAG_SORT => ExprKind::Sort(self.w1),
            TAG_CONST => ExprKind::Const(self.w1, BankSlice::from_raw(self.w2, self.w3)),
            TAG_APP => ExprKind::App(self.w1, self.w2),
            TAG_LAM => ExprKind::Lam(0, BinderInfo::Default, self.w1, self.w2),
            TAG_PI => ExprKind::Pi(0, BinderInfo::Default, self.w1, self.w2),
            TAG_LET => ExprKind::Let(0, self.w1, self.w2, self.w3),
            TAG_NAT => ExprKind::NatVal(self.w1),
            TAG_STR => ExprKind::StrVal(self.w1),
            TAG_PROJ => ExprKind::Proj(self.w1, self.w2, self.w3),
            TAG_SUBST => ExprKind::Subst(self.w1, self.w2),
            _ => unreachable!(),
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
struct EnvMeta {
    start: u32,
    len_and_flags: u32,
}

impl EnvMeta {
    #[inline(always)]
    const fn pack(start: u32, len: u32, flags: u8) -> Self {
        Self {
            start,
            len_and_flags: (len << 8) | (flags as u32),
        }
    }

    #[inline(always)]
    const fn len(self) -> u32 {
        self.len_and_flags >> 8
    }

    #[inline(always)]
    const fn flags(self) -> u8 {
        (self.len_and_flags & 0xFF) as u8
    }
}

#[inline(always)]
fn hash_expr_slice(vals: &[ExprId]) -> u64 {
    let mut acc = hash_u64_pair(0x9E37_79B9, vals.len() as u64);
    let mut i = 0;
    while i + 1 < vals.len() {
        acc = hash_u64_pair(acc, ((vals[i] as u64) << 32) | (vals[i + 1] as u64));
        i += 2;
    }
    if i < vals.len() {
        acc = hash_u64_pair(acc, vals[i] as u64);
    }
    acc
}

/// Tip-optimistic de Bruijn Level active environment handle over [`ActiveEnvBank`].
/// Addresses inner bindings at `pos = len - 1 - idx` (`idx < len`) in 1 array read,
/// falling back to pruned `(base_expr, base_env)` at `idx - len` with zero prefix copy.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ActiveEnv {
    base_expr: ExprId,
    base_env: EnvId,
    start: u32,
    pub(crate) len: u32,
    lane: u8,
}

impl ActiveEnv {
    #[inline(always)]
    pub(crate) const fn from_subst(base_expr: ExprId, base_env: EnvId, lane: u8) -> Self {
        Self {
            base_expr,
            base_env,
            start: 0,
            len: 0,
            lane,
        }
    }
}

/// Append-only 2-lane flat stack backing [`ActiveEnv`] telescopes during `infer_type`.
/// Separate lanes (`0` = opaque telescope, `1` = applied telescope) prevent alternating
/// tip invalidation on curried $\beta$-redexes (`(fun x_1..x_n => b) a_1..a_n`).
#[derive(Clone, Debug, Default)]
pub(crate) struct ActiveEnvBank {
    lanes: [Vec<ExprId>; 2],
}

impl ActiveEnvBank {
    #[inline]
    pub(crate) fn new() -> Self {
        Self {
            lanes: [Vec::with_capacity(256), Vec::with_capacity(256)],
        }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        for l in &mut self.lanes {
            if l.capacity() > 65_536 {
                *l = Vec::with_capacity(256);
            } else {
                l.clear();
            }
        }
    }

    #[inline(always)]
    pub(crate) fn push(&mut self, env: ActiveEnv, val: ExprId) -> ActiveEnv {
        let buf = &mut self.lanes[(env.lane & 1) as usize];
        if env.len == 0 {
            let start = buf.len() as u32;
            buf.push(val);
            return ActiveEnv {
                base_expr: env.base_expr,
                base_env: env.base_env,
                start,
                len: 1,
                lane: env.lane,
            };
        }
        if (env.start + env.len) as usize == buf.len() {
            buf.push(val);
            return ActiveEnv {
                base_expr: env.base_expr,
                base_env: env.base_env,
                start: env.start,
                len: env.len + 1,
                lane: env.lane,
            };
        }
        let new_start = buf.len() as u32;
        buf.reserve(env.len as usize + 1);
        let s = env.start as usize;
        let e = s + env.len as usize;
        buf.extend_from_within(s..e);
        buf.push(val);
        ActiveEnv {
            base_expr: env.base_expr,
            base_env: env.base_env,
            start: new_start,
            len: env.len + 1,
            lane: env.lane,
        }
    }

    #[inline(always)]
    pub(crate) fn lookup(&self, exprs: &ExprArena, env: ActiveEnv, idx: u32) -> ExprId {
        if idx < env.len {
            let pos = (env.start + env.len - 1 - idx) as usize;
            self.lanes[(env.lane & 1) as usize][pos]
        } else {
            exprs.lookup_pruned_env(env.base_expr, env.base_env, idx - env.len)
        }
    }
}

/// Active explicit-substitution scope inside the Call-by-Need Krivine WHNF machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct KEnv {
    base_expr: ExprId,
    base_env: EnvId,
    start: u32,
    pub(crate) len: u32,
}

impl KEnv {
    pub(crate) const EMPTY: Self = Self {
        base_expr: 0,
        base_env: EMPTY_ENV,
        start: 0,
        len: 0,
    };

    #[inline(always)]
    pub(crate) const fn is_empty(self) -> bool {
        self.base_env == EMPTY_ENV && self.len == 0
    }

    #[inline(always)]
    pub(crate) const fn from_subst(base_expr: ExprId, base_env: EnvId) -> Self {
        Self {
            base_expr,
            base_env,
            start: 0,
            len: 0,
        }
    }
}

/// Unmaterialized closure `(expr, env)` inside the Call-by-Need Krivine WHNF machine.
#[derive(Clone, Copy, Debug)]
pub(crate) struct KTerm {
    pub(crate) expr: ExprId,
    pub(crate) env: KEnv,
}

impl KTerm {
    #[inline(always)]
    pub(crate) const fn closed(expr: ExprId) -> Self {
        Self {
            expr,
            env: KEnv::EMPTY,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct KSlot {
    term: KTerm,
    reads: u8,
}

/// Call-by-Need thunk store for WHNF reduction, avoiding arena interning on passive/linear args.
#[derive(Clone, Debug, Default)]
pub(crate) struct KrivineBank {
    slots: Vec<KSlot>,
    work: Vec<(usize, bool)>,
}

impl KrivineBank {
    #[inline]
    pub(crate) fn new() -> Self {
        Self {
            slots: Vec::with_capacity(1024),
            work: Vec::with_capacity(32),
        }
    }

    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        if self.slots.capacity() > 131_072 {
            self.slots = Vec::with_capacity(1024);
        } else {
            self.slots.clear();
        }
        self.work.clear();
    }

    #[inline]
    fn normalize_for_push(
        &mut self,
        exprs: &mut ExprArena,
        term: KTerm,
        subst_counter: &mut u64,
    ) -> KTerm {
        if term.env.is_empty() || exprs.loose_bvar_range(term.expr) == 0 {
            return KTerm::closed(term.expr);
        }
        let ent = exprs.entry(term.expr);
        if ent.tag() == TAG_BVAR {
            let idx = ent.w1;
            if idx >= term.env.len {
                return KTerm::closed(exprs.lookup_pruned_env(
                    term.env.base_expr,
                    term.env.base_env,
                    idx - term.env.len,
                ));
            }
            let pos = (term.env.start + term.env.len - 1 - idx) as usize;
            let slot = self.slots[pos];
            if slot.term.env.is_empty() {
                return slot.term;
            }
            if slot.reads == 0 {
                self.slots[pos].reads = 1;
                return slot.term;
            }
            let id = self.force_slot(exprs, pos, subst_counter);
            return KTerm::closed(id);
        }
        term
    }

    #[inline]
    pub(crate) fn push(
        &mut self,
        env: KEnv,
        raw_term: KTerm,
        exprs: &mut ExprArena,
        subst_counter: &mut u64,
    ) -> KEnv {
        let term = self.normalize_for_push(exprs, raw_term, subst_counter);
        let slot = KSlot { term, reads: 0 };
        if env.len == 0 {
            let start = self.slots.len() as u32;
            self.slots.push(slot);
            return KEnv {
                base_expr: env.base_expr,
                base_env: env.base_env,
                start,
                len: 1,
            };
        }
        if (env.start + env.len) as usize == self.slots.len() {
            self.slots.push(slot);
            return KEnv {
                base_expr: env.base_expr,
                base_env: env.base_env,
                start: env.start,
                len: env.len + 1,
            };
        }
        let new_start = self.slots.len() as u32;
        self.slots.reserve(env.len as usize + 1);
        let s = env.start as usize;
        let e = s + env.len as usize;
        self.slots.extend_from_within(s..e);
        self.slots.push(slot);
        KEnv {
            base_expr: env.base_expr,
            base_env: env.base_env,
            start: new_start,
            len: env.len + 1,
        }
    }

    #[inline]
    pub(crate) fn resolve_bvar(
        &mut self,
        exprs: &mut ExprArena,
        env: KEnv,
        idx: u32,
        subst_counter: &mut u64,
    ) -> KTerm {
        if idx >= env.len {
            return KTerm::closed(exprs.lookup_pruned_env(
                env.base_expr,
                env.base_env,
                idx - env.len,
            ));
        }
        let pos = (env.start + env.len - 1 - idx) as usize;
        let slot = self.slots[pos];
        if slot.term.env.is_empty() {
            return slot.term;
        }
        if slot.reads == 0 {
            self.slots[pos].reads = 1;
            return slot.term;
        }
        let id = self.force_slot(exprs, pos, subst_counter);
        KTerm::closed(id)
    }

    fn force_slot(
        &mut self,
        exprs: &mut ExprArena,
        root_pos: usize,
        subst_counter: &mut u64,
    ) -> ExprId {
        if self.slots[root_pos].term.env.is_empty() {
            return self.slots[root_pos].term.expr;
        }
        self.work.clear();
        self.work.push((root_pos, false));
        while let Some((pos, post)) = self.work.pop() {
            let t = self.slots[pos].term;
            if t.env.is_empty() {
                continue;
            }
            if exprs.loose_bvar_range(t.expr) == 0 {
                self.slots[pos].term = KTerm::closed(t.expr);
                continue;
            }
            if t.env.len == 0 {
                *subst_counter += 1;
                let id = exprs.mk_subst_sub(t.expr, t.env.base_expr, t.env.base_env);
                self.slots[pos].term = KTerm::closed(id);
                continue;
            }
            if !post {
                self.work.push((pos, true));
                exprs.collect_fv_indices(t.expr, |idx| {
                    if idx < t.env.len {
                        let cpos = (t.env.start + t.env.len - 1 - idx) as usize;
                        if !self.slots[cpos].term.env.is_empty() {
                            self.work.push((cpos, false));
                        }
                    }
                });
            } else {
                let mut buf = std::mem::take(&mut exprs.subst_scratch);
                buf.clear();
                exprs.collect_fv_indices(t.expr, |idx| {
                    let v = if idx < t.env.len {
                        let cpos = (t.env.start + t.env.len - 1 - idx) as usize;
                        debug_assert!(self.slots[cpos].term.env.is_empty());
                        self.slots[cpos].term.expr
                    } else {
                        exprs.lookup_pruned_env(t.env.base_expr, t.env.base_env, idx - t.env.len)
                    };
                    buf.push(v);
                });
                let env_id = exprs.intern_env(&buf);
                exprs.subst_scratch = buf;
                *subst_counter += 1;
                let id = exprs.mk_subst_raw(t.expr, env_id);
                self.slots[pos].term = KTerm::closed(id);
            }
        }
        self.slots[root_pos].term.expr
    }

    #[inline]
    pub(crate) fn materialize(
        &mut self,
        exprs: &mut ExprArena,
        term: KTerm,
        subst_counter: &mut u64,
    ) -> ExprId {
        if term.env.is_empty() || exprs.loose_bvar_range(term.expr) == 0 {
            return term.expr;
        }
        let ent = exprs.entry(term.expr);
        if ent.tag() == TAG_BVAR {
            let idx = ent.w1;
            if idx >= term.env.len {
                return exprs.lookup_pruned_env(
                    term.env.base_expr,
                    term.env.base_env,
                    idx - term.env.len,
                );
            }
            let pos = (term.env.start + term.env.len - 1 - idx) as usize;
            return self.force_slot(exprs, pos, subst_counter);
        }
        if term.env.len == 0 {
            *subst_counter += 1;
            return exprs.mk_subst_sub(term.expr, term.env.base_expr, term.env.base_env);
        }
        let mut unforced = Vec::new();
        exprs.collect_fv_indices(term.expr, |idx| {
            if idx < term.env.len {
                let cpos = (term.env.start + term.env.len - 1 - idx) as usize;
                if !self.slots[cpos].term.env.is_empty() {
                    unforced.push(cpos);
                }
            }
        });
        for cpos in unforced {
            let _ = self.force_slot(exprs, cpos, subst_counter);
        }
        let mut buf = std::mem::take(&mut exprs.subst_scratch);
        buf.clear();
        exprs.collect_fv_indices(term.expr, |idx| {
            let v = if idx < term.env.len {
                let cpos = (term.env.start + term.env.len - 1 - idx) as usize;
                self.slots[cpos].term.expr
            } else {
                exprs.lookup_pruned_env(term.env.base_expr, term.env.base_env, idx - term.env.len)
            };
            buf.push(v);
        });
        let env_id = exprs.intern_env(&buf);
        exprs.subst_scratch = buf;
        *subst_counter += 1;
        exprs.mk_subst_raw(term.expr, env_id)
    }
}

#[derive(Clone, Debug)]
struct ExprBase {
    nodes: TypedBank<ExprEntry>,
    nodes_mask: TypedBank<u64>,
    mask_words: TypedBank<u64>,
    level_lists: TypedBank<LevelId>,
    intern: InternTable,
    env_elems: TypedBank<ExprId>,
    env_meta: TypedBank<EnvMeta>,
    env_intern: InternTable,
    nats: Vec<NatLit>,
    nat_intern: FlatMap<NatLit, u32>,
    strings: Vec<String>,
    str_intern: FlatMap<String, u32>,
    overflow_bvar: FlatMap<ExprId, u32>,
}

/// Hash-consed expression & explicit-substitution DAG with O(1) read-only `Arc` base fork.
#[derive(Clone, Debug)]
pub struct ExprArena {
    base: Option<Arc<ExprBase>>,
    base_nodes: u32,
    base_mw: u32,
    base_ll: u32,
    base_envs: u32,
    base_ee: u32,
    base_nats: u32,
    base_strs: u32,
    nodes: TypedBank<ExprEntry>,
    nodes_mask: TypedBank<u64>,
    mask_words: TypedBank<u64>,
    level_lists: TypedBank<LevelId>,
    intern: InternTable,
    env_elems: TypedBank<ExprId>,
    env_meta: TypedBank<EnvMeta>,
    env_intern: InternTable,
    nats: Vec<NatLit>,
    nat_intern: FlatMap<NatLit, u32>,
    strings: Vec<String>,
    str_intern: FlatMap<String, u32>,
    overflow_bvar: FlatMap<ExprId, u32>,
    inst_memo: FlatMap<(ExprId, u32), ExprId>,
    lvl_memo: FlatMap<ExprId, ExprId>,
    depth_work: Vec<(ExprId, u32, u8)>,
    depth_out: Vec<ExprId>,
    subst_scratch: Vec<ExprId>,
}

impl Default for ExprArena {
    fn default() -> Self {
        Self::new()
    }
}

impl ExprArena {
    /// Creates an empty [`ExprArena`] with pre-sized hash-consing tables.
    #[inline]
    pub fn new() -> Self {
        Self::with_node_capacity(4096)
    }

    /// Creates an empty [`ExprArena`] pre-sized for `cap` unique expression nodes.
    pub fn with_node_capacity(cap: usize) -> Self {
        let cap = cap.max(4096);
        Self {
            base: None,
            base_nodes: 0,
            base_mw: 0,
            base_ll: 0,
            base_envs: 0,
            base_ee: 0,
            base_nats: 0,
            base_strs: 0,
            nodes: TypedBank::with_limits(cap, TypedBank::<ExprEntry>::DEFAULT_MAX_ITEMS),
            nodes_mask: TypedBank::with_limits(cap, TypedBank::<u64>::DEFAULT_MAX_ITEMS),
            mask_words: TypedBank::with_limits(256, TypedBank::<u64>::DEFAULT_MAX_ITEMS),
            level_lists: TypedBank::with_limits(
                (cap / 16).max(1024),
                TypedBank::<LevelId>::DEFAULT_MAX_ITEMS,
            ),
            intern: InternTable::with_capacity(cap),
            env_elems: TypedBank::with_limits(1024, TypedBank::<ExprId>::DEFAULT_MAX_ITEMS),
            env_meta: TypedBank::with_limits(512, TypedBank::<EnvMeta>::DEFAULT_MAX_ITEMS),
            env_intern: InternTable::with_capacity(512),
            nats: Vec::new(),
            nat_intern: FlatMap::new(),
            strings: Vec::new(),
            str_intern: FlatMap::new(),
            overflow_bvar: FlatMap::new(),
            inst_memo: FlatMap::with_capacity(128),
            lvl_memo: FlatMap::with_capacity(128),
            depth_work: Vec::with_capacity(64),
            depth_out: Vec::with_capacity(64),
            subst_scratch: Vec::with_capacity(32),
        }
    }

    /// Zero-allocation placeholder used during [`crate::Environment::with_tc`].
    #[inline]
    pub(crate) fn empty_placeholder() -> Self {
        Self {
            base: None,
            base_nodes: 0,
            base_mw: 0,
            base_ll: 0,
            base_envs: 0,
            base_ee: 0,
            base_nats: 0,
            base_strs: 0,
            nodes: TypedBank::with_limits(0, 0),
            nodes_mask: TypedBank::with_limits(0, 0),
            mask_words: TypedBank::with_limits(0, 0),
            level_lists: TypedBank::with_limits(0, 0),
            intern: InternTable::new(),
            env_elems: TypedBank::with_limits(0, 0),
            env_meta: TypedBank::with_limits(0, 0),
            env_intern: InternTable::new(),
            nats: Vec::new(),
            nat_intern: FlatMap::new(),
            strings: Vec::new(),
            str_intern: FlatMap::new(),
            overflow_bvar: FlatMap::new(),
            inst_memo: FlatMap::new(),
            lvl_memo: FlatMap::new(),
            depth_work: Vec::new(),
            depth_out: Vec::new(),
            subst_scratch: Vec::new(),
        }
    }

    /// Seals current expressions into an immutable `Arc` base so parallel workers fork in O(1).
    pub fn seal_shared(&mut self) {
        if self.base.is_some() && self.nodes.is_empty() {
            return;
        }
        if let Some(prev) = self.base.take() {
            let tot_n = prev.nodes.len() + self.nodes.len();
            let tot_mw = prev.mask_words.len() + self.mask_words.len();
            let tot_l = prev.level_lists.len() + self.level_lists.len();
            let tot_ee = prev.env_elems.len() + self.env_elems.len();
            let tot_em = prev.env_meta.len() + self.env_meta.len();
            let mut mn =
                TypedBank::with_limits(tot_n.max(64), TypedBank::<ExprEntry>::DEFAULT_MAX_ITEMS);
            let mut mm = TypedBank::with_limits(tot_n.max(64), TypedBank::<u64>::DEFAULT_MAX_ITEMS);
            let mut mmw =
                TypedBank::with_limits(tot_mw.max(32), TypedBank::<u64>::DEFAULT_MAX_ITEMS);
            let mut ml =
                TypedBank::with_limits(tot_l.max(32), TypedBank::<LevelId>::DEFAULT_MAX_ITEMS);
            let mut mi = InternTable::with_capacity(tot_n.max(64));
            let mut mee =
                TypedBank::with_limits(tot_ee.max(32), TypedBank::<ExprId>::DEFAULT_MAX_ITEMS);
            let mut mem =
                TypedBank::with_limits(tot_em.max(32), TypedBank::<EnvMeta>::DEFAULT_MAX_ITEMS);
            let mut mei = InternTable::with_capacity(tot_em.max(32));

            for b in [&prev.mask_words, &self.mask_words] {
                for i in 0..b.len() as u32 {
                    let _ = mmw.push(*b.get(BankId::from_raw(i)));
                }
            }
            for b in [&prev.level_lists, &self.level_lists] {
                for i in 0..b.len() as u32 {
                    let _ = ml.push(*b.get(BankId::from_raw(i)));
                }
            }
            for b in [&prev.env_elems, &self.env_elems] {
                for i in 0..b.len() as u32 {
                    let _ = mee.push(*b.get(BankId::from_raw(i)));
                }
            }
            for b in [&prev.env_meta, &self.env_meta] {
                for i in 0..b.len() as u32 {
                    let meta = *b.get(BankId::from_raw(i));
                    let eid = mem.push(meta).expect("env meta cap").raw() + 1;
                    let h = hash_expr_slice(mee.slice(BankSlice::from_raw(meta.start, meta.len())));
                    mei.insert_unique(h, eid, |id| {
                        let m = *mem.get(BankId::from_raw(id - 1));
                        hash_expr_slice(mee.slice(BankSlice::from_raw(m.start, m.len())))
                    });
                }
            }
            for (is_ov, nb, mb) in [
                (false, &prev.nodes, &prev.nodes_mask),
                (true, &self.nodes, &self.nodes_mask),
            ] {
                for i in 0..nb.len() as u32 {
                    let mut e = *nb.get(BankId::from_raw(i));
                    if is_ov {
                        e.clear_overlay_flag();
                    }
                    let _ = mm.push(*mb.get(BankId::from_raw(i)));
                    let h = e.hash_in(&ml, 0);
                    let id = mn.push(e).expect("expr cap").raw();
                    mi.insert_unique(h, id, |idx| mn.get(BankId::from_raw(idx)).hash_in(&ml, 0));
                }
            }
            let mut mnats = prev.nats.clone();
            mnats.extend_from_slice(&self.nats);
            let mut mni = prev.nat_intern.clone();
            for (i, nl) in self.nats.iter().enumerate() {
                mni.insert(nl.clone(), self.base_nats + i as u32);
            }
            let mut mstrs = prev.strings.clone();
            mstrs.extend_from_slice(&self.strings);
            let mut msi = prev.str_intern.clone();
            for (i, st) in self.strings.iter().enumerate() {
                msi.insert(st.clone(), self.base_strs + i as u32);
            }
            let mut mov = prev.overflow_bvar.clone();
            for (&k, &v) in self.overflow_bvar.iter() {
                mov.insert(k, v);
            }
            self.base_nodes = mn.len() as u32;
            self.base_mw = mmw.len() as u32;
            self.base_ll = ml.len() as u32;
            self.base_envs = mem.len() as u32;
            self.base_ee = mee.len() as u32;
            self.base_nats = mnats.len() as u32;
            self.base_strs = mstrs.len() as u32;
            self.base = Some(Arc::new(ExprBase {
                nodes: mn,
                nodes_mask: mm,
                mask_words: mmw,
                level_lists: ml,
                intern: mi,
                env_elems: mee,
                env_meta: mem,
                env_intern: mei,
                nats: mnats,
                nat_intern: mni,
                strings: mstrs,
                str_intern: msi,
                overflow_bvar: mov,
            }));
            self.reset_worker_overlay();
        } else {
            let nodes = std::mem::replace(
                &mut self.nodes,
                TypedBank::with_limits(64, TypedBank::<ExprEntry>::DEFAULT_MAX_ITEMS),
            );
            let nodes_mask = std::mem::replace(
                &mut self.nodes_mask,
                TypedBank::with_limits(64, TypedBank::<u64>::DEFAULT_MAX_ITEMS),
            );
            let mask_words = std::mem::replace(
                &mut self.mask_words,
                TypedBank::with_limits(32, TypedBank::<u64>::DEFAULT_MAX_ITEMS),
            );
            let level_lists = std::mem::replace(
                &mut self.level_lists,
                TypedBank::with_limits(32, TypedBank::<LevelId>::DEFAULT_MAX_ITEMS),
            );
            let intern = std::mem::replace(&mut self.intern, InternTable::with_capacity(64));
            let env_elems = std::mem::replace(
                &mut self.env_elems,
                TypedBank::with_limits(64, TypedBank::<ExprId>::DEFAULT_MAX_ITEMS),
            );
            let env_meta = std::mem::replace(
                &mut self.env_meta,
                TypedBank::with_limits(32, TypedBank::<EnvMeta>::DEFAULT_MAX_ITEMS),
            );
            let env_intern =
                std::mem::replace(&mut self.env_intern, InternTable::with_capacity(32));
            let nats = std::mem::take(&mut self.nats);
            let nat_intern = std::mem::take(&mut self.nat_intern);
            let strings = std::mem::take(&mut self.strings);
            let str_intern = std::mem::take(&mut self.str_intern);
            let overflow_bvar = std::mem::take(&mut self.overflow_bvar);
            self.base_nodes = nodes.len() as u32;
            self.base_mw = mask_words.len() as u32;
            self.base_ll = level_lists.len() as u32;
            self.base_envs = env_meta.len() as u32;
            self.base_ee = env_elems.len() as u32;
            self.base_nats = nats.len() as u32;
            self.base_strs = strings.len() as u32;
            self.base = Some(Arc::new(ExprBase {
                nodes,
                nodes_mask,
                mask_words,
                level_lists,
                intern,
                env_elems,
                env_meta,
                env_intern,
                nats,
                nat_intern,
                strings,
                str_intern,
                overflow_bvar,
            }));
        }
    }

    /// Enters an O(1) zero-copy transient overlay scope over the base arena without
    /// discarding pre-existing live overlay nodes.
    #[inline]
    pub(crate) fn begin_transient_scope(&mut self) -> TransientScope {
        if self.base.is_none() {
            self.seal_shared();
            TransientScope::UnsealOnExit
        } else if self.nodes.is_empty() {
            TransientScope::ResetEmptyOverlay
        } else {
            TransientScope::KeepOverlay
        }
    }

    /// Returns `true` when sealed onto an immutable shared `Arc` base.
    #[inline(always)]
    pub(crate) fn has_base(&self) -> bool {
        self.base.is_some()
    }

    /// Exits a transient verification scope opened by [`Self::begin_transient_scope`].
    /// Returns `true` if overlay expressions allocated inside the scope were discarded.
    pub(crate) fn end_transient_scope(&mut self, scope: TransientScope) -> bool {
        match scope {
            TransientScope::UnsealOnExit => {
                let b = Arc::into_inner(self.base.take().expect("transient base"))
                    .expect("sole transient base owner");
                self.base_nodes = 0;
                self.base_mw = 0;
                self.base_ll = 0;
                self.base_envs = 0;
                self.base_ee = 0;
                self.base_nats = 0;
                self.base_strs = 0;
                self.nodes = b.nodes;
                self.nodes_mask = b.nodes_mask;
                self.mask_words = b.mask_words;
                self.level_lists = b.level_lists;
                self.intern = b.intern;
                self.env_elems = b.env_elems;
                self.env_meta = b.env_meta;
                self.env_intern = b.env_intern;
                self.nats = b.nats;
                self.nat_intern = b.nat_intern;
                self.strings = b.strings;
                self.str_intern = b.str_intern;
                self.overflow_bvar = b.overflow_bvar;
                self.inst_memo.clear();
                self.lvl_memo.clear();
                true
            }
            TransientScope::ResetEmptyOverlay => {
                self.reset_worker_overlay();
                true
            }
            TransientScope::KeepOverlay => {
                self.inst_memo.clear();
                self.lvl_memo.clear();
                false
            }
        }
    }

    /// Epoch-resets the worker overlay in O(1) while retaining warm bank/table capacities.
    pub fn reset_worker_overlay(&mut self) {
        self.nodes.reset_and_trim(1_048_576);
        self.nodes_mask.reset_and_trim(1_048_576);
        self.mask_words.reset_and_trim(65_536);
        self.level_lists.reset_and_trim(65_536);
        self.intern.clear();
        self.env_elems.reset_and_trim(1_048_576);
        self.env_meta.reset_and_trim(262_144);
        self.env_intern.clear();
        self.nats.clear();
        self.nat_intern.clear();
        self.strings.clear();
        self.str_intern.clear();
        self.overflow_bvar.clear();
        self.inst_memo.clear();
        self.lvl_memo.clear();
    }

    /// Approximate resident byte footprint of the mutable worker overlay (`32 MiB` quota check).
    #[inline]
    pub fn overlay_bytes(&self) -> usize {
        self.nodes.len() * 32
            + self.env_elems.len() * 4
            + self.env_meta.len() * 16
            + self.mask_words.len() * 8
            + self.level_lists.len() * 4
    }

    /// Forks a zero-copy worker overlay in O(1) when [`Self::seal_shared`] has been called.
    #[inline]
    pub fn fork(&self) -> Self {
        if self.base.is_some() && self.nodes.is_empty() {
            Self {
                base: self.base.clone(),
                base_nodes: self.base_nodes,
                base_mw: self.base_mw,
                base_ll: self.base_ll,
                base_envs: self.base_envs,
                base_ee: self.base_ee,
                base_nats: self.base_nats,
                base_strs: self.base_strs,
                nodes: TypedBank::with_limits(2048, TypedBank::<ExprEntry>::DEFAULT_MAX_ITEMS),
                nodes_mask: TypedBank::with_limits(2048, TypedBank::<u64>::DEFAULT_MAX_ITEMS),
                mask_words: TypedBank::with_limits(128, TypedBank::<u64>::DEFAULT_MAX_ITEMS),
                level_lists: TypedBank::with_limits(128, TypedBank::<LevelId>::DEFAULT_MAX_ITEMS),
                intern: InternTable::with_capacity(2048),
                env_elems: TypedBank::with_limits(2048, TypedBank::<ExprId>::DEFAULT_MAX_ITEMS),
                env_meta: TypedBank::with_limits(1024, TypedBank::<EnvMeta>::DEFAULT_MAX_ITEMS),
                env_intern: InternTable::with_capacity(1024),
                nats: Vec::new(),
                nat_intern: FlatMap::new(),
                strings: Vec::new(),
                str_intern: FlatMap::new(),
                overflow_bvar: FlatMap::new(),
                inst_memo: FlatMap::with_capacity(128),
                lvl_memo: FlatMap::with_capacity(128),
                depth_work: Vec::with_capacity(64),
                depth_out: Vec::with_capacity(64),
                subst_scratch: Vec::with_capacity(32),
            }
        } else {
            self.clone()
        }
    }

    #[inline(always)]
    fn entry(&self, id: ExprId) -> ExprEntry {
        if id < self.base_nodes {
            *self
                .base
                .as_ref()
                .expect("expr base")
                .nodes
                .get(BankId::from_raw(id))
        } else {
            *self.nodes.get(BankId::from_raw(id - self.base_nodes))
        }
    }

    #[inline(always)]
    fn fv_mask_raw(&self, id: ExprId) -> u64 {
        if id < self.base_nodes {
            *self
                .base
                .as_ref()
                .expect("expr base")
                .nodes_mask
                .get(BankId::from_raw(id))
        } else {
            *self.nodes_mask.get(BankId::from_raw(id - self.base_nodes))
        }
    }

    #[inline(always)]
    fn mask_words_slice(&self, start: u32, len: u32) -> &[u64] {
        if start < self.base_mw {
            self.base
                .as_ref()
                .expect("expr base")
                .mask_words
                .slice(BankSlice::from_raw(start, len))
        } else {
            self.mask_words
                .slice(BankSlice::from_raw(start - self.base_mw, len))
        }
    }

    #[inline(always)]
    fn pack_dense_mask(range: u32) -> u64 {
        if range == 0 {
            0
        } else if range < (1u32 << 30) {
            MASK_EXT_BIT | MASK_DENSE_BIT | (range as u64)
        } else {
            MASK_EXT_BIT | MASK_DENSE_BIT
        }
    }

    fn alloc_mask_words(&mut self, words: &[u64]) -> u64 {
        let mut wlen = words.len();
        while wlen > 0 && words[wlen - 1] == 0 {
            wlen -= 1;
        }
        if wlen == 0 {
            return 0;
        }
        if wlen == 1 && (words[0] & MASK_EXT_BIT) == 0 {
            return words[0];
        }
        let loc = self
            .mask_words
            .extend_copy(&words[..wlen])
            .expect("mask_words cap");
        let global_start = self.base_mw + loc.start_raw();
        MASK_EXT_BIT | ((wlen as u64) << 32) | (global_start as u64)
    }

    fn mask_bvar(&mut self, idx: u32) -> u64 {
        if idx < 63 {
            1u64 << idx
        } else if (idx as usize) < MAX_BITSET_WORDS * 64 {
            let mut buf = [0u64; MAX_BITSET_WORDS];
            let w = (idx >> 6) as usize;
            buf[w] = 1u64 << (idx & 63);
            self.alloc_mask_words(&buf[..=w])
        } else {
            Self::pack_dense_mask(idx.saturating_add(1))
        }
    }

    #[inline]
    fn mask_union(&mut self, m1: u64, m2: u64, union_range: u32) -> u64 {
        if m1 == 0 {
            return m2;
        }
        if m2 == 0 {
            return m1;
        }
        if ((m1 | m2) & MASK_EXT_BIT) == 0 {
            return m1 | m2;
        }
        if ((m1 | m2) & MASK_DENSE_BIT) != 0 {
            return Self::pack_dense_mask(union_range);
        }
        let mut buf = [0u64; MAX_BITSET_WORDS];
        let mut max_w = 0usize;
        for m in [m1, m2] {
            if (m & MASK_EXT_BIT) == 0 {
                buf[0] |= m;
                max_w = max_w.max(1);
            } else {
                let st = (m & 0xFFFF_FFFF) as u32;
                let wl = ((m >> 32) & 0x3FFF) as u32;
                let sl = self.mask_words_slice(st, wl);
                for (i, &w) in sl.iter().enumerate() {
                    buf[i] |= w;
                }
                max_w = max_w.max(sl.len());
            }
        }
        self.alloc_mask_words(&buf[..max_w])
    }

    #[inline]
    fn mask_shift_down1(&mut self, id: ExprId, m: u64) -> u64 {
        if m == 0 {
            return 0;
        }
        if (m & MASK_EXT_BIT) == 0 {
            return m >> 1;
        }
        if (m & MASK_DENSE_BIT) != 0 {
            let r = {
                let low = (m & 0x3FFF_FFFF) as u32;
                if low != 0 {
                    low
                } else {
                    self.loose_bvar_range(id)
                }
            };
            return Self::pack_dense_mask(r.saturating_sub(1));
        }
        let st = (m & 0xFFFF_FFFF) as u32;
        let wl = ((m >> 32) & 0x3FFF) as u32;
        let sl = self.mask_words_slice(st, wl);
        let mut buf = [0u64; MAX_BITSET_WORDS];
        let n = sl.len();
        for i in 0..n {
            let hi = if i + 1 < n { sl[i + 1] << 63 } else { 0 };
            buf[i] = (sl[i] >> 1) | hi;
        }
        self.alloc_mask_words(&buf[..n])
    }

    /// Computes `rank(M(parent), idx) = |{ j in M(parent) | j < idx }|` in O(1).
    #[inline(always)]
    pub(crate) fn fv_mask_rank(&self, parent: ExprId, idx: u32) -> usize {
        let m = self.fv_mask_raw(parent);
        if (m & MASK_EXT_BIT) == 0 {
            debug_assert!(idx < 63 && ((m >> idx) & 1) == 1);
            return (m & ((1u64 << idx) - 1)).count_ones() as usize;
        }
        if (m & MASK_DENSE_BIT) != 0 {
            return idx as usize;
        }
        let st = (m & 0xFFFF_FFFF) as u32;
        let wl = ((m >> 32) & 0x3FFF) as u32;
        let sl = self.mask_words_slice(st, wl);
        let wi = (idx >> 6) as usize;
        let bi = idx & 63;
        let mut acc = 0usize;
        for &w in &sl[..wi] {
            acc += w.count_ones() as usize;
        }
        let low_mask = if bi == 0 { 0 } else { (1u64 << bi) - 1 };
        debug_assert!(((sl[wi] >> bi) & 1) == 1);
        acc + (sl[wi] & low_mask).count_ones() as usize
    }

    #[inline]
    fn fv_mask_disjoint_prefix(&self, id: ExprId, prefix_len: u32) -> bool {
        if prefix_len == 0 {
            return true;
        }
        let m = self.fv_mask_raw(id);
        if m == 0 {
            return true;
        }
        if (m & MASK_EXT_BIT) == 0 {
            if prefix_len >= 63 {
                return false;
            }
            return (m & ((1u64 << prefix_len) - 1)) == 0;
        }
        if (m & MASK_DENSE_BIT) != 0 {
            return false;
        }
        let st = (m & 0xFFFF_FFFF) as u32;
        let wl = ((m >> 32) & 0x3FFF) as u32;
        let sl = self.mask_words_slice(st, wl);
        let full_words = (prefix_len >> 6) as usize;
        let rem_bits = prefix_len & 63;
        for &w in sl.iter().take(full_words.min(sl.len())) {
            if w != 0 {
                return false;
            }
        }
        if full_words < sl.len() && rem_bits > 0 && (sl[full_words] & ((1u64 << rem_bits) - 1)) != 0
        {
            return false;
        }
        true
    }

    #[inline]
    fn collect_fv_indices(&self, id: ExprId, mut emit: impl FnMut(u32)) {
        let m = self.fv_mask_raw(id);
        if m == 0 {
            return;
        }
        if (m & MASK_EXT_BIT) == 0 {
            let mut bits = m;
            while bits != 0 {
                let tz = bits.trailing_zeros();
                emit(tz);
                bits &= bits - 1;
            }
            return;
        }
        if (m & MASK_DENSE_BIT) != 0 {
            let r = {
                let low = (m & 0x3FFF_FFFF) as u32;
                if low != 0 {
                    low
                } else {
                    self.loose_bvar_range(id)
                }
            };
            for i in 0..r {
                emit(i);
            }
            return;
        }
        let st = (m & 0xFFFF_FFFF) as u32;
        let wl = ((m >> 32) & 0x3FFF) as u32;
        let mut words_copy = [0u64; MAX_BITSET_WORDS];
        let sl = self.mask_words_slice(st, wl);
        let n = sl.len();
        words_copy[..n].copy_from_slice(sl);
        for (wi, &w0) in words_copy[..n].iter().enumerate() {
            let mut bits = w0;
            let base = (wi as u32) << 6;
            while bits != 0 {
                let tz = bits.trailing_zeros();
                emit(base + tz);
                bits &= bits - 1;
            }
        }
    }

    /// Number of unique expressions currently interned.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.base_nodes as usize + self.nodes.len()
    }

    /// Number of expressions sealed into the read-only shared base.
    #[inline(always)]
    pub fn base_len(&self) -> u32 {
        self.base_nodes
    }

    #[inline]
    pub(crate) fn overlay_is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Returns `true` when no expressions have been interned.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Kind of `id`.
    #[inline(always)]
    pub fn kind(&self, id: ExprId) -> ExprKind {
        self.entry(id).kind()
    }

    /// Exact upper bound on loose de Bruijn indices (`0` => closed wrt `BVar`).
    #[inline(always)]
    pub fn loose_bvar_range(&self, id: ExprId) -> u32 {
        let r = self.entry(id).packed_bvar_range();
        if r < MAX_PACKED_BVAR_RANGE {
            r
        } else {
            self.lookup_overflow_bvar(id)
        }
    }

    #[cold]
    fn lookup_overflow_bvar(&self, id: ExprId) -> u32 {
        if id < self.base_nodes {
            self.base
                .as_ref()
                .and_then(|b| b.overflow_bvar.get(&id).copied())
                .unwrap_or(MAX_PACKED_BVAR_RANGE)
        } else {
            self.overflow_bvar
                .get(&id)
                .copied()
                .unwrap_or(MAX_PACKED_BVAR_RANGE)
        }
    }

    /// Returns `true` if `id` contains any local `FVar`.
    #[inline(always)]
    pub fn has_fvar(&self, id: ExprId) -> bool {
        (self.entry(id).flags() & FLAG_HAS_FVAR) != 0
    }

    /// Returns `true` if `id` mentions any universe parameter.
    #[inline(always)]
    pub fn has_level_param(&self, id: ExprId) -> bool {
        (self.entry(id).flags() & FLAG_HAS_LEVEL_PARAM) != 0
    }

    /// Walks an `App` spine without heap allocation, returning `(head, arg_count)`.
    #[inline(always)]
    pub fn app_head_and_arity(&self, mut e: ExprId) -> (ExprId, usize) {
        let mut arity = 0usize;
        loop {
            let ent = self.entry(e);
            if ent.tag() == TAG_APP {
                e = ent.w1;
                arity += 1;
            } else if ent.tag() == TAG_SUBST {
                e = ent.w1;
            } else {
                return (e, arity);
            }
        }
    }

    /// Resolves a universe argument list slice.
    #[inline(always)]
    pub fn level_slice(&self, slice: BankSlice<LevelId>) -> &[LevelId] {
        if slice.is_empty() {
            return &[];
        }
        if slice.start_raw() < self.base_ll {
            self.base
                .as_ref()
                .expect("expr base")
                .level_lists
                .slice(slice)
        } else {
            let local = BankSlice::from_raw(slice.start_raw() - self.base_ll, slice.len() as u32);
            self.level_lists.slice(local)
        }
    }

    #[inline(always)]
    fn env_meta_entry(&self, env_id: EnvId) -> EnvMeta {
        debug_assert!(env_id != EMPTY_ENV);
        let idx = env_id - 1;
        if idx < self.base_envs {
            *self
                .base
                .as_ref()
                .expect("expr base")
                .env_meta
                .get(BankId::from_raw(idx))
        } else {
            *self.env_meta.get(BankId::from_raw(idx - self.base_envs))
        }
    }

    /// Resolves an interned substitution environment [`EnvId`] to its `BVar`-closed slice.
    #[inline(always)]
    pub fn env_slice(&self, env_id: EnvId) -> &[ExprId] {
        if env_id == EMPTY_ENV {
            return &[];
        }
        let meta = self.env_meta_entry(env_id);
        if meta.len() == 0 {
            return &[];
        }
        if meta.start < self.base_ee {
            self.base
                .as_ref()
                .expect("expr base")
                .env_elems
                .slice(BankSlice::from_raw(meta.start, meta.len()))
        } else {
            self.env_elems
                .slice(BankSlice::from_raw(meta.start - self.base_ee, meta.len()))
        }
    }

    #[inline(always)]
    pub(crate) fn lookup_pruned_env(&self, parent: ExprId, env_id: EnvId, idx: u32) -> ExprId {
        let slot = self.fv_mask_rank(parent, idx);
        self.env_slice(env_id)[slot]
    }

    pub(crate) fn intern_env(&mut self, vals: &[ExprId]) -> EnvId {
        if vals.is_empty() {
            return EMPTY_ENV;
        }
        let mut flags = 0u8;
        let mut has_ov = false;
        for &v in vals {
            debug_assert_eq!(self.loose_bvar_range(v), 0);
            let vf = self.entry(v).flags();
            flags |= vf & CONTENT_FLAGS_MASK;
            if (vf & FLAG_OVERLAY) != 0 || v >= self.base_nodes {
                has_ov = true;
            }
        }
        let h = hash_expr_slice(vals);
        if !has_ov
            && (flags & FLAG_HAS_FVAR) == 0
            && let Some(ref b) = self.base
            && let Some(eid) = b.env_intern.find_id(h, |id| {
                let m = *b.env_meta.get(BankId::from_raw(id - 1));
                m.len() as usize == vals.len()
                    && b.env_elems.slice(BankSlice::from_raw(m.start, m.len())) == vals
            })
        {
            return eid;
        }
        let base_envs = self.base_envs;
        let base_ee = self.base_ee;
        let stored_flags = flags | if self.base.is_some() { FLAG_OVERLAY } else { 0 };
        struct EnvCtx<'a> {
            elems: &'a mut TypedBank<ExprId>,
            meta: &'a mut TypedBank<EnvMeta>,
        }
        let mut ctx = EnvCtx {
            elems: &mut self.env_elems,
            meta: &mut self.env_meta,
        };
        self.env_intern.intern_in(
            &mut ctx,
            h,
            |c, id| {
                let m = *c.meta.get(BankId::from_raw(id - 1 - base_envs));
                m.len() as usize == vals.len()
                    && c.elems
                        .slice(BankSlice::from_raw(m.start - base_ee, m.len()))
                        == vals
            },
            |c| {
                let loc = c.elems.extend_copy(vals).expect("env_elems cap");
                let meta =
                    EnvMeta::pack(base_ee + loc.start_raw(), vals.len() as u32, stored_flags);
                base_envs + c.meta.push(meta).expect("env_meta cap").raw() + 1
            },
            |c, id| {
                let m = *c.meta.get(BankId::from_raw(id - 1 - base_envs));
                hash_expr_slice(
                    c.elems
                        .slice(BankSlice::from_raw(m.start - base_ee, m.len())),
                )
            },
        )
    }

    /// Resolves a [`NatLit`] literal ID.
    #[inline(always)]
    pub fn nat(&self, id: u32) -> &NatLit {
        if id < self.base_nats {
            &self.base.as_ref().expect("expr base").nats[id as usize]
        } else {
            &self.nats[(id - self.base_nats) as usize]
        }
    }

    /// Resolves a string literal ID.
    #[inline(always)]
    pub fn string(&self, id: u32) -> &str {
        if id < self.base_strs {
            &self.base.as_ref().expect("expr base").strings[id as usize]
        } else {
            &self.strings[(id - self.base_strs) as usize]
        }
    }

    /// Interns a [`NatLit`] value.
    pub fn intern_nat(&mut self, n: NatLit) -> ExprId {
        if let Some(ref b) = self.base
            && let Some(&id) = b.nat_intern.get(&n)
        {
            return self.mk_packed(TAG_NAT, 0, 0, 0, id, 0, 0);
        }
        let nid = if let Some(&id) = self.nat_intern.get(&n) {
            id
        } else {
            let id = self.base_nats + self.nats.len() as u32;
            self.nats.push(n.clone());
            self.nat_intern.insert(n, id);
            id
        };
        self.mk_packed(TAG_NAT, 0, 0, 0, nid, 0, 0)
    }

    /// Interns a UTF-8 string literal.
    pub fn intern_str(&mut self, s: &str) -> ExprId {
        if let Some(ref b) = self.base
            && let Some(&id) = b.str_intern.get(s)
        {
            return self.mk_packed(TAG_STR, 0, 0, 0, id, 0, 0);
        }
        let sid = if let Some(&id) = self.str_intern.get(s) {
            id
        } else {
            let id = self.base_strs + self.strings.len() as u32;
            let owned = s.to_owned();
            self.strings.push(owned.clone());
            self.str_intern.insert(owned, id);
            id
        };
        self.mk_packed(TAG_STR, 0, 0, 0, sid, 0, 0)
    }

    /// Constructs `#idx`.
    #[inline]
    pub fn mk_bvar(&mut self, idx: u32) -> ExprId {
        let mask = self.mask_bvar(idx);
        self.mk_packed(TAG_BVAR, 0, idx.saturating_add(1), mask, idx, 0, 0)
    }

    /// Constructs local `FVar(id)`.
    #[inline]
    pub fn mk_fvar(&mut self, id: FVarId) -> ExprId {
        self.mk_packed(TAG_FVAR, FLAG_HAS_FVAR, 0, 0, id, 0, 0)
    }

    /// Constructs `Sort(u)`.
    #[inline]
    pub fn mk_sort(&mut self, levels: &LevelArena, u: LevelId) -> ExprId {
        let flags = if levels.has_param(u) {
            FLAG_HAS_LEVEL_PARAM
        } else {
            0
        };
        self.mk_packed(TAG_SORT, flags, 0, 0, u, 0, 0)
    }

    /// Constructs `Const(name, us)`.
    pub fn mk_const(&mut self, levels: &LevelArena, name: NameId, us: &[LevelId]) -> ExprId {
        let has_lp = us.iter().any(|&u| levels.has_param(u));
        let flags = if has_lp { FLAG_HAS_LEVEL_PARAM } else { 0 };
        let h = ExprEntry::hash_const(name, us);
        if let Some(ref b) = self.base
            && let Some(id) = b.intern.find_id(h, |id| {
                let ent = *b.nodes.get(BankId::from_raw(id));
                ent.tag() == TAG_CONST
                    && ent.w1 == name
                    && (if ent.w3 == 0 {
                        &[][..]
                    } else {
                        b.level_lists.slice(BankSlice::from_raw(ent.w2, ent.w3))
                    }) == us
            })
        {
            return id;
        }
        let base_nodes = self.base_nodes;
        let base_ll = self.base_ll;
        let stored_flags = flags | if self.base.is_some() { FLAG_OVERLAY } else { 0 };
        struct Ctx<'a> {
            nodes: &'a mut TypedBank<ExprEntry>,
            masks: &'a mut TypedBank<u64>,
            llists: &'a mut TypedBank<LevelId>,
        }
        let mut ctx = Ctx {
            nodes: &mut self.nodes,
            masks: &mut self.nodes_mask,
            llists: &mut self.level_lists,
        };
        self.intern.intern_in(
            &mut ctx,
            h,
            |c, id| {
                let ent = *c.nodes.get(BankId::from_raw(id - base_nodes));
                if ent.tag() != TAG_CONST || ent.w1 != name {
                    return false;
                }
                let slice = if ent.w3 == 0 {
                    &[][..]
                } else {
                    c.llists
                        .slice(BankSlice::from_raw(ent.w2 - base_ll, ent.w3))
                };
                slice == us
            },
            |c| {
                let (sl_start, sl_len) = if us.is_empty() {
                    (0u32, 0u32)
                } else {
                    let loc = c.llists.extend_copy(us).expect("level slice capacity");
                    (base_ll + loc.start_raw(), loc.len() as u32)
                };
                let _ = c.masks.push(0).expect("mask cap");
                base_nodes
                    + c.nodes
                        .push(ExprEntry::pack(
                            TAG_CONST,
                            stored_flags,
                            0,
                            name,
                            sl_start,
                            sl_len,
                        ))
                        .expect("expr bank capacity")
                        .raw()
            },
            |c, id| {
                c.nodes
                    .get(BankId::from_raw(id - base_nodes))
                    .hash_in(c.llists, base_ll)
            },
        )
    }

    /// Constructs `App(f, a)`.
    #[inline]
    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let fe = self.entry(f);
        let ae = self.entry(a);
        let range = self.loose_bvar_range(f).max(self.loose_bvar_range(a));
        let flags = (fe.flags() | ae.flags()) & (CONTENT_FLAGS_MASK | FLAG_OVERLAY);
        let mf = self.fv_mask_raw(f);
        let ma = self.fv_mask_raw(a);
        let mask = self.mask_union(mf, ma, range);
        self.mk_packed(TAG_APP, flags, range, mask, f, a, 0)
    }

    /// Folds `mk_app` across `args`.
    #[inline]
    pub fn mk_app_many(&mut self, mut f: ExprId, args: &[ExprId]) -> ExprId {
        for &a in args {
            f = self.mk_app(f, a);
        }
        f
    }

    /// Applies `f` to `args`, peeling leading `Lam` binders via O(1) explicit `Subst`
    /// when `f` and `args` are `BVar`-closed, falling back to `instantiate_rev` on open terms.
    #[inline]
    pub fn mk_app_beta(&mut self, mut f: ExprId, args: &[ExprId]) -> ExprId {
        if args.is_empty() {
            return f;
        }
        if self.loose_bvar_range(f) == 0 && args.iter().all(|&a| self.loose_bvar_range(a) == 0) {
            if let Some((outer_lam, _, mut cur_body, outer_env)) = self.as_lam(f) {
                let mut k = 1usize;
                while k < args.len() {
                    let ent = self.entry(cur_body);
                    if ent.tag() == TAG_LAM {
                        cur_body = ent.w2;
                        k += 1;
                    } else {
                        break;
                    }
                }
                let reduced = self.mk_subst_peeled(cur_body, outer_lam, outer_env, &args[..k]);
                return self.mk_app_many(reduced, &args[k..]);
            }
            return self.mk_app_many(f, args);
        }
        let mut k = 0usize;
        while k < args.len() {
            let ent = self.entry(f);
            if ent.tag() == TAG_LAM {
                f = ent.w2;
                k += 1;
            } else {
                break;
            }
        }
        if k > 0 {
            f = self.instantiate_rev(f, &args[..k]);
        }
        self.mk_app_many(f, &args[k..])
    }

    /// Constructs `Lam` canonicalized modulo alpha/binder-info.
    #[inline]
    pub fn mk_lam(&mut self, _name: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        let te = self.entry(ty);
        let be = self.entry(body);
        let range = self
            .loose_bvar_range(ty)
            .max(self.loose_bvar_range(body).saturating_sub(1));
        let flags = (te.flags() | be.flags()) & (CONTENT_FLAGS_MASK | FLAG_OVERLAY);
        let mt = self.fv_mask_raw(ty);
        let mb_raw = self.fv_mask_raw(body);
        let mb = self.mask_shift_down1(body, mb_raw);
        let mask = self.mask_union(mt, mb, range);
        self.mk_packed(TAG_LAM, flags, range, mask, ty, body, 0)
    }

    /// Constructs `Pi` canonicalized modulo alpha/binder-info.
    #[inline]
    pub fn mk_pi(&mut self, _name: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        let te = self.entry(ty);
        let be = self.entry(body);
        let range = self
            .loose_bvar_range(ty)
            .max(self.loose_bvar_range(body).saturating_sub(1));
        let flags = (te.flags() | be.flags()) & (CONTENT_FLAGS_MASK | FLAG_OVERLAY);
        let mt = self.fv_mask_raw(ty);
        let mb_raw = self.fv_mask_raw(body);
        let mb = self.mask_shift_down1(body, mb_raw);
        let mask = self.mask_union(mt, mb, range);
        self.mk_packed(TAG_PI, flags, range, mask, ty, body, 0)
    }

    /// Constructs `Let` canonicalized modulo binder name.
    #[inline]
    pub fn mk_let(&mut self, _name: NameId, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
        let te = self.entry(ty);
        let ve = self.entry(val);
        let be = self.entry(body);
        let range = self
            .loose_bvar_range(ty)
            .max(self.loose_bvar_range(val))
            .max(self.loose_bvar_range(body).saturating_sub(1));
        let flags = (te.flags() | ve.flags() | be.flags()) & (CONTENT_FLAGS_MASK | FLAG_OVERLAY);
        let mt = self.fv_mask_raw(ty);
        let mv = self.fv_mask_raw(val);
        let mb_raw = self.fv_mask_raw(body);
        let mb = self.mask_shift_down1(body, mb_raw);
        let mtv = self.mask_union(
            mt,
            mv,
            self.loose_bvar_range(ty).max(self.loose_bvar_range(val)),
        );
        let mask = self.mask_union(mtv, mb, range);
        self.mk_packed(TAG_LET, flags, range, mask, ty, val, body)
    }

    /// Constructs `Proj(struct_name, idx, expr)`.
    #[inline]
    pub fn mk_proj(&mut self, struct_name: NameId, idx: u32, expr: ExprId) -> ExprId {
        let ee = self.entry(expr);
        let range = self.loose_bvar_range(expr);
        let mask = self.fv_mask_raw(expr);
        self.mk_packed(
            TAG_PROJ,
            ee.flags() & (CONTENT_FLAGS_MASK | FLAG_OVERLAY),
            range,
            mask,
            struct_name,
            idx,
            expr,
        )
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "packs 16B node and parallel FV mask in one atomic arena insertion"
    )]
    fn mk_packed(
        &mut self,
        tag: u8,
        flags: u8,
        bvar_range: u32,
        fv_mask: u64,
        w1: u32,
        w2: u32,
        w3: u32,
    ) -> ExprId {
        let stored_flags = flags | if self.base.is_some() { FLAG_OVERLAY } else { 0 };
        let cand = ExprEntry::pack(tag, stored_flags, bvar_range, w1, w2, w3);
        let h = cand.hash_non_const();
        if (flags & (FLAG_OVERLAY | FLAG_HAS_FVAR)) == 0
            && let Some(ref b) = self.base
            && let Some(id) = b.intern.find_id(h, |id| {
                b.nodes.get(BankId::from_raw(id)).same_non_const(cand)
            })
        {
            return id;
        }
        let base_nodes = self.base_nodes;
        let base_ll = self.base_ll;
        struct Ctx<'a> {
            nodes: &'a mut TypedBank<ExprEntry>,
            masks: &'a mut TypedBank<u64>,
            llists: &'a TypedBank<LevelId>,
        }
        let mut ctx = Ctx {
            nodes: &mut self.nodes,
            masks: &mut self.nodes_mask,
            llists: &self.level_lists,
        };
        let mut inserted_new = false;
        let id = self.intern.intern_in(
            &mut ctx,
            h,
            |c, id| {
                c.nodes
                    .get(BankId::from_raw(id - base_nodes))
                    .same_non_const(cand)
            },
            |c| {
                inserted_new = true;
                let _ = c.masks.push(fv_mask).expect("mask bank capacity");
                base_nodes + c.nodes.push(cand).expect("expr bank capacity").raw()
            },
            |c, id| {
                c.nodes
                    .get(BankId::from_raw(id - base_nodes))
                    .hash_in(c.llists, base_ll)
            },
        );
        if inserted_new && bvar_range >= MAX_PACKED_BVAR_RANGE {
            self.overflow_bvar.insert(id, bvar_range);
        }
        id
    }

    #[inline]
    pub(crate) fn mk_subst_raw(&mut self, inner: ExprId, env_id: EnvId) -> ExprId {
        if env_id == EMPTY_ENV || self.loose_bvar_range(inner) == 0 {
            return inner;
        }
        debug_assert!(!matches!(self.entry(inner).tag(), TAG_BVAR | TAG_SUBST));
        let inner_flags = self.entry(inner).flags() & (CONTENT_FLAGS_MASK | FLAG_OVERLAY);
        let env_flags = self.env_meta_entry(env_id).flags();
        self.mk_packed(TAG_SUBST, inner_flags | env_flags, 0, 0, inner, env_id, 0)
    }

    /// Projects `Subst(parent, parent_env)` onto depth-0 subexpression `child` in O(|M(child)|).
    #[inline]
    pub(crate) fn mk_subst_sub(
        &mut self,
        child: ExprId,
        parent: ExprId,
        parent_env: EnvId,
    ) -> ExprId {
        if parent_env == EMPTY_ENV || self.loose_bvar_range(child) == 0 {
            return child;
        }
        let ce = self.entry(child);
        if ce.tag() == TAG_BVAR {
            return self.lookup_pruned_env(parent, parent_env, ce.w1);
        }
        if self.fv_mask_raw(child) == self.fv_mask_raw(parent) {
            return self.mk_subst_raw(child, parent_env);
        }
        let mut buf = std::mem::take(&mut self.subst_scratch);
        buf.clear();
        self.collect_fv_indices(child, |idx| {
            buf.push(self.lookup_pruned_env(parent, parent_env, idx));
        });
        let child_env = self.intern_env(&buf);
        self.subst_scratch = buf;
        self.mk_subst_raw(child, child_env)
    }

    /// Instantiates `cur_body` after peeling `args.len() >= 1` binders off `(outer_binder, outer_env)`.
    #[inline]
    pub(crate) fn mk_subst_peeled(
        &mut self,
        cur_body: ExprId,
        outer_binder: ExprId,
        outer_env: EnvId,
        args: &[ExprId],
    ) -> ExprId {
        let m = args.len();
        debug_assert!(m >= 1);
        if self.loose_bvar_range(cur_body) == 0 {
            return cur_body;
        }
        let ce = self.entry(cur_body);
        if ce.tag() == TAG_BVAR {
            let k = ce.w1 as usize;
            return if k < m {
                args[m - 1 - k]
            } else {
                self.lookup_pruned_env(outer_binder, outer_env, (k - m) as u32)
            };
        }
        let mut buf = std::mem::take(&mut self.subst_scratch);
        buf.clear();
        self.collect_fv_indices(cur_body, |idx| {
            let k = idx as usize;
            let v = if k < m {
                args[m - 1 - k]
            } else {
                self.lookup_pruned_env(outer_binder, outer_env, (k - m) as u32)
            };
            buf.push(v);
        });
        let body_env = self.intern_env(&buf);
        self.subst_scratch = buf;
        self.mk_subst_raw(cur_body, body_env)
    }

    /// Captures `sub_e` against an [`ActiveEnv`] flat stack in O(|M(sub_e)|).
    #[inline]
    pub(crate) fn mk_subst_active(
        &mut self,
        sub_e: ExprId,
        active: ActiveEnv,
        bank: &ActiveEnvBank,
    ) -> ExprId {
        if self.loose_bvar_range(sub_e) == 0 {
            return sub_e;
        }
        if active.len == 0 {
            return self.mk_subst_sub(sub_e, active.base_expr, active.base_env);
        }
        let se = self.entry(sub_e);
        if se.tag() == TAG_BVAR {
            return bank.lookup(self, active, se.w1);
        }
        let mut buf = std::mem::take(&mut self.subst_scratch);
        buf.clear();
        self.collect_fv_indices(sub_e, |idx| {
            buf.push(bank.lookup(self, active, idx));
        });
        let env_id = self.intern_env(&buf);
        self.subst_scratch = buf;
        self.mk_subst_raw(sub_e, env_id)
    }

    fn mk_subst_shifted(
        &mut self,
        node: ExprId,
        depth: u32,
        parent: ExprId,
        parent_env: EnvId,
    ) -> ExprId {
        debug_assert!(self.fv_mask_disjoint_prefix(node, depth));
        if self.loose_bvar_range(node) == 0 {
            return node;
        }
        let ne = self.entry(node);
        if ne.tag() == TAG_BVAR {
            return self.lookup_pruned_env(parent, parent_env, ne.w1 - depth);
        }
        let mut buf = std::mem::take(&mut self.subst_scratch);
        buf.clear();
        self.collect_fv_indices(node, |idx| {
            buf.push(self.lookup_pruned_env(parent, parent_env, idx - depth));
        });
        let env_id = self.intern_env(&buf);
        self.subst_scratch = buf;
        self.mk_subst_raw(node, env_id)
    }

    /// Returns `true` if `e` is a `Lam` or `Subst(Lam, env)`.
    #[inline(always)]
    pub fn is_lam(&self, e: ExprId) -> bool {
        let ent = self.entry(e);
        ent.tag() == TAG_LAM || (ent.tag() == TAG_SUBST && self.entry(ent.w1).tag() == TAG_LAM)
    }

    /// Returns `true` if `e` is a `Pi` or `Subst(Pi, env)`.
    #[inline(always)]
    pub fn is_pi(&self, e: ExprId) -> bool {
        let ent = self.entry(e);
        ent.tag() == TAG_PI || (ent.tag() == TAG_SUBST && self.entry(ent.w1).tag() == TAG_PI)
    }

    /// Unified WHNF view of `Lam` / `Subst(Lam, env)`: returns `(lam_inner, dom, raw_body, env_id)`.
    #[inline]
    pub fn as_lam(&mut self, e: ExprId) -> Option<(ExprId, ExprId, ExprId, EnvId)> {
        let ent = self.entry(e);
        if ent.tag() == TAG_LAM {
            Some((e, ent.w1, ent.w2, EMPTY_ENV))
        } else if ent.tag() == TAG_SUBST {
            let inner = ent.w1;
            let env_id = ent.w2;
            let ie = self.entry(inner);
            if ie.tag() == TAG_LAM {
                let dom = self.mk_subst_sub(ie.w1, inner, env_id);
                Some((inner, dom, ie.w2, env_id))
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Unified WHNF view of `Pi` / `Subst(Pi, env)`: returns `(pi_inner, dom, raw_body, env_id)`.
    #[inline]
    pub fn as_pi(&mut self, e: ExprId) -> Option<(ExprId, ExprId, ExprId, EnvId)> {
        let ent = self.entry(e);
        if ent.tag() == TAG_PI {
            Some((e, ent.w1, ent.w2, EMPTY_ENV))
        } else if ent.tag() == TAG_SUBST {
            let inner = ent.w1;
            let env_id = ent.w2;
            let ie = self.entry(inner);
            if ie.tag() == TAG_PI {
                let dom = self.mk_subst_sub(ie.w1, inner, env_id);
                Some((inner, dom, ie.w2, env_id))
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Opens `Pi` / `Subst(Pi, env)` with `BVar`-closed `arg`, returning `(dom, body[0 := arg])` in O(1).
    #[inline]
    pub fn open_pi_body(&mut self, e: ExprId, arg: ExprId) -> Option<(ExprId, ExprId)> {
        let (pi_inner, dom, raw_body, env_id) = self.as_pi(e)?;
        let body = self.mk_subst_peeled(raw_body, pi_inner, env_id, &[arg]);
        Some((dom, body))
    }

    /// Unpacks `f a_0 a_1 ... a_{k-1}` into `(head, args)` in left-to-right order,
    /// transparently pushing any outer `Subst(App(..), env)` spine down in O(arity).
    #[inline]
    pub fn unfold_apps(&mut self, mut e: ExprId, out_args: &mut Vec<ExprId>) -> ExprId {
        let start = out_args.len();
        loop {
            let ent = self.entry(e);
            if ent.tag() == TAG_APP {
                out_args.push(ent.w2);
                e = ent.w1;
            } else if ent.tag() == TAG_SUBST {
                let inner = ent.w1;
                let env_id = ent.w2;
                let mut cur = inner;
                let mut pushed_any = false;
                loop {
                    let ie = self.entry(cur);
                    if ie.tag() == TAG_APP {
                        let a_sub = self.mk_subst_sub(ie.w2, inner, env_id);
                        out_args.push(a_sub);
                        cur = ie.w1;
                        pushed_any = true;
                    } else {
                        break;
                    }
                }
                if pushed_any {
                    e = self.mk_subst_sub(cur, inner, env_id);
                } else {
                    break;
                }
            } else {
                break;
            }
        }
        out_args[start..].reverse();
        e
    }

    /// Read-only `App` spine unpacker when no `Subst(App)` pushdown is needed.
    #[inline]
    pub fn unfold_apps_raw(&self, mut e: ExprId, out_args: &mut Vec<ExprId>) -> ExprId {
        let start = out_args.len();
        while let ExprKind::App(f, a) = self.kind(e) {
            out_args.push(a);
            e = f;
        }
        out_args[start..].reverse();
        e
    }

    fn subst_under_binders(
        &mut self,
        body_root: ExprId,
        init_depth: u32,
        parent: ExprId,
        parent_env: EnvId,
        keep_non_fvar_subst: bool,
    ) -> ExprId {
        if parent_env == EMPTY_ENV || self.loose_bvar_range(body_root) <= init_depth {
            return body_root;
        }
        let mut memo: FlatMap<(ExprId, u32), ExprId> = FlatMap::new();
        let mut work: Vec<(ExprId, u32, u8)> = vec![(body_root, init_depth, 0)];
        let mut out: Vec<ExprId> = Vec::with_capacity(16);

        while let Some((node, d, st)) = work.pop() {
            if st == 0 {
                if self.loose_bvar_range(node) <= d {
                    out.push(node);
                    continue;
                }
                if keep_non_fvar_subst && self.fv_mask_disjoint_prefix(node, d) {
                    let sub = self.mk_subst_shifted(node, d, parent, parent_env);
                    out.push(sub);
                    continue;
                }
                if let Some(&cached) = memo.get(&(node, d)) {
                    out.push(cached);
                    continue;
                }
                match self.kind(node) {
                    ExprKind::BVar(idx) => {
                        let v = self.lookup_pruned_env(parent, parent_env, idx - d);
                        let res = if keep_non_fvar_subst {
                            v
                        } else {
                            self.materialize_subst(v)
                        };
                        memo.insert((node, d), res);
                        out.push(res);
                    }
                    ExprKind::App(f, a) => {
                        work.push((node, d, 1));
                        work.push((a, d, 0));
                        work.push((f, d, 0));
                    }
                    ExprKind::Lam(_, _, ty, b) | ExprKind::Pi(_, _, ty, b) => {
                        work.push((node, d, 1));
                        work.push((b, d + 1, 0));
                        work.push((ty, d, 0));
                    }
                    ExprKind::Let(_, ty, v, b) => {
                        work.push((node, d, 1));
                        work.push((b, d + 1, 0));
                        work.push((v, d, 0));
                        work.push((ty, d, 0));
                    }
                    ExprKind::Proj(_, _, s) => {
                        work.push((node, d, 1));
                        work.push((s, d, 0));
                    }
                    _ => out.push(node),
                }
            } else {
                let res = match self.kind(node) {
                    ExprKind::App(f, a) => {
                        let na = out.pop().expect("app arg");
                        let nf = out.pop().expect("app fn");
                        if nf == f && na == a {
                            node
                        } else {
                            self.mk_app(nf, na)
                        }
                    }
                    ExprKind::Lam(n, bi, ty, b) => {
                        let nb = out.pop().expect("lam body");
                        let nt = out.pop().expect("lam ty");
                        if nt == ty && nb == b {
                            node
                        } else {
                            self.mk_lam(n, bi, nt, nb)
                        }
                    }
                    ExprKind::Pi(n, bi, ty, b) => {
                        let nb = out.pop().expect("pi body");
                        let nt = out.pop().expect("pi ty");
                        if nt == ty && nb == b {
                            node
                        } else {
                            self.mk_pi(n, bi, nt, nb)
                        }
                    }
                    ExprKind::Let(n, ty, v, b) => {
                        let nb = out.pop().expect("let body");
                        let nv = out.pop().expect("let val");
                        let nt = out.pop().expect("let ty");
                        if nt == ty && nv == v && nb == b {
                            node
                        } else {
                            self.mk_let(n, nt, nv, nb)
                        }
                    }
                    ExprKind::Proj(sn, idx, s) => {
                        let ns = out.pop().expect("proj inner");
                        if ns == s {
                            node
                        } else {
                            self.mk_proj(sn, idx, ns)
                        }
                    }
                    _ => unreachable!(),
                };
                memo.insert((node, d), res);
                out.push(res);
            }
        }
        out.pop().expect("subst_under_binders result")
    }

    fn step_subst_one_layer(&mut self, inner: ExprId, env_id: EnvId, keep_subst: bool) -> ExprId {
        match self.kind(inner) {
            ExprKind::App(f, a) => {
                let fs = self.mk_subst_sub(f, inner, env_id);
                let as_ = self.mk_subst_sub(a, inner, env_id);
                self.mk_app(fs, as_)
            }
            ExprKind::Proj(sn, idx, s) => {
                let ss = self.mk_subst_sub(s, inner, env_id);
                self.mk_proj(sn, idx, ss)
            }
            ExprKind::Lam(n, bi, ty, b) => {
                let ts = self.mk_subst_sub(ty, inner, env_id);
                let bs = self.subst_under_binders(b, 1, inner, env_id, keep_subst);
                self.mk_lam(n, bi, ts, bs)
            }
            ExprKind::Pi(n, bi, ty, b) => {
                let ts = self.mk_subst_sub(ty, inner, env_id);
                let bs = self.subst_under_binders(b, 1, inner, env_id, keep_subst);
                self.mk_pi(n, bi, ts, bs)
            }
            ExprKind::Let(n, ty, v, b) => {
                let ts = self.mk_subst_sub(ty, inner, env_id);
                let vs = self.mk_subst_sub(v, inner, env_id);
                let bs = self.subst_under_binders(b, 1, inner, env_id, keep_subst);
                self.mk_let(n, ts, vs, bs)
            }
            _ => inner,
        }
    }

    /// Expands all [`ExprKind::Subst`] closures inside `root` into pure syntax.
    pub fn materialize_subst(&mut self, root: ExprId) -> ExprId {
        let mut memo: FlatMap<ExprId, ExprId> = FlatMap::new();
        let mut work: Vec<(ExprId, u8)> = vec![(root, 0)];
        let mut out: Vec<ExprId> = Vec::with_capacity(16);
        while let Some((e, st)) = work.pop() {
            if st == 0 {
                if let Some(&cached) = memo.get(&e) {
                    out.push(cached);
                    continue;
                }
                match self.kind(e) {
                    ExprKind::Subst(inner, env_id) => {
                        let stepped = self.step_subst_one_layer(inner, env_id, false);
                        work.push((e, 2));
                        work.push((stepped, 0));
                    }
                    ExprKind::App(f, a) => {
                        work.push((e, 1));
                        work.push((a, 0));
                        work.push((f, 0));
                    }
                    ExprKind::Lam(_, _, ty, b) | ExprKind::Pi(_, _, ty, b) => {
                        work.push((e, 1));
                        work.push((b, 0));
                        work.push((ty, 0));
                    }
                    ExprKind::Let(_, ty, v, b) => {
                        work.push((e, 1));
                        work.push((b, 0));
                        work.push((v, 0));
                        work.push((ty, 0));
                    }
                    ExprKind::Proj(_, _, s) => {
                        work.push((e, 1));
                        work.push((s, 0));
                    }
                    _ => out.push(e),
                }
            } else if st == 2 {
                let r = *out.last().expect("mat redirect");
                memo.insert(e, r);
            } else {
                let r = match self.kind(e) {
                    ExprKind::App(f, a) => {
                        let na = out.pop().expect("a");
                        let nf = out.pop().expect("f");
                        if nf == f && na == a {
                            e
                        } else {
                            self.mk_app(nf, na)
                        }
                    }
                    ExprKind::Lam(n, bi, ty, b) => {
                        let nb = out.pop().expect("b");
                        let nt = out.pop().expect("t");
                        if nt == ty && nb == b {
                            e
                        } else {
                            self.mk_lam(n, bi, nt, nb)
                        }
                    }
                    ExprKind::Pi(n, bi, ty, b) => {
                        let nb = out.pop().expect("b");
                        let nt = out.pop().expect("t");
                        if nt == ty && nb == b {
                            e
                        } else {
                            self.mk_pi(n, bi, nt, nb)
                        }
                    }
                    ExprKind::Let(n, ty, v, b) => {
                        let nb = out.pop().expect("b");
                        let nv = out.pop().expect("v");
                        let nt = out.pop().expect("t");
                        if nt == ty && nv == v && nb == b {
                            e
                        } else {
                            self.mk_let(n, nt, nv, nb)
                        }
                    }
                    ExprKind::Proj(sn, idx, s) => {
                        let ns = out.pop().expect("s");
                        if ns == s {
                            e
                        } else {
                            self.mk_proj(sn, idx, ns)
                        }
                    }
                    _ => unreachable!(),
                };
                memo.insert(e, r);
                out.push(r);
            }
        }
        out.pop().expect("materialize_subst")
    }

    /// Lean `instantiate_rev(e, subst)`: `BVar(0)` maps to `subst.last()`.
    pub fn instantiate_rev(&mut self, e: ExprId, subst: &[ExprId]) -> ExprId {
        if subst.is_empty() || self.loose_bvar_range(e) == 0 {
            return e;
        }
        self.fold_depth_dag(
            e,
            0,
            LAZY_MEMO_THRESHOLD,
            |arena, id, off| arena.loose_bvar_range(id) <= off,
            |arena, id, off| match arena.kind(id) {
                ExprKind::BVar(idx) if idx >= off => {
                    let rel = (idx - off) as usize;
                    if rel < subst.len() {
                        let repl = subst[subst.len() - 1 - rel];
                        arena.lift_loose_bvars(repl, 0, off)
                    } else {
                        arena.mk_bvar(idx - subst.len() as u32)
                    }
                }
                _ => id,
            },
        )
    }

    /// Convenience single-binder instantiation (`BVar(0) -> arg`).
    #[inline]
    pub fn instantiate1(&mut self, e: ExprId, arg: ExprId) -> ExprId {
        self.instantiate_rev(e, &[arg])
    }

    /// Shifts loose `BVar(i)` with `i >= from` up by `amount`.
    pub fn lift_loose_bvars(&mut self, e: ExprId, from: u32, amount: u32) -> ExprId {
        if amount == 0 || self.loose_bvar_range(e) <= from {
            return e;
        }
        self.fold_depth_dag(
            e,
            from,
            LAZY_MEMO_THRESHOLD,
            |arena, id, f| arena.loose_bvar_range(id) <= f,
            |arena, id, f| match arena.kind(id) {
                ExprKind::BVar(i) if i >= f => arena.mk_bvar(i + amount),
                _ => id,
            },
        )
    }

    /// Abstracts `fvars[0..n]` into `BVar(n-1) .. BVar(0)`, pushing `Subst` closures
    /// ONLY along `has_fvar == true` spines while leaving closed `Subst` subtrees intact.
    pub fn abstract_fvars(&mut self, e: ExprId, fvars: &[FVarId]) -> ExprId {
        if fvars.is_empty() || !self.has_fvar(e) {
            return e;
        }
        let sorted = fvars.windows(2).all(|w| w[0] < w[1]);
        self.fold_depth_dag(
            e,
            0,
            LAZY_MEMO_THRESHOLD,
            |arena, id, _| !arena.has_fvar(id),
            |arena, id, off| match arena.kind(id) {
                ExprKind::FVar(fv) => {
                    let found = if sorted {
                        fvars.binary_search(&fv).ok()
                    } else {
                        fvars.iter().rposition(|&x| x == fv)
                    };
                    if let Some(pos) = found {
                        let rel = (fvars.len() - 1 - pos) as u32;
                        arena.mk_bvar(off + rel)
                    } else {
                        id
                    }
                }
                _ => id,
            },
        )
    }

    /// Transitive substitution of ascending `BVar`-closed let-bound `FVar`s `fv_ids -> vals`.
    pub fn replace_fvars_transitive(
        &mut self,
        e: ExprId,
        fv_ids: &[FVarId],
        vals: &[ExprId],
    ) -> ExprId {
        debug_assert_eq!(fv_ids.len(), vals.len());
        if fv_ids.is_empty() || !self.has_fvar(e) {
            return e;
        }
        self.fold_flat_dag(
            e,
            0,
            |arena, id| !arena.has_fvar(id),
            |arena, id| match arena.kind(id) {
                ExprKind::FVar(fv) => {
                    if let Ok(idx) = fv_ids.binary_search(&fv) {
                        FlatLeaf::Redirect(vals[idx])
                    } else {
                        FlatLeaf::Done(id)
                    }
                }
                _ => FlatLeaf::Done(id),
            },
        )
    }

    /// Substitutes universe parameters `params := args` across `e`.
    pub fn subst_levels(
        &mut self,
        levels: &mut LevelArena,
        e: ExprId,
        params: &[NameId],
        args: &[LevelId],
    ) -> ExprId {
        if params.is_empty() || !self.has_level_param(e) {
            return e;
        }
        self.fold_flat_dag(
            e,
            LAZY_MEMO_THRESHOLD,
            |arena, id| !arena.has_level_param(id),
            |arena, id| match arena.kind(id) {
                ExprKind::Sort(u) => {
                    let nu = levels.subst(u, params, args);
                    FlatLeaf::Done(if nu == u {
                        id
                    } else {
                        arena.mk_sort(levels, nu)
                    })
                }
                ExprKind::Const(name, sl) => {
                    let old: Vec<LevelId> = arena.level_slice(sl).to_vec();
                    let mut changed = false;
                    let mut new_us = Vec::with_capacity(old.len());
                    for u in old {
                        let nu = levels.subst(u, params, args);
                        if nu != u {
                            changed = true;
                        }
                        new_us.push(nu);
                    }
                    FlatLeaf::Done(if !changed {
                        id
                    } else {
                        arena.mk_const(levels, name, &new_us)
                    })
                }
                _ => FlatLeaf::Done(id),
            },
        )
    }

    /// Returns `true` if `BVar(target)` occurs loose inside `e` at depth 0.
    pub fn has_loose_bvar(&self, root: ExprId, target: u32) -> bool {
        if self.loose_bvar_range(root) <= target {
            return false;
        }
        let m = self.fv_mask_raw(root);
        if (m & MASK_EXT_BIT) == 0 {
            return target < 63 && ((m >> target) & 1) == 1;
        }
        if (m & MASK_DENSE_BIT) == 0 {
            let st = (m & 0xFFFF_FFFF) as u32;
            let wl = ((m >> 32) & 0x3FFF) as u32;
            let sl = self.mask_words_slice(st, wl);
            let wi = (target >> 6) as usize;
            return wi < sl.len() && ((sl[wi] >> (target & 63)) & 1) == 1;
        }
        let mut seen: FlatMap<(ExprId, u32), ()> = FlatMap::new();
        let mut work: Vec<(ExprId, u32)> = vec![(root, target)];
        let mut visits = 0u32;
        while let Some((e, t)) = work.pop() {
            if self.loose_bvar_range(e) <= t {
                continue;
            }
            if visits >= LAZY_MEMO_THRESHOLD {
                if seen.contains_key(&(e, t)) {
                    continue;
                }
                seen.insert((e, t), ());
            } else {
                visits += 1;
            }
            match self.kind(e) {
                ExprKind::BVar(i) if i == t => return true,
                ExprKind::App(f, a) => {
                    work.push((a, t));
                    work.push((f, t));
                }
                ExprKind::Lam(_, _, ty, b) | ExprKind::Pi(_, _, ty, b) => {
                    work.push((b, t + 1));
                    work.push((ty, t));
                }
                ExprKind::Let(_, ty, v, b) => {
                    work.push((b, t + 1));
                    work.push((v, t));
                    work.push((ty, t));
                }
                ExprKind::Proj(_, _, s) => work.push((s, t)),
                _ => {}
            }
        }
        false
    }

    /// Replaces `Const` nodes inside `e` using `mapper`.
    pub fn replace_consts(
        &mut self,
        e: ExprId,
        mut mapper: impl FnMut(&mut Self, NameId, &[LevelId]) -> Option<ExprId>,
    ) -> ExprId {
        self.fold_flat_dag(
            e,
            0,
            |_arena, _id| false,
            |arena, id| match arena.kind(id) {
                ExprKind::Const(name, sl) => {
                    let us = arena.level_slice(sl).to_vec();
                    FlatLeaf::Done(mapper(arena, name, &us).unwrap_or(id))
                }
                _ => FlatLeaf::Done(id),
            },
        )
    }

    fn fold_depth_dag(
        &mut self,
        root: ExprId,
        init_depth: u32,
        memo_threshold: u32,
        skip: impl Fn(&Self, ExprId, u32) -> bool,
        mut map_leaf: impl FnMut(&mut Self, ExprId, u32) -> ExprId,
    ) -> ExprId {
        if skip(self, root, init_depth) {
            return root;
        }
        let mut memo = std::mem::take(&mut self.inst_memo);
        if memo_threshold == 0 {
            if memo.len() > 4096 {
                memo = FlatMap::with_capacity(256);
            } else {
                memo.clear();
            }
        }
        let mut visits = 0u32;
        let mut work = std::mem::take(&mut self.depth_work);
        let mut out = std::mem::take(&mut self.depth_out);
        work.clear();
        out.clear();
        work.push((root, init_depth, 0));

        while let Some((e, d, st)) = work.pop() {
            if st == 0 {
                if skip(self, e, d) {
                    out.push(e);
                    continue;
                }
                let post_st = if visits >= memo_threshold {
                    if let Some(&cached) = memo.get(&(e, d)) {
                        out.push(cached);
                        continue;
                    }
                    2
                } else {
                    visits += 1;
                    if visits == memo_threshold {
                        if memo.len() > 4096 {
                            memo = FlatMap::with_capacity(256);
                        } else {
                            memo.clear();
                        }
                    }
                    1
                };
                match self.kind(e) {
                    ExprKind::Subst(inner, env_id) => {
                        let stepped = self.step_subst_one_layer(inner, env_id, true);
                        if post_st == 2 {
                            work.push((e, d, 3));
                        }
                        work.push((stepped, d, 0));
                    }
                    ExprKind::App(f, a) => {
                        work.push((e, d, post_st));
                        work.push((a, d, 0));
                        work.push((f, d, 0));
                    }
                    ExprKind::Lam(_, _, ty, b) | ExprKind::Pi(_, _, ty, b) => {
                        work.push((e, d, post_st));
                        work.push((b, d + 1, 0));
                        work.push((ty, d, 0));
                    }
                    ExprKind::Let(_, ty, v, b) => {
                        work.push((e, d, post_st));
                        work.push((b, d + 1, 0));
                        work.push((v, d, 0));
                        work.push((ty, d, 0));
                    }
                    ExprKind::Proj(_, _, s) => {
                        work.push((e, d, post_st));
                        work.push((s, d, 0));
                    }
                    _ => {
                        let res = map_leaf(self, e, d);
                        if post_st == 2 {
                            memo.insert((e, d), res);
                        }
                        out.push(res);
                    }
                }
            } else if st == 3 {
                let resolved = *out.last().expect("subst redirect");
                memo.insert((e, d), resolved);
            } else {
                let res = match self.kind(e) {
                    ExprKind::App(f, a) => {
                        let na = out.pop().expect("app arg");
                        let nf = out.pop().expect("app fn");
                        if nf == f && na == a {
                            e
                        } else {
                            self.mk_app(nf, na)
                        }
                    }
                    ExprKind::Lam(n, bi, ty, b) => {
                        let nb = out.pop().expect("lam body");
                        let nt = out.pop().expect("lam ty");
                        if nt == ty && nb == b {
                            e
                        } else {
                            self.mk_lam(n, bi, nt, nb)
                        }
                    }
                    ExprKind::Pi(n, bi, ty, b) => {
                        let nb = out.pop().expect("pi body");
                        let nt = out.pop().expect("pi ty");
                        if nt == ty && nb == b {
                            e
                        } else {
                            self.mk_pi(n, bi, nt, nb)
                        }
                    }
                    ExprKind::Let(n, ty, v, b) => {
                        let nb = out.pop().expect("let body");
                        let nv = out.pop().expect("let val");
                        let nt = out.pop().expect("let ty");
                        if nt == ty && nv == v && nb == b {
                            e
                        } else {
                            self.mk_let(n, nt, nv, nb)
                        }
                    }
                    ExprKind::Proj(sn, idx, s) => {
                        let ns = out.pop().expect("proj inner");
                        if ns == s {
                            e
                        } else {
                            self.mk_proj(sn, idx, ns)
                        }
                    }
                    _ => unreachable!(),
                };
                if st == 2 {
                    memo.insert((e, d), res);
                }
                out.push(res);
            }
        }
        self.inst_memo = memo;
        let final_res = out.pop().expect("fold_depth_dag result");
        self.depth_work = work;
        self.depth_out = out;
        final_res
    }

    fn fold_flat_dag(
        &mut self,
        root: ExprId,
        memo_threshold: u32,
        skip: impl Fn(&Self, ExprId) -> bool,
        mut map_leaf: impl FnMut(&mut Self, ExprId) -> FlatLeaf,
    ) -> ExprId {
        if skip(self, root) {
            return root;
        }
        let mut memo = std::mem::take(&mut self.lvl_memo);
        if memo_threshold == 0 {
            if memo.len() > 4096 {
                memo = FlatMap::with_capacity(256);
            } else {
                memo.clear();
            }
        }
        let mut visits = 0u32;
        let mut work: Vec<(ExprId, u8)> = Vec::with_capacity(32);
        let mut out: Vec<ExprId> = Vec::with_capacity(32);
        work.push((root, 0));

        while let Some((e, st)) = work.pop() {
            if st == 0 {
                if skip(self, e) {
                    out.push(e);
                    continue;
                }
                let post_st = if visits >= memo_threshold {
                    if let Some(&cached) = memo.get(&e) {
                        out.push(cached);
                        continue;
                    }
                    2
                } else {
                    visits += 1;
                    if visits == memo_threshold {
                        if memo.len() > 4096 {
                            memo = FlatMap::with_capacity(256);
                        } else {
                            memo.clear();
                        }
                    }
                    1
                };
                match self.kind(e) {
                    ExprKind::Subst(inner, env_id) => {
                        work.push((e, post_st));
                        let vals: Vec<ExprId> = self.env_slice(env_id).to_vec();
                        for &v in vals.iter().rev() {
                            work.push((v, 0));
                        }
                        work.push((inner, 0));
                    }
                    ExprKind::App(f, a) => {
                        work.push((e, post_st));
                        work.push((a, 0));
                        work.push((f, 0));
                    }
                    ExprKind::Lam(_, _, ty, b) | ExprKind::Pi(_, _, ty, b) => {
                        work.push((e, post_st));
                        work.push((b, 0));
                        work.push((ty, 0));
                    }
                    ExprKind::Let(_, ty, v, b) => {
                        work.push((e, post_st));
                        work.push((b, 0));
                        work.push((v, 0));
                        work.push((ty, 0));
                    }
                    ExprKind::Proj(_, _, s) => {
                        work.push((e, post_st));
                        work.push((s, 0));
                    }
                    _ => match map_leaf(self, e) {
                        FlatLeaf::Done(res) => {
                            if post_st == 2 {
                                memo.insert(e, res);
                            }
                            out.push(res);
                        }
                        FlatLeaf::Redirect(target) => {
                            if post_st == 2 {
                                work.push((e, 3));
                            }
                            work.push((target, 0));
                        }
                    },
                }
            } else if st == 3 {
                let resolved = *out.last().expect("redirect target");
                memo.insert(e, resolved);
            } else {
                let res = match self.kind(e) {
                    ExprKind::Subst(inner, env_id) => {
                        let k = self.env_slice(env_id).len();
                        let mut new_vals = vec![0u32; k];
                        for slot in new_vals.iter_mut().rev() {
                            *slot = out.pop().expect("subst env elem");
                        }
                        let new_inner = out.pop().expect("subst inner");
                        if new_inner == inner && new_vals.as_slice() == self.env_slice(env_id) {
                            e
                        } else if self.fv_mask_raw(new_inner) == self.fv_mask_raw(inner) {
                            let new_env = self.intern_env(&new_vals);
                            self.mk_subst_raw(new_inner, new_env)
                        } else {
                            let stepped = self.step_subst_one_layer(inner, env_id, false);
                            {
                                if st == 2 {
                                    work.push((e, 3));
                                }
                                work.push((stepped, 0));
                                continue;
                            }
                        }
                    }
                    ExprKind::App(f, a) => {
                        let na = out.pop().expect("app arg");
                        let nf = out.pop().expect("app fn");
                        if nf == f && na == a {
                            e
                        } else {
                            self.mk_app(nf, na)
                        }
                    }
                    ExprKind::Lam(n, bi, ty, b) => {
                        let nb = out.pop().expect("lam body");
                        let nt = out.pop().expect("lam ty");
                        if nt == ty && nb == b {
                            e
                        } else {
                            self.mk_lam(n, bi, nt, nb)
                        }
                    }
                    ExprKind::Pi(n, bi, ty, b) => {
                        let nb = out.pop().expect("pi body");
                        let nt = out.pop().expect("pi ty");
                        if nt == ty && nb == b {
                            e
                        } else {
                            self.mk_pi(n, bi, nt, nb)
                        }
                    }
                    ExprKind::Let(n, ty, v, b) => {
                        let nb = out.pop().expect("let body");
                        let nv = out.pop().expect("let val");
                        let nt = out.pop().expect("let ty");
                        if nt == ty && nv == v && nb == b {
                            e
                        } else {
                            self.mk_let(n, nt, nv, nb)
                        }
                    }
                    ExprKind::Proj(sn, idx, s) => {
                        let ns = out.pop().expect("proj inner");
                        if ns == s {
                            e
                        } else {
                            self.mk_proj(sn, idx, ns)
                        }
                    }
                    _ => unreachable!(),
                };
                if st == 2 {
                    memo.insert(e, res);
                }
                out.push(res);
            }
        }
        self.lvl_memo = memo;
        out.pop().expect("fold_flat_dag result")
    }
}

enum FlatLeaf {
    Done(ExprId),
    Redirect(ExprId),
}
