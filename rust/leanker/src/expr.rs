// SPDX-License-Identifier: BSD-2-Clause

//! Pure 16-byte hash-consed Lean 4 syntax DAG (`ExprArena`) with O(1) read-only `Arc` forks.

use std::sync::Arc;

/// Compact 8-byte `(start, len)` slice descriptor into an arena buffer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BankSlice<T>(u32, u32, core::marker::PhantomData<fn() -> T>);

impl<T> BankSlice<T> {
    /// Constructs a slice descriptor from raw `(start, len)` coordinates.
    #[inline(always)]
    pub const fn from_raw(start: u32, len: u32) -> Self {
        Self(start, len, core::marker::PhantomData)
    }
    /// Returns the raw starting offset.
    #[inline(always)]
    pub const fn start_raw(self) -> u32 {
        self.0
    }
    /// Returns the element count.
    #[inline(always)]
    pub const fn len(self) -> usize {
        self.1 as usize
    }
    /// Returns `true` if `len == 0`.
    #[inline(always)]
    pub const fn is_empty(self) -> bool {
        self.1 == 0
    }
}
use stria::{FlatMap, FlatSet, InternTable, hash_u64_pair};

use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::NatLit;

/// Identifier of an expression node in [`ExprArena`].
pub type ExprId = u32;
/// Identifier of an opened local free variable.
pub type FVarId = u32;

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

/// Canonical Lean 4 expression constructor stored in [`ExprArena`].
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
}

pub(crate) const FLAG_HAS_FVAR: u8 = 1 << 0;
pub(crate) const FLAG_HAS_LEVEL_PARAM: u8 = 1 << 1;
pub(crate) const FLAG_BODY_B0: u8 = 1 << 2;
const MAX_PACKED_RANGE: u32 = 0x00FF_FFFF;

pub(crate) const TAG_BVAR: u8 = 0;
pub(crate) const TAG_FVAR: u8 = 1;
pub(crate) const TAG_SORT: u8 = 2;
pub(crate) const TAG_CONST: u8 = 3;
pub(crate) const TAG_APP: u8 = 4;
pub(crate) const TAG_LAM: u8 = 5;
pub(crate) const TAG_PI: u8 = 6;
pub(crate) const TAG_LET: u8 = 7;
pub(crate) const TAG_NAT: u8 = 8;
pub(crate) const TAG_STR: u8 = 9;
pub(crate) const TAG_PROJ: u8 = 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TransientScope {
    UnsealOnExit(bool),
    ResetEmptyOverlay,
    KeepOverlay,
}

#[repr(C, align(16))]
#[derive(Clone, Copy, Debug)]
pub(crate) struct ExprEntry {
    pub(crate) w0: u32,
    pub(crate) w1: u32,
    pub(crate) w2: u32,
    pub(crate) w3: u32,
}

const _: () = assert!(std::mem::size_of::<ExprEntry>() == 16);

impl ExprEntry {
    fn pack(tag: u8, flags: u8, range: u32, w1: u32, w2: u32, w3: u32) -> Self {
        let w0 = (tag as u32) | (((flags & 0xF) as u32) << 4) | (range.min(MAX_PACKED_RANGE) << 8);
        Self { w0, w1, w2, w3 }
    }
    fn tag(self) -> u8 {
        (self.w0 & 0xF) as u8
    }
    fn flags(self) -> u8 {
        ((self.w0 >> 4) & 0xF) as u8
    }
    fn packed_range(self) -> u32 {
        self.w0 >> 8
    }
    #[inline(always)]
    pub(crate) fn has_open_slot_tag(tag: u8) -> bool {
        matches!(tag, TAG_APP | TAG_PI | TAG_LAM)
    }
    fn same_non_const(self, o: Self) -> bool {
        self.tag() == o.tag()
            && self.w1 == o.w1
            && self.w2 == o.w2
            && (Self::has_open_slot_tag(self.tag()) || self.w3 == o.w3)
    }
    fn hash_non_const(self) -> u64 {
        let w3 = if Self::has_open_slot_tag(self.tag()) {
            0
        } else {
            self.w3
        };
        hash_u64_pair(
            ((self.tag() as u64) << 32) | (w3 as u64),
            ((self.w1 as u64) << 32) | (self.w2 as u64),
        )
    }
    fn hash_const(name: NameId, us: &[LevelId]) -> u64 {
        us.iter()
            .fold(hash_u64_pair(TAG_CONST as u64, name as u64), |a, &u| {
                hash_u64_pair(a, u as u64)
            })
    }
    fn const_levels(self, llists: &[LevelId], ll_off: u32) -> &[LevelId] {
        if self.w3 == 0 {
            &[]
        } else {
            let st = (self.w2 - ll_off) as usize;
            &llists[st..st + self.w3 as usize]
        }
    }
    fn hash_in(self, llists: &[LevelId], ll_off: u32) -> u64 {
        if self.tag() == TAG_CONST {
            Self::hash_const(self.w1, self.const_levels(llists, ll_off))
        } else {
            self.hash_non_const()
        }
    }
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
            _ => unreachable!(),
        }
    }
}

#[derive(Clone, Debug, Default)]
struct ExprStore {
    entries: Vec<ExprEntry>,
    masks: Vec<u64>,
    llists: Vec<LevelId>,
    intern: InternTable,
    nats: Vec<NatLit>,
    nat_intern: FlatMap<NatLit, u32>,
    strings: Vec<String>,
    str_intern: FlatMap<String, u32>,
    overflow_bvar: FlatMap<ExprId, u32>,
    next_open_app: u32,
}

impl ExprStore {
    fn with_cap(cap: usize, bulk: bool) -> Self {
        Self {
            entries: Vec::with_capacity(cap),
            masks: Vec::with_capacity(cap),
            llists: Vec::with_capacity((cap / 16).max(16)),
            intern: if bulk {
                InternTable::new()
            } else {
                InternTable::with_capacity(cap)
            },
            ..Self::default()
        }
    }
    fn clear(&mut self) {
        self.entries.clear();
        self.masks.clear();
        self.llists.clear();
        self.intern.clear();
        self.nats.clear();
        self.nat_intern.clear();
        self.strings.clear();
        self.str_intern.clear();
        self.overflow_bvar.clear();
        self.next_open_app = 0;
    }
}

/// Immutable-base + worker-overlay Lean 4 syntax DAG.
#[derive(Clone, Debug)]
pub struct ExprArena {
    base: Option<Arc<ExprStore>>,
    base_len: u32,
    local: ExprStore,
    bulk_import: bool,
    bvar_lut: [u32; 64],
}

impl Default for ExprArena {
    fn default() -> Self {
        Self::new()
    }
}

impl ExprArena {
    /// Creates an empty [`ExprArena`] with default capacity.
    pub fn new() -> Self {
        Self::with_node_capacity(1024)
    }

    /// Creates an empty [`ExprArena`] pre-sized for `cap` expression nodes.
    pub fn with_node_capacity(cap: usize) -> Self {
        Self {
            base: None,
            base_len: 0,
            local: ExprStore::with_cap(cap.max(64), cap >= 65_536),
            bulk_import: false,
            bvar_lut: [u32::MAX; 64],
        }
    }

    /// Enables or disables O(1) uninterned node emission for already-DAG-shared NDJSON streams.
    #[inline(always)]
    pub fn set_bulk_import(&mut self, bulk: bool) {
        self.bulk_import = bulk;
    }

    #[inline(always)]
    pub(crate) fn is_bulk_import(&self) -> bool {
        self.bulk_import
    }

    pub(crate) fn empty_placeholder() -> Self {
        Self {
            bvar_lut: [u32::MAX; 64],
            ..Self::default()
        }
    }

    pub(crate) fn ensure_interned_for_fork(&mut self) {
        self.seal_shared();
        if let Some(prev) = self.base.take() {
            let mut m = Arc::unwrap_or_clone(prev);
            if m.intern.is_empty() && !m.entries.is_empty() {
                m.intern = InternTable::with_capacity(m.entries.len());
                for (i, ent) in m.entries.iter().copied().enumerate() {
                    let h = ent.hash_in(&m.llists, 0);
                    m.intern.insert_unique(h, i as u32, |idx| {
                        m.entries[idx as usize].hash_in(&m.llists, 0)
                    });
                }
            }
            self.base = Some(Arc::new(m));
        }
    }

    /// Seals current expressions into an immutable `Arc` base so parallel workers fork in O(1).
    pub fn seal_shared(&mut self) {
        self.bulk_import = false;
        if self.base.is_some() && self.local.entries.is_empty() {
            return;
        }
        let merged = if let Some(prev) = self.base.take() {
            let mut m = Arc::unwrap_or_clone(prev);
            let base_n = m.entries.len() as u32;
            m.llists.extend_from_slice(&self.local.llists);
            m.masks.extend_from_slice(&self.local.masks);
            for (i, mut ent) in self.local.entries.iter().copied().enumerate() {
                if ExprEntry::has_open_slot_tag(ent.tag()) && ent.w3 != 0 {
                    m.next_open_app += 1;
                    ent.w3 = m.next_open_app;
                }
                let id = base_n + i as u32;
                m.entries.push(ent);
                if !m.intern.is_empty() || m.entries.len() <= 65_536 {
                    let h = ent.hash_in(&m.llists, 0);
                    m.intern
                        .insert_unique(h, id, |idx| m.entries[idx as usize].hash_in(&m.llists, 0));
                }
            }
            for nl in self.local.nats.drain(..) {
                let id = m.nats.len() as u32;
                m.nat_intern.insert(nl.clone(), id);
                m.nats.push(nl);
            }
            for st in self.local.strings.drain(..) {
                let id = m.strings.len() as u32;
                m.str_intern.insert(st.clone(), id);
                m.strings.push(st);
            }
            for (&k, &v) in self.local.overflow_bvar.iter() {
                m.overflow_bvar.insert(k, v);
            }
            self.local.clear();
            m
        } else {
            std::mem::take(&mut self.local)
        };
        self.base_len = merged.entries.len() as u32;
        self.base = Some(Arc::new(merged));
    }

    pub(crate) fn begin_transient_scope(&mut self) -> TransientScope {
        if self.base.is_none() {
            let prev = self.bulk_import;
            self.seal_shared();
            TransientScope::UnsealOnExit(prev)
        } else if self.local.entries.is_empty() {
            TransientScope::ResetEmptyOverlay
        } else {
            TransientScope::KeepOverlay
        }
    }

    #[inline(always)]
    pub(crate) fn has_base(&self) -> bool {
        self.base.is_some()
    }

    pub(crate) fn end_transient_scope(&mut self, scope: TransientScope) -> bool {
        match scope {
            TransientScope::UnsealOnExit(prev) => {
                self.local = Arc::into_inner(self.base.take().expect("base")).expect("sole owner");
                self.base_len = 0;
                self.bulk_import = prev;
                true
            }
            TransientScope::ResetEmptyOverlay => {
                self.reset_worker_overlay();
                true
            }
            TransientScope::KeepOverlay => false,
        }
    }

    /// Resets mutable worker overlay allocations in O(1).
    pub fn reset_worker_overlay(&mut self) {
        let bl = self.base_len;
        self.local.clear();
        for s in &mut self.bvar_lut {
            if *s >= bl {
                *s = u32::MAX;
            }
        }
    }

    /// Approximate resident byte footprint of the mutable worker overlay.
    pub fn overlay_bytes(&self) -> usize {
        self.local.entries.len() * 24
            + self.local.llists.len() * 4
            + self.local.nats.len() * 48
            + self.local.strings.len() * 32
    }

    /// Forks a zero-copy worker overlay in O(1) when [`Self::seal_shared`] has been called.
    pub fn fork(&self) -> Self {
        if self.base.is_some() && self.local.entries.is_empty() {
            Self {
                base: self.base.clone(),
                base_len: self.base_len,
                local: ExprStore::default(),
                bulk_import: false,
                bvar_lut: self.bvar_lut,
            }
        } else {
            let mut c = self.clone();
            c.bulk_import = false;
            c
        }
    }

    #[inline(always)]
    pub(crate) fn base_slices(&self) -> (&[ExprEntry], &[u64]) {
        self.base
            .as_ref()
            .map_or((&[], &[]), |b| (b.entries.as_slice(), b.masks.as_slice()))
    }
    #[inline(always)]
    pub(crate) fn is_pure_bulk(&self) -> bool {
        self.bulk_import && self.base_len == 0
    }

    #[inline(always)]
    pub(crate) fn entry(&self, id: ExprId) -> ExprEntry {
        if id < self.base_len {
            self.base.as_deref().unwrap().entries[id as usize]
        } else {
            self.local.entries[(id - self.base_len) as usize]
        }
    }

    #[inline(always)]
    pub(crate) fn mask(&self, id: ExprId) -> u64 {
        if id < self.base_len {
            self.base.as_deref().unwrap().masks[id as usize]
        } else {
            self.local.masks[(id - self.base_len) as usize]
        }
    }

    /// Total number of expressions in the arena (base + overlay).
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.base_len as usize + self.local.entries.len()
    }

    /// Base length sealed in `Arc`.
    #[inline(always)]
    pub fn base_len(&self) -> u32 {
        self.base_len
    }

    #[inline(always)]
    pub(crate) fn overlay_is_empty(&self) -> bool {
        self.local.entries.is_empty()
    }

    /// Returns `true` if the arena holds zero expressions.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Decodes the [`ExprKind`] of `id`.
    #[inline(always)]
    pub fn kind(&self, id: ExprId) -> ExprKind {
        self.entry(id).kind()
    }

    #[cold]
    #[inline(never)]
    fn overflow_range(&self, id: ExprId) -> u32 {
        self.local
            .overflow_bvar
            .get(&id)
            .or_else(|| self.base.as_ref().and_then(|b| b.overflow_bvar.get(&id)))
            .copied()
            .unwrap_or(MAX_PACKED_RANGE)
    }

    #[inline(always)]
    fn entry_range(&self, id: ExprId, ent: ExprEntry) -> u32 {
        let r = ent.packed_range();
        if r < MAX_PACKED_RANGE {
            r
        } else {
            self.overflow_range(id)
        }
    }

    /// Smallest `k` such that every loose `BVar(i)` in `id` satisfies `i < k`.
    #[inline(always)]
    pub fn loose_bvar_range(&self, id: ExprId) -> u32 {
        self.entry_range(id, self.entry(id))
    }

    /// Returns `true` if `id` contains any [`ExprKind::FVar`].
    #[inline(always)]
    pub fn has_fvar(&self, id: ExprId) -> bool {
        (self.entry(id).flags() & FLAG_HAS_FVAR) != 0
    }

    /// Returns `true` iff `id` has zero loose `BVar`s and zero `FVar`s.
    #[inline(always)]
    pub fn is_closed_no_fvar(&self, id: ExprId) -> bool {
        let e = self.entry(id);
        e.packed_range() == 0 && (e.flags() & FLAG_HAS_FVAR) == 0
    }

    /// Exact 63-bit free `BVar` mask when all referenced `BVar`s through `id`'s sub-DAG are `< 63`.
    #[inline(always)]
    pub fn bvar_mask63(&self, id: ExprId) -> Option<u64> {
        let m = self.mask(id);
        (m != u64::MAX).then_some(m)
    }

    /// Returns `true` if `id` mentions any universe parameter.
    #[inline(always)]
    pub fn has_level_param(&self, id: ExprId) -> bool {
        (self.entry(id).flags() & FLAG_HAS_LEVEL_PARAM) != 0
    }

    /// Unwinds nested applications, returning `(head, arity)`.
    pub fn app_head_and_arity(&self, mut e: ExprId) -> (ExprId, usize) {
        let mut n = 0usize;
        while self.entry(e).tag() == TAG_APP {
            e = self.entry(e).w1;
            n += 1;
        }
        (e, n)
    }

    #[inline(always)]
    pub(crate) fn collect_app_slice<const N: usize>(
        &self,
        base_es: &[ExprEntry],
        mut cur: ExprId,
        out: &mut [ExprId; N],
    ) -> (ExprId, usize, bool) {
        let (mut n, bl) = (0usize, base_es.len() as u32);
        while cur < bl {
            let e = base_es[cur as usize];
            if e.tag() != TAG_APP {
                return (cur, n, false);
            }
            if n == N {
                return (cur, N, true);
            }
            (out[n], cur, n) = (e.w2, e.w1, n + 1);
        }
        loop {
            let e = self.entry(cur);
            if e.tag() != TAG_APP {
                return (cur, n, false);
            }
            if n == N {
                return (cur, N, true);
            }
            (out[n], cur, n) = (e.w2, e.w1, n + 1);
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn collect_apps_wide(
        &self,
        base_es: &[ExprEntry],
        mut c: ExprId,
    ) -> (ExprId, Vec<ExprId>) {
        let (mut ov, bl) = (Vec::with_capacity(32), base_es.len() as u32);
        loop {
            let ce = if c < bl {
                base_es[c as usize]
            } else {
                self.entry(c)
            };
            if ce.tag() != TAG_APP {
                return (c, ov);
            }
            ov.push(ce.w2);
            c = ce.w1;
        }
    }

    #[inline(always)]
    pub(crate) const fn mk_clo(
        env: VEnvId,
        sub: SubId,
        body: ExprId,
        binder_w0: u32,
        typed: bool,
    ) -> Clo {
        Clo {
            env,
            sub,
            body,
            typed,
            uses_b0: (binder_w0 & ((FLAG_BODY_B0 as u32) << 4)) != 0,
        }
    }

    #[inline(always)]
    pub(crate) fn level_at(&self, st: u32) -> LevelId {
        let bl = self.base.as_ref().map_or(0, |b| b.llists.len() as u32);
        if st < bl {
            self.base.as_ref().expect("base").llists[st as usize]
        } else {
            self.local.llists[(st - bl) as usize]
        }
    }

    /// Resolves a universe argument list slice.
    #[inline(always)]
    pub fn level_slice(&self, slice: BankSlice<LevelId>) -> &[LevelId] {
        if slice.is_empty() {
            return &[];
        }
        let bl = self.base.as_ref().map_or(0, |b| b.llists.len() as u32);
        let st = slice.start_raw();
        let len = slice.len();
        if st < bl {
            &self.base.as_ref().expect("base").llists[st as usize..st as usize + len]
        } else {
            let ls = (st - bl) as usize;
            &self.local.llists[ls..ls + len]
        }
    }

    /// Resolves a [`NatLit`] literal ID.
    #[inline(always)]
    pub fn nat(&self, id: u32) -> &NatLit {
        let bn = self.base.as_ref().map_or(0, |b| b.nats.len() as u32);
        if id < bn {
            &self.base.as_ref().expect("base").nats[id as usize]
        } else {
            &self.local.nats[(id - bn) as usize]
        }
    }

    /// Resolves an interned string literal ID.
    #[inline(always)]
    pub fn string(&self, id: u32) -> &str {
        let bs = self.base.as_ref().map_or(0, |b| b.strings.len() as u32);
        if id < bs {
            &self.base.as_ref().expect("base").strings[id as usize]
        } else {
            &self.local.strings[(id - bs) as usize]
        }
    }

    #[inline]
    fn emit(&mut self, mut cand: ExprEntry, range: u32, mask: u64) -> ExprId {
        let bn = self.base_len;
        let base_oa = self.base.as_ref().map_or(0, |b| b.next_open_app);
        if !self.bulk_import {
            let h = cand.hash_non_const();
            if let Some(ref b) = self.base
                && !b.intern.is_empty()
                && let Some(id) = b
                    .intern
                    .find_id(h, |i| b.entries[i as usize].same_non_const(cand))
            {
                return id;
            }
            let id = self.local.intern.intern_in(
                &mut (
                    &mut self.local.entries,
                    &mut self.local.masks,
                    &mut self.local.next_open_app,
                ),
                h,
                |(es, _, _), id| es[(id - bn) as usize].same_non_const(cand),
                |(es, ms, noa)| {
                    let mut entry = cand;
                    if ExprEntry::has_open_slot_tag(entry.tag())
                        && (range != 0 || (entry.flags() & FLAG_HAS_FVAR) != 0)
                    {
                        **noa += 1;
                        entry.w3 = base_oa + **noa;
                    }
                    let id = bn + es.len() as u32;
                    es.push(entry);
                    ms.push(mask);
                    id
                },
                |(es, _, _), id| es[(id - bn) as usize].hash_non_const(),
            );
            if range >= MAX_PACKED_RANGE {
                self.local.overflow_bvar.insert(id, range);
            }
            return id;
        }
        if ExprEntry::has_open_slot_tag(cand.tag())
            && (range != 0 || (cand.flags() & FLAG_HAS_FVAR) != 0)
        {
            self.local.next_open_app += 1;
            cand.w3 = base_oa + self.local.next_open_app;
        }
        let id = bn + self.local.entries.len() as u32;
        self.local.entries.push(cand);
        self.local.masks.push(mask);
        if range >= MAX_PACKED_RANGE {
            self.local.overflow_bvar.insert(id, range);
        }
        id
    }

    /// Interns a [`NatLit`] literal expression.
    pub fn intern_nat(&mut self, n: NatLit) -> ExprId {
        let bn = self.base.as_ref().map_or(0, |b| b.nats.len() as u32);
        let nid = self
            .base
            .as_ref()
            .and_then(|b| b.nat_intern.get(&n).copied())
            .or_else(|| self.local.nat_intern.get(&n).copied())
            .unwrap_or_else(|| {
                let id = bn + self.local.nats.len() as u32;
                self.local.nat_intern.insert(n.clone(), id);
                self.local.nats.push(n);
                id
            });
        self.emit(ExprEntry::pack(TAG_NAT, 0, 0, nid, 0, 0), 0, 0)
    }

    /// Interns a UTF-8 string literal expression.
    pub fn intern_str(&mut self, s: &str) -> ExprId {
        let bs = self.base.as_ref().map_or(0, |b| b.strings.len() as u32);
        let sid = self
            .base
            .as_ref()
            .and_then(|b| b.str_intern.get(s).copied())
            .or_else(|| self.local.str_intern.get(s).copied())
            .unwrap_or_else(|| {
                let id = bs + self.local.strings.len() as u32;
                let owned = s.to_owned();
                self.local.str_intern.insert(owned.clone(), id);
                self.local.strings.push(owned);
                id
            });
        self.emit(ExprEntry::pack(TAG_STR, 0, 0, sid, 0, 0), 0, 0)
    }

    /// Constructs `BVar(idx)`.
    #[inline]
    pub fn mk_bvar(&mut self, idx: u32) -> ExprId {
        if !self.bulk_import && idx < 64 {
            let c = self.bvar_lut[idx as usize];
            if (c as usize) < self.len()
                && self.entry(c).tag() == TAG_BVAR
                && self.entry(c).w1 == idx
            {
                return c;
            }
        }
        let mask = if idx < 63 { 1u64 << idx } else { u64::MAX };
        let id = self.emit(
            ExprEntry::pack(TAG_BVAR, 0, idx.saturating_add(1), idx, 0, 0),
            idx.saturating_add(1),
            mask,
        );
        if idx < 64 {
            self.bvar_lut[idx as usize] = id;
        }
        id
    }

    /// Constructs `FVar(id)`.
    pub fn mk_fvar(&mut self, id: FVarId) -> ExprId {
        self.emit(ExprEntry::pack(TAG_FVAR, FLAG_HAS_FVAR, 0, id, 0, 0), 0, 0)
    }

    /// Constructs `Sort(u)`.
    #[inline]
    pub fn mk_sort(&mut self, levels: &LevelArena, u: LevelId) -> ExprId {
        let fl = if levels.has_param(u) {
            FLAG_HAS_LEVEL_PARAM
        } else {
            0
        };
        self.emit(ExprEntry::pack(TAG_SORT, fl, 0, u, 0, 0), 0, 0)
    }

    /// Constructs `Const(name, us)`.
    #[inline]
    pub fn mk_const(&mut self, levels: &LevelArena, name: NameId, us: &[LevelId]) -> ExprId {
        let fl = if us.iter().any(|u| levels.has_param(*u)) {
            FLAG_HAS_LEVEL_PARAM
        } else {
            0
        };
        let bn = self.base_len;
        let bl = self.base.as_ref().map_or(0, |b| b.llists.len() as u32);
        if !self.bulk_import {
            let h = ExprEntry::hash_const(name, us);
            if let Some(ref b) = self.base
                && !b.intern.is_empty()
                && let Some(id) = b.intern.find_id(h, |i| {
                    let e = b.entries[i as usize];
                    e.tag() == TAG_CONST && e.w1 == name && e.const_levels(&b.llists, 0) == us
                })
            {
                return id;
            }
            return self.local.intern.intern_in(
                &mut (
                    &mut self.local.entries,
                    &mut self.local.masks,
                    &mut self.local.llists,
                ),
                h,
                |(es, _, ls), id| {
                    let e = es[(id - bn) as usize];
                    e.tag() == TAG_CONST && e.w1 == name && e.const_levels(ls, bl) == us
                },
                |(es, ms, ls)| {
                    let st = if us.is_empty() {
                        0
                    } else {
                        bl + ls.len() as u32
                    };
                    ls.extend_from_slice(us);
                    let id = bn + es.len() as u32;
                    es.push(ExprEntry::pack(TAG_CONST, fl, 0, name, st, us.len() as u32));
                    ms.push(0);
                    id
                },
                |(es, _, ls), id| es[(id - bn) as usize].hash_in(ls, bl),
            );
        }
        let st = if us.is_empty() {
            0
        } else {
            bl + self.local.llists.len() as u32
        };
        if !us.is_empty() {
            self.local.llists.extend_from_slice(us);
        }
        let id = bn + self.local.entries.len() as u32;
        self.local
            .entries
            .push(ExprEntry::pack(TAG_CONST, fl, 0, name, st, us.len() as u32));
        self.local.masks.push(0);
        id
    }

    /// Constructs `App(f, a)`.
    #[inline]
    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let (ef, ea) = (self.entry(f), self.entry(a));
        let fl = (ef.flags() | ea.flags()) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let r = self.entry_range(f, ef).max(self.entry_range(a, ea));
        self.emit(
            ExprEntry::pack(TAG_APP, fl, r, f, a, 0),
            r,
            self.mask(f) | self.mask(a),
        )
    }

    /// Constructs curried `f a_0 ... a_{n-1}`.
    pub fn mk_app_many(&mut self, mut f: ExprId, args: &[ExprId]) -> ExprId {
        for &a in args {
            f = self.mk_app(f, a);
        }
        f
    }

    #[inline]
    fn mk_binder(&mut self, tag: u8, ty: ExprId, body: ExprId) -> ExprId {
        let (et, eb) = (self.entry(ty), self.entry(body));
        let mb = self.mask(body);
        let b0 = if (eb.w0 >> 8) != 0 && (mb & 1) != 0 {
            FLAG_BODY_B0
        } else {
            0
        };
        let fl = ((et.flags() | eb.flags()) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM)) | b0;
        let r = self
            .entry_range(ty, et)
            .max(self.entry_range(body, eb).saturating_sub(1));
        let m = if mb == u64::MAX {
            u64::MAX
        } else {
            self.mask(ty) | (mb >> 1)
        };
        self.emit(ExprEntry::pack(tag, fl, r, ty, body, 0), r, m)
    }

    /// Constructs `Lam(name, bi, ty, body)`.
    #[inline]
    pub fn mk_lam(&mut self, _name: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.mk_binder(TAG_LAM, ty, body)
    }

    /// Constructs `Pi(name, bi, ty, body)`.
    #[inline]
    pub fn mk_pi(&mut self, _name: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.mk_binder(TAG_PI, ty, body)
    }

    /// Constructs `Let(name, ty, val, body)`.
    #[inline]
    pub fn mk_let(&mut self, _name: NameId, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
        let (et, ev, eb) = (self.entry(ty), self.entry(val), self.entry(body));
        let fl = (et.flags() | ev.flags() | eb.flags()) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let r = self
            .entry_range(ty, et)
            .max(self.entry_range(val, ev))
            .max(self.entry_range(body, eb).saturating_sub(1));
        let mb = self.mask(body);
        let m = if mb == u64::MAX {
            u64::MAX
        } else {
            self.mask(ty) | self.mask(val) | (mb >> 1)
        };
        self.emit(ExprEntry::pack(TAG_LET, fl, r, ty, val, body), r, m)
    }

    /// Constructs `Proj(struct_name, idx, expr)`.
    #[inline]
    pub fn mk_proj(&mut self, struct_name: NameId, idx: u32, expr: ExprId) -> ExprId {
        let ee = self.entry(expr);
        let fl = ee.flags() & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let r = self.entry_range(expr, ee);
        self.emit(
            ExprEntry::pack(TAG_PROJ, fl, r, struct_name, idx, expr),
            r,
            self.mask(expr),
        )
    }

    #[inline(always)]
    fn bulk_push(&mut self, entry: ExprEntry, range: u32, mask: u64) -> ExprId {
        let id = self.local.entries.len() as u32;
        self.local.entries.push(entry);
        self.local.masks.push(mask);
        if range >= MAX_PACKED_RANGE {
            self.local.overflow_bvar.insert(id, range);
        }
        id
    }
    #[inline(always)]
    fn bulk_get(&self, id: ExprId) -> (u32, u64) {
        let i = id as usize;
        (self.local.entries[i].w0, self.local.masks[i])
    }
    #[inline(always)]
    fn bulk_w_range(ovf: &FlatMap<ExprId, u32>, id: ExprId, w0: u32) -> u32 {
        let r = w0 >> 8;
        if r < MAX_PACKED_RANGE {
            r
        } else {
            ovf.get(&id).copied().unwrap_or(MAX_PACKED_RANGE)
        }
    }
    #[inline(always)]
    pub(crate) fn bulk_bvar(&mut self, idx: u32) -> ExprId {
        let r = idx.saturating_add(1);
        let id = self.bulk_push(
            ExprEntry::pack(TAG_BVAR, 0, r, idx, 0, 0),
            r,
            if idx < 63 { 1u64 << idx } else { u64::MAX },
        );
        if idx < 64 {
            self.bvar_lut[idx as usize] = id;
        }
        id
    }
    #[inline(always)]
    pub(crate) fn bulk_sort(&mut self, has_param: bool, u: LevelId) -> ExprId {
        self.bulk_push(
            ExprEntry::pack(
                TAG_SORT,
                if has_param { FLAG_HAS_LEVEL_PARAM } else { 0 },
                0,
                u,
                0,
                0,
            ),
            0,
            0,
        )
    }
    #[inline(always)]
    pub(crate) fn bulk_const(&mut self, has_param: bool, name: NameId, us: &[LevelId]) -> ExprId {
        let st = if us.is_empty() {
            0
        } else {
            let s = self.local.llists.len() as u32;
            self.local.llists.extend_from_slice(us);
            s
        };
        self.bulk_push(
            ExprEntry::pack(
                TAG_CONST,
                if has_param { FLAG_HAS_LEVEL_PARAM } else { 0 },
                0,
                name,
                st,
                us.len() as u32,
            ),
            0,
            0,
        )
    }
    #[inline(always)]
    pub(crate) fn bulk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let ((wf, mf), (wa, ma)) = (self.bulk_get(f), self.bulk_get(a));
        let fl = (((wf | wa) >> 4) as u8) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let r = Self::bulk_w_range(&self.local.overflow_bvar, f, wf).max(Self::bulk_w_range(
            &self.local.overflow_bvar,
            a,
            wa,
        ));
        let slot = if r != 0 || (fl & FLAG_HAS_FVAR) != 0 {
            self.local.next_open_app += 1;
            self.local.next_open_app
        } else {
            0
        };
        self.bulk_push(ExprEntry::pack(TAG_APP, fl, r, f, a, slot), r, mf | ma)
    }
    #[inline(always)]
    pub(crate) fn bulk_binder(&mut self, tag: u8, ty: ExprId, body: ExprId) -> ExprId {
        let ((wt, mt), (wb, mb)) = (self.bulk_get(ty), self.bulk_get(body));
        let b0 = if (wb >> 8) != 0 && (mb & 1) != 0 {
            FLAG_BODY_B0
        } else {
            0
        };
        let fl = ((((wt | wb) >> 4) as u8) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM)) | b0;
        let r = Self::bulk_w_range(&self.local.overflow_bvar, ty, wt)
            .max(Self::bulk_w_range(&self.local.overflow_bvar, body, wb).saturating_sub(1));
        let m = if mb == u64::MAX {
            u64::MAX
        } else {
            mt | (mb >> 1)
        };
        let slot = if r != 0 || (fl & FLAG_HAS_FVAR) != 0 {
            self.local.next_open_app += 1;
            self.local.next_open_app
        } else {
            0
        };
        self.bulk_push(ExprEntry::pack(tag, fl, r, ty, body, slot), r, m)
    }
    #[inline(always)]
    pub(crate) fn bulk_let(&mut self, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
        let ((wt, mt), (wv, mv), (wb, mb)) =
            (self.bulk_get(ty), self.bulk_get(val), self.bulk_get(body));
        let fl = (((wt | wv | wb) >> 4) as u8) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let r = Self::bulk_w_range(&self.local.overflow_bvar, ty, wt)
            .max(Self::bulk_w_range(&self.local.overflow_bvar, val, wv))
            .max(Self::bulk_w_range(&self.local.overflow_bvar, body, wb).saturating_sub(1));
        let m = if mb == u64::MAX {
            u64::MAX
        } else {
            mt | mv | (mb >> 1)
        };
        self.bulk_push(ExprEntry::pack(TAG_LET, fl, r, ty, val, body), r, m)
    }
    #[inline(always)]
    pub(crate) fn bulk_proj(&mut self, sname: NameId, idx: u32, expr: ExprId) -> ExprId {
        let (we, me) = self.bulk_get(expr);
        let fl = ((we >> 4) as u8) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let r = Self::bulk_w_range(&self.local.overflow_bvar, expr, we);
        self.bulk_push(ExprEntry::pack(TAG_PROJ, fl, r, sname, idx, expr), r, me)
    }

    /// Returns `true` if `e` is syntactically [`ExprKind::Pi`].
    pub fn is_pi(&self, e: ExprId) -> bool {
        self.entry(e).tag() == TAG_PI
    }

    /// Unwinds curried applications `f a_0 ... a_{n-1}` into `out_args` (left-to-right).
    pub fn unfold_apps(&self, mut e: ExprId, out_args: &mut Vec<ExprId>) -> ExprId {
        let base = out_args.len();
        while self.entry(e).tag() == TAG_APP {
            let ent = self.entry(e);
            out_args.push(ent.w2);
            e = ent.w1;
        }
        out_args[base..].reverse();
        e
    }

    /// Identity shim (explicit syntactic substitutions were retired by semantic NbE).
    pub fn materialize_subst(&self, e: ExprId) -> ExprId {
        e
    }

    /// Lean `instantiate_rev(e, subst)`: `BVar(0)` maps to `subst.last()`.
    pub fn instantiate_rev(&mut self, e: ExprId, subst: &[ExprId]) -> ExprId {
        if subst.is_empty() || self.loose_bvar_range(e) == 0 {
            return e;
        }
        self.fold_dag(
            e,
            0,
            true,
            |a, id, off| a.loose_bvar_range(id) <= off,
            |a, id, off| match a.kind(id) {
                ExprKind::BVar(idx) if idx >= off => {
                    let rel = (idx - off) as usize;
                    if rel < subst.len() {
                        a.lift_loose_bvars(subst[subst.len() - 1 - rel], 0, off)
                    } else {
                        a.mk_bvar(idx - subst.len() as u32)
                    }
                }
                _ => id,
            },
        )
    }

    /// Single-binder instantiation (`BVar(0) -> arg`).
    pub fn instantiate1(&mut self, e: ExprId, arg: ExprId) -> ExprId {
        self.instantiate_rev(e, &[arg])
    }

    /// Shifts loose `BVar(i)` with `i >= from` up by `amount`.
    pub fn lift_loose_bvars(&mut self, e: ExprId, from: u32, amount: u32) -> ExprId {
        if amount == 0 || self.loose_bvar_range(e) <= from {
            return e;
        }
        self.fold_dag(
            e,
            from,
            true,
            |a, id, f| a.loose_bvar_range(id) <= f,
            |a, id, f| match a.kind(id) {
                ExprKind::BVar(i) if i >= f => a.mk_bvar(i + amount),
                _ => id,
            },
        )
    }

    /// Abstracts `fvars[0..n]` into `BVar(n-1) .. BVar(0)`.
    pub fn abstract_fvars(&mut self, e: ExprId, fvars: &[FVarId]) -> ExprId {
        if fvars.is_empty() || !self.has_fvar(e) {
            return e;
        }
        let sorted = fvars.windows(2).all(|w| w[0] < w[1]);
        self.fold_dag(
            e,
            0,
            true,
            |a, id, _| !a.has_fvar(id),
            |a, id, off| match a.kind(id) {
                ExprKind::FVar(fv) => {
                    let pos = if sorted {
                        fvars.binary_search(&fv).ok()
                    } else {
                        fvars.iter().rposition(|&x| x == fv)
                    };
                    pos.map_or(id, |p| a.mk_bvar(off + (fvars.len() - 1 - p) as u32))
                }
                _ => id,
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
        self.fold_dag(
            e,
            0,
            false,
            |a, id, _| !a.has_level_param(id),
            |a, id, _| match a.kind(id) {
                ExprKind::Sort(u) => {
                    let nu = levels.subst(u, params, args);
                    if nu == u { id } else { a.mk_sort(levels, nu) }
                }
                ExprKind::Const(name, sl) => {
                    let old = a.level_slice(sl).to_vec();
                    let new_us: Vec<LevelId> =
                        old.iter().map(|&u| levels.subst(u, params, args)).collect();
                    if new_us == old {
                        id
                    } else {
                        a.mk_const(levels, name, &new_us)
                    }
                }
                _ => id,
            },
        )
    }

    /// Returns `true` if `BVar(target)` occurs loose inside `root` at depth 0.
    pub fn has_loose_bvar(&self, root: ExprId, target: u32) -> bool {
        if self.loose_bvar_range(root) <= target {
            return false;
        }
        if let Some(m) = self.bvar_mask63(root) {
            return target < 63 && ((m >> target) & 1) == 1;
        }
        let (mut seen, mut work) = (FlatMap::new(), vec![(root, target)]);
        while let Some((e, t)) = work.pop() {
            if self.loose_bvar_range(e) <= t || seen.insert((e, t), ()).is_some() {
                continue;
            }
            match self.kind(e) {
                ExprKind::BVar(i) if i == t => return true,
                ExprKind::App(f, a) => work.extend([(a, t), (f, t)]),
                ExprKind::Lam(_, _, d, b) | ExprKind::Pi(_, _, d, b) => {
                    work.extend([(b, t + 1), (d, t)])
                }
                ExprKind::Let(_, ty, v, b) => work.extend([(b, t + 1), (v, t), (ty, t)]),
                ExprKind::Proj(_, _, s) => work.push((s, t)),
                _ => {}
            }
        }
        false
    }

    fn fold_dag(
        &mut self,
        root: ExprId,
        init_d: u32,
        track_d: bool,
        skip: impl Fn(&Self, ExprId, u32) -> bool,
        mut leaf: impl FnMut(&mut Self, ExprId, u32) -> ExprId,
    ) -> ExprId {
        if skip(self, root, init_d) {
            return root;
        }
        let (mut memo, mut work, mut vals) =
            (FlatMap::new(), vec![(root, init_d, false)], Vec::new());
        while let Some((id, d, post)) = work.pop() {
            if !post {
                if skip(self, id, d) {
                    vals.push(id);
                    continue;
                }
                if let Some(&m) = memo.get(&(id, d)) {
                    vals.push(m);
                    continue;
                }
                let nd = if track_d { d + 1 } else { d };
                match self.kind(id) {
                    ExprKind::App(f, a) => {
                        work.extend([(id, d, true), (a, d, false), (f, d, false)])
                    }
                    ExprKind::Lam(_, _, ty, b) | ExprKind::Pi(_, _, ty, b) => {
                        work.extend([(id, d, true), (b, nd, false), (ty, d, false)]);
                    }
                    ExprKind::Let(_, ty, v, b) => {
                        work.extend([(id, d, true), (b, nd, false), (v, d, false), (ty, d, false)]);
                    }
                    ExprKind::Proj(_, _, s) => work.extend([(id, d, true), (s, d, false)]),
                    _ => {
                        let r = leaf(self, id, d);
                        vals.push(r);
                    }
                }
                continue;
            }
            let r = match self.kind(id) {
                ExprKind::App(f, a) => {
                    let (na, nf) = (vals.pop().unwrap(), vals.pop().unwrap());
                    if nf == f && na == a {
                        id
                    } else {
                        self.mk_app(nf, na)
                    }
                }
                ExprKind::Lam(n, bi, ty, b) => {
                    let (nb, nty) = (vals.pop().unwrap(), vals.pop().unwrap());
                    if nty == ty && nb == b {
                        id
                    } else {
                        self.mk_lam(n, bi, nty, nb)
                    }
                }
                ExprKind::Pi(n, bi, ty, b) => {
                    let (nb, nty) = (vals.pop().unwrap(), vals.pop().unwrap());
                    if nty == ty && nb == b {
                        id
                    } else {
                        self.mk_pi(n, bi, nty, nb)
                    }
                }
                ExprKind::Let(n, ty, v, b) => {
                    let (nb, nv, nty) = (
                        vals.pop().unwrap(),
                        vals.pop().unwrap(),
                        vals.pop().unwrap(),
                    );
                    if nty == ty && nv == v && nb == b {
                        id
                    } else {
                        self.mk_let(n, nty, nv, nb)
                    }
                }
                ExprKind::Proj(sn, idx, s) => {
                    let ns = vals.pop().unwrap();
                    if ns == s {
                        id
                    } else {
                        self.mk_proj(sn, idx, ns)
                    }
                }
                _ => unreachable!(),
            };
            memo.insert((id, d), r);
            vals.push(r);
        }
        vals.pop().unwrap()
    }

    /// Iterative DAG-memoized structural alpha-equivalence across base and overlay nodes.
    pub fn struct_eq(&self, a: ExprId, b: ExprId) -> bool {
        if a == b {
            return true;
        }
        let mut inl = [(0u32, 0u32); 16];
        inl[0] = (a, b);
        let (mut ilen, mut visits) = (1usize, 0usize);
        let mut heap: Vec<(ExprId, ExprId)> = Vec::new();
        let mut seen = FlatSet::new();
        let push = |p: (ExprId, ExprId),
                    il: &mut usize,
                    arr: &mut [(u32, u32); 16],
                    hp: &mut Vec<(ExprId, ExprId)>| {
            if *il < 16 {
                arr[*il] = p;
                *il += 1;
            } else {
                hp.push(p);
            }
        };
        loop {
            let (x, y) = if let Some(p) = heap.pop() {
                p
            } else if ilen > 0 {
                ilen -= 1;
                inl[ilen]
            } else {
                return true;
            };
            if x == y {
                continue;
            }
            visits += 1;
            if visits > 32 && !seen.insert((x, y)) {
                continue;
            }
            match (self.kind(x), self.kind(y)) {
                (ExprKind::BVar(i), ExprKind::BVar(j)) if i == j => {}
                (ExprKind::FVar(i), ExprKind::FVar(j)) if i == j => {}
                (ExprKind::Sort(u), ExprKind::Sort(v)) if u == v => {}
                (ExprKind::Const(na, sa), ExprKind::Const(nb, sb))
                    if (na, self.level_slice(sa)) == (nb, self.level_slice(sb)) => {}
                (ExprKind::App(fa, aa), ExprKind::App(fb, ab)) => {
                    push((fa, fb), &mut ilen, &mut inl, &mut heap);
                    push((aa, ab), &mut ilen, &mut inl, &mut heap);
                }
                (ExprKind::Lam(_, _, ta, ba), ExprKind::Lam(_, _, tb, bb))
                | (ExprKind::Pi(_, _, ta, ba), ExprKind::Pi(_, _, tb, bb)) => {
                    push((ta, tb), &mut ilen, &mut inl, &mut heap);
                    push((ba, bb), &mut ilen, &mut inl, &mut heap);
                }
                (ExprKind::Let(_, ta, va, ba), ExprKind::Let(_, tb, vb, bb)) => {
                    push((ta, tb), &mut ilen, &mut inl, &mut heap);
                    push((va, vb), &mut ilen, &mut inl, &mut heap);
                    push((ba, bb), &mut ilen, &mut inl, &mut heap);
                }
                (ExprKind::NatVal(ia), ExprKind::NatVal(ib)) if self.nat(ia) == self.nat(ib) => {}
                (ExprKind::StrVal(ia), ExprKind::StrVal(ib))
                    if self.string(ia) == self.string(ib) => {}
                (ExprKind::Proj(sa, ia, xa), ExprKind::Proj(sb, ib, xb))
                    if (sa, ia) == (sb, ib) =>
                {
                    push((xa, xb), &mut ilen, &mut inl, &mut heap);
                }
                _ => return false,
            }
        }
    }
}

use crate::level::{LSliceId, SubId};

pub(crate) type ValId = u32;
pub(crate) type VEnvId = u32;

pub(crate) const NONE: u32 = u32::MAX;
pub(crate) const CHECKED_BIT: u32 = 1 << 31;
pub(crate) const OPEN_BIT: u32 = 1 << 30;
pub(crate) const IDX_MASK: u32 = 0x3FFF_FFFF;
pub(crate) const FVAR_UID_BIT: u32 = 1 << 31;
pub(crate) const DERIVE_UID_BIT: u32 = 1 << 30;
pub(crate) const VENV_FRAME: u32 = 1 << 31;
pub(crate) const DUMMY_VAL: ValId = 0;
pub(crate) const SORT1_VAL: ValId = 1;
pub(crate) const NAT0_VAL: ValId = 2;
pub(crate) const SMALL_NAT_CAP: u64 = 4096;
pub(crate) const SENTINEL_VALS: usize = 2 + SMALL_NAT_CAP as usize;
pub(crate) const EMPTY_VENV: VEnvId = 0;

pub(crate) const VT_SORT: u64 = 0;
pub(crate) const VT_NATS: u64 = 1;
pub(crate) const VT_NATB: u64 = 2;
pub(crate) const VT_STR: u64 = 3;
pub(crate) const VT_PI: u64 = 4;
pub(crate) const VT_LAM: u64 = 5;
pub(crate) const VT_NEU: u64 = 6;

#[inline(always)]
pub(crate) const fn pack_u64(hi: u32, lo: u32) -> u64 {
    ((hi as u64) << 32) | (lo as u64)
}

#[inline(always)]
pub(crate) const fn pack_sym(a: u32, b: u32) -> u64 {
    if a <= b {
        pack_u64(a, b)
    } else {
        pack_u64(b, a)
    }
}

#[inline(always)]
pub(crate) const fn pack_open(e: ExprId, sub: SubId, env: VEnvId) -> u64 {
    let ei = ((env & IDX_MASK) << 1) | ((env >> 30) & 1);
    if ((e >> 26) | (sub >> 16) | (ei >> 22)) == 0 {
        ((e as u64) << 38) | ((sub as u64) << 22) | (ei as u64)
    } else {
        u64::MAX
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Clo {
    pub(crate) env: VEnvId,
    pub(crate) sub: SubId,
    pub(crate) body: ExprId,
    pub(crate) typed: bool,
    pub(crate) uses_b0: bool,
}

impl Clo {
    #[inline(always)]
    pub(crate) const fn same_key(self, o: Self) -> bool {
        self.env == o.env && self.sub == o.sub && self.body == o.body && self.typed == o.typed
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Head {
    Local(u32),
    Const(NameId, LSliceId),
    Proj(NameId, u32, ValId),
}

#[derive(Clone, Copy)]
pub(crate) enum Val {
    Sort(LevelId),
    NatSmall(u64),
    NatBig(u32),
    Str(u32),
    Pi(ValId, Clo),
    Lam(ExprId, Clo),
    Neu(Head, u32, u32),
}

#[repr(C, align(16))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct ValRaw(pub(crate) [u64; 2]);

const _: () = assert!(core::mem::size_of::<ValRaw>() == 16);

impl ValRaw {
    #[inline(always)]
    pub(crate) const fn binder(tag: u64, d: u32, c: Clo) -> Self {
        let lo = ((c.sub as u64) << 5)
            | (if c.uses_b0 { 16 } else { 0 })
            | (if c.typed { 8 } else { 0 })
            | tag;
        Self([((d as u64) << 32) | lo, pack_u64(c.env, c.body)])
    }

    #[inline(always)]
    pub(crate) const fn decode_clo(w0: u64, w1: u64) -> Clo {
        Clo {
            env: (w1 >> 32) as u32,
            sub: (w0 as u32) >> 5,
            body: w1 as u32,
            typed: (w0 & 8) != 0,
            uses_b0: (w0 & 16) != 0,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ValMemo {
    pub(crate) whnf_core: u32,
    pub(crate) whnf: u32,
    pub(crate) unfold: u32,
    pub(crate) ty: u32,
}

const EMPTY_MEMO: ValMemo = ValMemo {
    whnf_core: NONE,
    whnf: NONE,
    unfold: NONE,
    ty: NONE,
};

#[derive(Clone, Copy)]
pub(crate) struct VEnvNode(
    pub(crate) u32,
    pub(crate) u32,
    pub(crate) u32,
    pub(crate) u32,
);

#[derive(Clone, Copy, Default)]
pub(crate) struct OpenPinMark {
    pub(crate) raws: usize,
    pub(crate) spines: usize,
    pub(crate) projs: usize,
    pub(crate) venvs: usize,
    pub(crate) frames_buf: usize,
    pub(crate) locals: usize,
}

#[repr(align(256))]
#[derive(Default)]
pub(crate) struct ValTier {
    pub(crate) raws: Vec<ValRaw>,
    pub(crate) memos: Vec<ValMemo>,
    pub(crate) rigid_fps: Vec<u32>,
    pub(crate) spines: Vec<ValId>,
    pub(crate) projs: Vec<(NameId, u32, ValId)>,
    pub(crate) venvs: Vec<VEnvNode>,
    pub(crate) frames_buf: Vec<ValId>,
}

impl ValTier {
    #[inline(always)]
    pub(crate) fn push_raw(&mut self, raw: ValRaw) -> u32 {
        let id = self.raws.len() as u32;
        self.raws.push(raw);
        self.memos.push(EMPTY_MEMO);
        self.rigid_fps.push(0);
        id
    }

    pub(crate) fn used_bytes(&self) -> usize {
        self.raws.len() * 36
            + self.venvs.len() * 16
            + self.projs.len() * 12
            + (self.spines.len() + self.frames_buf.len()) * 4
    }

    pub(crate) fn clear_open(&mut self) {
        self.raws.clear();
        self.raws.shrink_to(65_536);
        self.memos.clear();
        self.memos.shrink_to(65_536);
        self.rigid_fps.clear();
        self.rigid_fps.shrink_to(65_536);
        self.spines.clear();
        self.spines.shrink_to(131_072);
        self.projs.clear();
        self.projs.shrink_to(4_096);
        self.venvs.clear();
        self.venvs.shrink_to(32_768);
        self.frames_buf.clear();
        self.frames_buf.shrink_to(65_536);
    }
}

#[derive(Default)]
pub(crate) struct ValueBank {
    pub(crate) tiers: [ValTier; 2],
    pub(crate) locals: Vec<(u32, ValId, ValId)>,
    pub(crate) nats: Vec<NatLit>,
}

impl ValueBank {
    pub(crate) fn new() -> Self {
        let mut b = Self::default();
        let c = &mut b.tiers[0];
        c.raws.reserve(SENTINEL_VALS + 1024);
        c.memos.reserve(SENTINEL_VALS + 1024);
        c.rigid_fps.reserve(SENTINEL_VALS + 1024);
        c.venvs.push(VEnvNode(0, 0, 0, 0));
        c.push_raw(ValRaw([(LevelArena::ZERO as u64) << 32, 0]));
        c.push_raw(ValRaw([(LevelArena::ONE as u64) << 32, 0]));
        for n in 0..SMALL_NAT_CAP {
            c.push_raw(ValRaw([VT_NATS, n]));
        }
        b
    }

    #[inline(always)]
    fn tier_of(id: u32) -> usize {
        ((id >> 30) & 1) as usize
    }

    #[inline(always)]
    fn can_memo(v: ValId, target: ValId) -> bool {
        (v & OPEN_BIT) != 0 || (target & OPEN_BIT) == 0
    }

    #[inline(always)]
    pub(crate) fn push_val(&mut self, v: ValRaw, open: bool) -> ValId {
        let t = usize::from(open);
        self.tiers[t].push_raw(v) | if open { OPEN_BIT } else { 0 }
    }

    #[inline(always)]
    pub(crate) fn rigid_fp(&self, id: ValId) -> u32 {
        self.tiers[Self::tier_of(id)].rigid_fps[(id & IDX_MASK) as usize]
    }

    #[inline(always)]
    pub(crate) fn set_rigid_fp(&mut self, id: ValId, fp: u32) {
        self.tiers[Self::tier_of(id)].rigid_fps[(id & IDX_MASK) as usize] = fp;
    }

    #[inline(always)]
    pub(crate) fn decode(&self, id: ValId) -> Val {
        let tier = &self.tiers[Self::tier_of(id)];
        let [w0, w1] = tier.raws[(id & IDX_MASK) as usize].0;
        let hi = (w0 >> 32) as u32;
        match w0 & 7 {
            VT_SORT => Val::Sort(hi),
            VT_NATS => Val::NatSmall(w1),
            VT_NATB => Val::NatBig(hi),
            VT_STR => Val::Str(hi),
            VT_PI => Val::Pi(hi, ValRaw::decode_clo(w0, w1)),
            VT_LAM => Val::Lam(hi, ValRaw::decode_clo(w0, w1)),
            _ => {
                let len = (w0 as u32) >> 5;
                match (w0 >> 3) & 3 {
                    0 => Val::Neu(Head::Local(hi), w1 as u32, len),
                    1 => Val::Neu(Head::Const(hi, (w1 >> 32) as u32), w1 as u32, len),
                    _ => {
                        let (s, i, x) = tier.projs[hi as usize];
                        Val::Neu(Head::Proj(s, i, x), w1 as u32, len)
                    }
                }
            }
        }
    }

    #[inline(always)]
    pub(crate) fn memo(&self, id: ValId) -> ValMemo {
        self.tiers[Self::tier_of(id)].memos[(id & IDX_MASK) as usize]
    }

    #[inline(always)]
    pub(crate) fn set_whnf_core(&mut self, v: ValId, r: ValId) {
        if Self::can_memo(v, r) {
            self.tiers[Self::tier_of(v)].memos[(v & IDX_MASK) as usize].whnf_core = r;
        }
    }

    #[inline(always)]
    pub(crate) fn set_whnf(&mut self, v: ValId, r: ValId) {
        if Self::can_memo(v, r) {
            self.tiers[Self::tier_of(v)].memos[(v & IDX_MASK) as usize].whnf = r;
        }
    }

    #[inline(always)]
    pub(crate) fn set_unfold(&mut self, v: ValId, r: ValId) {
        if r == NONE - 1 || Self::can_memo(v, r) {
            self.tiers[Self::tier_of(v)].memos[(v & IDX_MASK) as usize].unfold = r;
        }
    }

    #[inline(always)]
    pub(crate) fn set_ty_if_none(&mut self, v: ValId, t: ValId) {
        if Self::can_memo(v, t) {
            let m = &mut self.tiers[Self::tier_of(v)].memos[(v & IDX_MASK) as usize];
            if m.ty == NONE {
                m.ty = t;
            }
        }
    }

    #[inline(always)]
    pub(crate) fn set_ty_checked(&mut self, v: ValId, pt: ValId, checked: bool) {
        if Self::can_memo(v, pt) {
            let m = &mut self.tiers[Self::tier_of(v)].memos[(v & IDX_MASK) as usize];
            let cb = checked || (m.ty != NONE && (m.ty & CHECKED_BIT) != 0);
            m.ty = pt | if cb { CHECKED_BIT } else { 0 };
        }
    }

    #[inline(always)]
    pub(crate) fn spine(&self, st: u32, len: u32) -> &[ValId] {
        let s = (st & IDX_MASK) as usize;
        &self.tiers[Self::tier_of(st)].spines[s..s + len as usize]
    }

    #[inline(always)]
    pub(crate) fn spine_at(&self, pos: usize) -> ValId {
        self.tiers[(pos >> 30) & 1].spines[pos & (IDX_MASK as usize)]
    }

    #[inline(always)]
    pub(crate) fn venv_node(&self, env: VEnvId) -> VEnvNode {
        self.tiers[Self::tier_of(env)].venvs[(env & IDX_MASK) as usize]
    }

    #[inline(always)]
    pub(crate) fn frame_at(&self, env: VEnvId, pos: u32) -> ValId {
        self.tiers[Self::tier_of(env)].frames_buf[pos as usize]
    }

    #[inline(always)]
    pub(crate) fn frame_slice(&self, env: VEnvId, st: u32, len: u32) -> &[ValId] {
        &self.tiers[Self::tier_of(env)].frames_buf[st as usize..(st + len) as usize]
    }

    #[inline(always)]
    pub(crate) fn env_size(&self, env: VEnvId) -> usize {
        let VEnvNode(_, b, base, meta) = self.venv_node(env);
        if (meta & VENV_FRAME) != 0 {
            b as usize
        } else {
            (meta & 0xFFFF) as usize
                + if base == 0 {
                    0
                } else {
                    self.venv_node(base).1 as usize
                }
        }
    }

    #[inline(always)]
    pub(crate) fn venv_get(&self, env: VEnvId, mut idx: u32) -> Option<ValId> {
        let mut f_env = env;
        let mut nd = self.venv_node(env);
        if (nd.3 & VENV_FRAME) == 0 {
            let d = nd.3 & 0xFFFF;
            if idx < d {
                for _ in 0..idx {
                    nd = self.venv_node(nd.1);
                }
                return Some(nd.0);
            }
            (nd.2 != 0).then_some(())?;
            idx -= d;
            f_env = nd.2;
            nd = self.venv_node(f_env);
        }
        (idx < nd.1).then(|| self.frame_at(f_env, nd.0 + idx))
    }

    #[inline(always)]
    pub(crate) fn adv_venv(&self, cur: &mut VEnvId, at: &mut u32, bit: u32) -> Option<ValId> {
        loop {
            (*cur != EMPTY_VENV).then_some(())?;
            let VEnvNode(a, b, base, meta) = self.venv_node(*cur);
            if (meta & VENV_FRAME) != 0 {
                let off = bit - *at;
                return (off < b).then(|| self.frame_at(*cur, a + off));
            }
            let d = meta & 0xFFFF;
            if bit - *at >= d {
                (*cur, *at) = (base, *at + d);
            } else {
                let hit = bit == *at;
                (*cur, *at) = (b, *at + 1);
                if hit {
                    return Some(a);
                }
            }
        }
    }

    pub(crate) fn open_used_bytes(&self) -> usize {
        self.tiers[1].used_bytes() + self.locals.len() * 12
    }

    pub(crate) fn used_bytes(&self) -> usize {
        self.tiers[0].used_bytes()
            + self.tiers[1].used_bytes()
            + self.locals.len() * 12
            + self.nats.len() * 48
    }

    pub(crate) fn open_mark(&self) -> OpenPinMark {
        let o = &self.tiers[1];
        OpenPinMark {
            raws: o.raws.len(),
            spines: o.spines.len(),
            projs: o.projs.len(),
            venvs: o.venvs.len(),
            frames_buf: o.frames_buf.len(),
            locals: self.locals.len(),
        }
    }

    pub(crate) fn truncate_open(&mut self, m: OpenPinMark) {
        let o = &mut self.tiers[1];
        o.raws.truncate(m.raws);
        o.raws.shrink_to(m.raws.max(65_536));
        o.memos.truncate(m.raws);
        o.memos.fill(EMPTY_MEMO);
        o.memos.shrink_to(m.raws.max(65_536));
        o.rigid_fps.truncate(m.raws);
        o.rigid_fps.shrink_to(m.raws.max(65_536));
        o.spines.truncate(m.spines);
        o.spines.shrink_to(m.spines.max(131_072));
        o.projs.truncate(m.projs);
        o.projs.shrink_to(m.projs.max(4_096));
        o.venvs.truncate(m.venvs);
        o.venvs.shrink_to(m.venvs.max(32_768));
        o.frames_buf.truncate(m.frames_buf);
        o.frames_buf.shrink_to(m.frames_buf.max(65_536));
        self.locals.truncate(m.locals);
        self.locals.shrink_to(m.locals.max(16_384));
    }

    pub(crate) fn reset_open(&mut self) {
        self.tiers[1].clear_open();
        self.locals.clear();
        self.locals.shrink_to(16_384);
    }

    pub(crate) fn reset(&mut self) {
        let c = &mut self.tiers[0];
        c.raws.truncate(SENTINEL_VALS);
        c.memos.truncate(SENTINEL_VALS);
        c.memos.fill(EMPTY_MEMO);
        c.rigid_fps.truncate(SENTINEL_VALS);
        c.spines.clear();
        c.projs.clear();
        c.venvs.truncate(1);
        c.frames_buf.clear();
        self.reset_open();
        self.nats.clear();
    }

    #[inline(always)]
    pub(crate) fn raw(&self, v: ValId) -> ValRaw {
        self.tiers[Self::tier_of(v)].raws[(v & IDX_MASK) as usize]
    }

    pub(crate) fn template_size(&self, v: ValId, count: &mut usize) -> usize {
        if (v & OPEN_BIT) == 0 || *count > 256 {
            return *count;
        }
        *count += 1;
        match self.decode(v) {
            Val::Neu(head, st, len) => {
                if let Head::Proj(_, _, sv) = head {
                    self.template_size(sv, count);
                }
                for i in 0..len {
                    self.template_size(self.spine_at((st + i) as usize), count);
                }
            }
            Val::Pi(d, c) => {
                self.template_size(d, count);
                *count += self.env_size(c.env);
            }
            Val::Lam(_, c) => *count += self.env_size(c.env),
            _ => {}
        }
        *count
    }

    pub(crate) fn same_val(&self, a: ValId, b: ValId, fuel: &mut u32) -> bool {
        if a == b {
            return true;
        }
        let (ra, rb) = (self.raw(a), self.raw(b));
        if ((a ^ b) & OPEN_BIT) == 0 && ra == rb {
            return true;
        }
        if *fuel == 0 || (ra.0[0] & 7) != (rb.0[0] & 7) {
            return false;
        }
        if (ra.0[0] & 7) == VT_NEU {
            if (ra.0[0] as u32) != (rb.0[0] as u32) {
                return false;
            }
            if (ra.0[0] & 24) != 16
                && (ra.0[0] != rb.0[0]
                    || ((ra.0[0] & 24) == 8 && (ra.0[1] >> 32) != (rb.0[1] >> 32)))
            {
                return false;
            }
        }
        *fuel -= 1;
        match (self.decode(a), self.decode(b)) {
            (Val::Neu(ha, sa, la), Val::Neu(hb, sb, lb)) => {
                la == lb
                    && match (ha, hb) {
                        (Head::Local(ia), Head::Local(ib)) => ia == ib,
                        (Head::Const(ca, lsa), Head::Const(cb, lsb)) => (ca, lsa) == (cb, lsb),
                        (Head::Proj(ma, ia, xa), Head::Proj(mb, ib, xb)) => {
                            (ma, ia) == (mb, ib) && self.same_val(xa, xb, fuel)
                        }
                        _ => false,
                    }
                    && self
                        .spine(sa, la)
                        .iter()
                        .zip(self.spine(sb, lb))
                        .all(|(x, y)| self.same_val(*x, *y, fuel))
            }
            (Val::Pi(da, ca), Val::Pi(db, cb)) => {
                self.same_val(da, db, fuel)
                    && (ca.body, ca.typed, ca.sub) == (cb.body, cb.typed, cb.sub)
                    && self.same_env(ca.env, cb.env, fuel)
            }
            (Val::Lam(da, ca), Val::Lam(db, cb)) => {
                da == db
                    && (ca.body, ca.typed, ca.sub) == (cb.body, cb.typed, cb.sub)
                    && self.same_env(ca.env, cb.env, fuel)
            }
            _ => false,
        }
    }

    pub(crate) fn same_env(&self, mut a: VEnvId, mut b: VEnvId, fuel: &mut u32) -> bool {
        loop {
            if a == b {
                return true;
            }
            let VEnvNode(aa, ab, _, am) = self.venv_node(a);
            let VEnvNode(ba, bb, _, bm) = self.venv_node(b);
            if ((am | bm) & VENV_FRAME) == 0 && (am & 0xFFFF) != 0 && (bm & 0xFFFF) != 0 {
                if !self.same_val(aa, ba, fuel) {
                    return false;
                }
                (a, b) = (ab, bb);
            } else {
                let (sa, sb) = (self.env_size(a), self.env_size(b));
                return sa == sb
                    && (0..sa as u32).all(|i| {
                        matches!((self.venv_get(a, i), self.venv_get(b, i)), (Some(x), Some(y)) if self.same_val(x, y, fuel))
                    });
            }
        }
    }

    #[inline(always)]
    pub(crate) fn is_irred(&self, v: ValId) -> bool {
        let w0 = self.raw(v).0[0];
        (w0 & 7) != VT_NEU || ((w0 & 24) == 0 && self.locals[(w0 >> 32) as usize].2 == NONE)
    }

    #[inline(always)]
    pub(crate) fn bare_local_ty(&self, v: ValId) -> Option<ValId> {
        let w0 = self.raw(v).0[0];
        ((w0 & 31) == VT_NEU && ((w0 as u32) >> 5) == 0).then(|| self.locals[(w0 >> 32) as usize].1)
    }
}
