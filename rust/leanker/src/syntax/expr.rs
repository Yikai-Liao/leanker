// SPDX-License-Identifier: BSD-2-Clause

//! Pure 16-byte hash-consed Lean 4 syntax DAG (`ExprBank`) with O(1) read-only `Arc` forks.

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
use stria::{FlatMap, InternTable, hash_u64_pair};

use crate::syntax::{LevelId, NameId, NatLit};

/// Identifier of an expression node in [`ExprBank`].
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

/// Canonical Lean 4 expression constructor stored in [`ExprBank`].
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
pub(super) const MAX_PACKED_RANGE: u32 = 0x00FF_FFFF;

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
    pub(super) fn pack(tag: u8, flags: u8, range: u32, w1: u32, w2: u32, w3: u32) -> Self {
        let w0 = (tag as u32) | (((flags & 0xF) as u32) << 4) | (range.min(MAX_PACKED_RANGE) << 8);
        Self { w0, w1, w2, w3 }
    }
    pub(super) fn tag(self) -> u8 {
        (self.w0 & 0xF) as u8
    }
    pub(super) fn flags(self) -> u8 {
        ((self.w0 >> 4) & 0xF) as u8
    }
    fn packed_range(self) -> u32 {
        self.w0 >> 8
    }
    #[inline(always)]
    pub(crate) fn has_open_slot_tag(tag: u8) -> bool {
        matches!(tag, TAG_APP | TAG_PI | TAG_LAM)
    }
    pub(super) fn same_non_const(self, o: Self) -> bool {
        self.tag() == o.tag()
            && self.w1 == o.w1
            && self.w2 == o.w2
            && (Self::has_open_slot_tag(self.tag()) || self.w3 == o.w3)
    }
    pub(super) fn hash_non_const(self) -> u64 {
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
    pub(super) fn hash_const(name: NameId, us: &[LevelId]) -> u64 {
        us.iter()
            .fold(hash_u64_pair(TAG_CONST as u64, name as u64), |a, &u| {
                hash_u64_pair(a, u as u64)
            })
    }
    pub(super) fn const_levels(self, llists: &[LevelId], ll_off: u32) -> &[LevelId] {
        if self.w3 == 0 {
            &[]
        } else {
            let st = (self.w2 - ll_off) as usize;
            &llists[st..st + self.w3 as usize]
        }
    }
    pub(super) fn hash_in(self, llists: &[LevelId], ll_off: u32) -> u64 {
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
pub(super) struct ExprStore {
    pub(super) entries: Vec<ExprEntry>,
    pub(super) masks: Vec<u64>,
    pub(super) llists: Vec<LevelId>,
    pub(super) intern: InternTable,
    pub(super) nats: Vec<NatLit>,
    pub(super) nat_intern: FlatMap<NatLit, u32>,
    pub(super) strings: Vec<String>,
    pub(super) str_intern: FlatMap<String, u32>,
    pub(super) overflow_bvar: FlatMap<ExprId, u32>,
    pub(super) next_open_app: u32,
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
pub struct ExprBank {
    pub(super) base: Option<Arc<ExprStore>>,
    pub(super) base_len: u32,
    pub(super) local: ExprStore,
    pub(super) bulk_import: bool,
    pub(super) bvar_lut: [u32; 64],
}

impl Default for ExprBank {
    fn default() -> Self {
        Self::new()
    }
}

impl ExprBank {
    /// Creates an empty [`ExprBank`] with default capacity.
    pub fn new() -> Self {
        Self::with_node_capacity(1024)
    }

    /// Creates an empty [`ExprBank`] pre-sized for `cap` expression nodes.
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

    pub(crate) fn placeholder() -> Self {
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
    pub(super) fn entry_range(&self, id: ExprId, ent: ExprEntry) -> u32 {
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
    #[inline(always)]
    pub(super) fn base_store(&self) -> Option<&ExprStore> {
        self.base.as_deref()
    }
}
