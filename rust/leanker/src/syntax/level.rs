// SPDX-License-Identifier: BSD-2-Clause

//! Hash-consed universe level algebra (`Zero`, `Succ`, `Max`, `IMax`, `Param`) (`Stratum 0`).
//!
//! # Architecture & Soundness Invariants
//! - [`LevelBank`] is a single-tier, `'static`, `Arc`-free permanent store (`0` = [`LEVEL_ZERO`],
//!   `1` = [`LEVEL_ONE`]) supporting `O(|delta|)` tombstone-free [`rewind_levels`] rollback.
//! - Parallel verification workers share `&LevelBank` immutably and allocate temporary substituted
//!   levels plus semantic `leq` memo entries inside a disjoint thread-local [`LevelScratch`].
//! - [`LevelRead`] and [`LevelMut`] unify permanent `&mut LevelBank` and worker
//!   `(&LevelBank, &mut LevelScratch)` operations behind one statically monomorphized function set.
//! - [`merge_level_scratch`] promotes worker-local levels `B..B+m` into [`LevelBank`] at identical
//!   contiguous indices with bit-identical 64-bit universe parameter masks.

use stria::{FlatMap, FlatSet, InternTable, hash_u64_pair};

use crate::syntax::name::NameId;

/// Identifier of an interned universe `Level` (`0` = [`LEVEL_ZERO`], `1` = [`LEVEL_ONE`]).
pub type LevelId = u32;
/// Universe `0` (`Prop`).
pub const LEVEL_ZERO: LevelId = 0;
/// Universe `1` (`Type 0`).
pub const LEVEL_ONE: LevelId = 1;
const OVERFLOW_PARAM_BIT: u64 = 1u64 << 63;

/// Structural view of an interned universe level node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelView {
    /// Universe `0` (`Prop`).
    Zero,
    /// `u + 1`.
    Succ(LevelId),
    /// `max(u, v)`.
    Max(LevelId, LevelId),
    /// Impredicative `imax(u, v)` (`0` when `v == 0`, `max(u, v)` otherwise).
    IMax(LevelId, LevelId),
    /// Named universe parameter `u`.
    Param(NameId),
}

impl LevelView {
    fn hash_key(self) -> u64 {
        let (k, w) = match self {
            Self::Zero => (0, 0),
            Self::Succ(u) => (1, u as u64),
            Self::Max(a, b) => (2, ((a as u64) << 32) | (b as u64)),
            Self::IMax(a, b) => (3, ((a as u64) << 32) | (b as u64)),
            Self::Param(p) => (4, p as u64),
        };
        hash_u64_pair(k, w)
    }
}

type LevelMeta = (LevelView, u64, bool);

#[derive(Clone, Debug)]
struct LevelVec {
    nodes: Vec<LevelMeta>,
    intern: InternTable,
    param_names: Vec<NameId>,
    param_bits: FlatMap<NameId, u64>,
}

impl LevelVec {
    fn with_cap(cap: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(cap),
            intern: InternTable::with_capacity(cap),
            param_names: Vec::new(),
            param_bits: FlatMap::new(),
        }
    }
    fn find(&self, h: u64, base: u32, view: LevelView) -> Option<LevelId> {
        self.intern
            .find_id(h, |id| self.nodes[(id - base) as usize].0 == view)
    }
    fn push(&mut self, h: u32, hash: u64, meta: LevelMeta) -> LevelId {
        let id = h + self.nodes.len() as u32;
        self.nodes.push(meta);
        self.intern
            .insert_unique(hash, id, |idx| self.nodes[(idx - h) as usize].0.hash_key());
        id
    }
    fn add_param(&mut self, p: NameId, used: usize) -> u64 {
        let bit = if used < 63 {
            1u64 << used
        } else {
            OVERFLOW_PARAM_BIT
        };
        self.param_names.push(p);
        self.param_bits.insert(p, bit);
        bit
    }
    fn clear(&mut self) {
        self.nodes.clear();
        self.intern.clear();
        self.param_names.clear();
        self.param_bits.clear();
    }
}

/// Prefix watermark of [`LevelBank`] for `O(|delta|)` [`rewind_levels`] rollback.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LevelMark(u32, u32);

impl LevelMark {
    /// Recorded permanent level count at checkpoint time.
    pub const fn nodes_len(self) -> u32 {
        self.0
    }
}

/// Permanent, `Arc`-free hash-consed universe level store pre-seeded with `0` and `1`.
#[derive(Clone, Debug)]
pub struct LevelBank(LevelVec, u64);

impl Default for LevelBank {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelBank {
    /// Creates a new [`LevelBank`] pre-seeded with [`LEVEL_ZERO`] and [`LEVEL_ONE`].
    pub fn new() -> Self {
        let mut bank = Self(LevelVec::with_cap(128), 0);
        assert_eq!(bank.intern_view(LevelView::Zero), LEVEL_ZERO);
        assert_eq!(bank.intern_view(LevelView::Succ(LEVEL_ZERO)), LEVEL_ONE);
        bank
    }

    /// Number of permanent interned universe levels.
    pub fn len(&self) -> usize {
        self.0.nodes.len()
    }

    /// Returns `true` only if no universe levels are present.
    pub fn is_empty(&self) -> bool {
        self.0.nodes.is_empty()
    }

    /// Captures the current watermark for [`rewind_levels`].
    pub fn mark(&self) -> LevelMark {
        LevelMark(self.0.nodes.len() as u32, self.0.param_names.len() as u32)
    }
}

/// Worker-local universe level overlay and semantic `leq` decision cache.
#[derive(Clone, Debug)]
pub struct LevelScratch {
    base_mark: LevelMark,
    base_epoch: u64,
    local: LevelVec,
    leq_cache: FlatMap<(LevelId, LevelId), bool>,
}

impl LevelScratch {
    /// Creates an empty worker overlay anchored to `base`.
    pub fn new(base: &LevelBank) -> Self {
        Self {
            base_mark: base.mark(),
            base_epoch: base.1,
            local: LevelVec::with_cap(0),
            leq_cache: FlatMap::new(),
        }
    }

    /// Returns `true` when no temporary overlay levels or parameter bits are allocated.
    pub fn is_empty(&self) -> bool {
        self.local.nodes.is_empty() && self.local.param_names.is_empty()
    }

    /// Approximate heap byte footprint of the worker overlay and `leq` memo table.
    pub fn allocated_bytes(&self) -> usize {
        let l = &self.local;
        l.nodes.capacity() * 24
            + l.param_names.capacity() * 4
            + l.intern.allocated_bytes()
            + l.param_bits.allocated_bytes()
            + self.leq_cache.allocated_bytes()
    }
}

/// Read-only universe level store ([`LevelBank`] or `(&LevelBank, &LevelScratch)`).
pub trait LevelRead {
    /// Projects `id` into `(view, param_mask, always_nonzero)`.
    fn node(&self, id: LevelId) -> (LevelView, u64, bool);
}

/// Mutable universe level store ([`LevelBank`] or `(&LevelBank, &mut LevelScratch)`).
pub trait LevelMut: LevelRead {
    /// Assigns or looks up the 64-bit parameter mask bit for `p`.
    fn bit_for_param(&mut self, p: NameId) -> u64;
    /// Interns `view` and returns its deduplicated [`LevelId`].
    fn intern_view(&mut self, view: LevelView) -> LevelId;
}

impl<T: LevelRead + ?Sized> LevelRead for &T {
    fn node(&self, id: LevelId) -> (LevelView, u64, bool) {
        (**self).node(id)
    }
}

impl<T: LevelRead + ?Sized> LevelRead for &mut T {
    fn node(&self, id: LevelId) -> (LevelView, u64, bool) {
        (**self).node(id)
    }
}

impl<T: LevelMut + ?Sized> LevelMut for &mut T {
    fn bit_for_param(&mut self, p: NameId) -> u64 {
        (**self).bit_for_param(p)
    }
    fn intern_view(&mut self, view: LevelView) -> LevelId {
        (**self).intern_view(view)
    }
}

fn compute_meta(store: &mut impl LevelMut, view: LevelView) -> LevelMeta {
    let (param_mask, always_nonzero) = match view {
        LevelView::Zero => (0, false),
        LevelView::Param(p) => (store.bit_for_param(p), false),
        LevelView::Succ(u) => (store.node(u).1, true),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            let ((_, ma, nza), (_, mb, nzb)) = (store.node(a), store.node(b));
            (ma | mb, nzb || (matches!(view, LevelView::Max(..)) && nza))
        }
    };
    (view, param_mask, always_nonzero)
}

impl LevelRead for LevelBank {
    fn node(&self, id: LevelId) -> LevelMeta {
        self.0.nodes[id as usize]
    }
}

impl LevelMut for LevelBank {
    fn bit_for_param(&mut self, p: NameId) -> u64 {
        self.0
            .param_bits
            .get(&p)
            .copied()
            .unwrap_or_else(|| self.0.add_param(p, self.0.param_names.len()))
    }
    fn intern_view(&mut self, view: LevelView) -> LevelId {
        let h = view.hash_key();
        if let Some(id) = self.0.find(h, 0, view) {
            return id;
        }
        let meta = compute_meta(self, view);
        self.0.push(0, h, meta)
    }
}

fn prepare_scratch(base: &LevelBank, sc: &mut LevelScratch) {
    if sc.is_empty() {
        if sc.base_epoch != base.1 {
            reset_level_scratch(sc, base);
        } else {
            sc.base_mark = base.mark();
        }
    }
    // SOUNDNESS: Reject dirty overlay anchored to an older permanent mark or epoch.
    assert!(
        sc.base_epoch == base.1 && sc.base_mark == base.mark(),
        "dirty LevelScratch"
    );
}

impl LevelRead for (&LevelBank, &LevelScratch) {
    fn node(&self, id: LevelId) -> LevelMeta {
        // SOUNDNESS: Prevent stale overlay IDs from shadowing newly interned permanent levels.
        assert_eq!(self.0.1, self.1.base_epoch);
        if self.1.is_empty() {
            return self.0.0.nodes[id as usize];
        }
        assert_eq!(self.0.mark(), self.1.base_mark);
        let bl = self.1.base_mark.0;
        if id < bl {
            self.0.0.nodes[id as usize]
        } else {
            self.1.local.nodes[(id - bl) as usize]
        }
    }
}

impl LevelRead for (&LevelBank, &mut LevelScratch) {
    fn node(&self, id: LevelId) -> (LevelView, u64, bool) {
        (self.0, &*self.1).node(id)
    }
}

impl LevelMut for (&LevelBank, &mut LevelScratch) {
    fn bit_for_param(&mut self, p: NameId) -> u64 {
        prepare_scratch(self.0, self.1);
        let (b, l) = (&self.0.0, &mut self.1.local);
        b.param_bits
            .get(&p)
            .or_else(|| l.param_bits.get(&p))
            .copied()
            .unwrap_or_else(|| l.add_param(p, b.param_names.len() + l.param_names.len()))
    }
    fn intern_view(&mut self, view: LevelView) -> LevelId {
        prepare_scratch(self.0, self.1);
        let (h, bl) = (view.hash_key(), self.1.base_mark.0);
        if let Some(id) = self
            .0
            .0
            .find(h, 0, view)
            .or_else(|| self.1.local.find(h, bl, view))
        {
            return id;
        }
        let meta = compute_meta(self, view);
        self.1.local.push(bl, h, meta)
    }
}

fn concrete_val(store: &impl LevelRead, mut id: LevelId) -> Option<u32> {
    let mut k = 0u32;
    while let LevelView::Succ(u) = store.node(id).0 {
        (k, id) = (k + 1, u);
    }
    (store.node(id).0 == LevelView::Zero).then_some(k)
}

/// Projects `id` from `store` into [`LevelView`].
pub fn level_view(store: &impl LevelRead, id: LevelId) -> LevelView {
    store.node(id).0
}
/// Returns `true` if `id` in `store` mentions any universe parameter.
pub fn level_has_param(store: &impl LevelRead, id: LevelId) -> bool {
    store.node(id).1 != 0
}
/// Exact 64-bit universe parameter bitmask for `id` in `store`.
pub fn level_param_mask(store: &impl LevelRead, id: LevelId) -> u64 {
    store.node(id).1
}
/// Returns `true` iff `id` in `store` evaluates to `>= 1` under all parameter assignments.
pub fn level_is_always_nonzero(store: &impl LevelRead, id: LevelId) -> bool {
    store.node(id).2
}

/// Bitmask of declared universe parameters in `allowed` (excluding bit 63 overflow sentinel).
pub fn allowed_level_param_mask(bank: &LevelBank, allowed: &[NameId]) -> u64 {
    allowed.iter().fold(0u64, |m, p| {
        m | (bank.0.param_bits.get(p).copied().unwrap_or(0) & !OVERFLOW_PARAM_BIT)
    })
}

/// Verifies that every universe parameter referenced inside `id` appears in `allowed`.
pub fn check_level_params(bank: &LevelBank, id: LevelId, allowed: &[NameId]) -> bool {
    let m = bank.node(id).1;
    if m == 0 {
        return true;
    }
    if (m & OVERFLOW_PARAM_BIT) == 0 {
        return (m & !allowed_level_param_mask(bank, allowed)) == 0;
    }
    let (mut stk, mut seen) = (vec![id], FlatSet::new());
    while let Some(cur) = stk.pop() {
        let (v, cm, _) = bank.node(cur);
        if cm == 0 || !seen.insert(cur) {
            continue;
        }
        match v {
            LevelView::Zero => {}
            LevelView::Param(p) if !allowed.contains(&p) => return false,
            LevelView::Param(_) => {}
            LevelView::Succ(u) => stk.push(u),
            LevelView::Max(a, b) | LevelView::IMax(a, b) => stk.extend([a, b]),
        }
    }
    true
}

/// Interns `succ(u)` into `store`.
pub fn intern_level_succ(store: &mut impl LevelMut, u: LevelId) -> LevelId {
    store.intern_view(LevelView::Succ(u))
}
/// Interns universe parameter `name` into `store`.
pub fn intern_level_param(store: &mut impl LevelMut, name: NameId) -> LevelId {
    store.intern_view(LevelView::Param(name))
}
/// Interns algebraically simplified `max(a, b)` into `store`.
pub fn intern_level_max(store: &mut impl LevelMut, a: LevelId, b: LevelId) -> LevelId {
    if a == b || b == LEVEL_ZERO {
        return a;
    }
    if a == LEVEL_ZERO {
        return b;
    }
    if let (Some(ka), Some(kb)) = (concrete_val(store, a), concrete_val(store, b)) {
        return if ka >= kb { a } else { b };
    }
    store.intern_view(LevelView::Max(a, b))
}
/// Interns algebraically simplified `imax(a, b)` into `store`.
pub fn intern_level_imax(store: &mut impl LevelMut, a: LevelId, b: LevelId) -> LevelId {
    if b == LEVEL_ZERO {
        LEVEL_ZERO
    } else if a == LEVEL_ZERO || a == b {
        b
    } else if store.node(b).2 {
        intern_level_max(store, a, b)
    } else {
        store.intern_view(LevelView::IMax(a, b))
    }
}

/// Substitutes `params[i] := args[i]` inside `id` within `store`.
pub fn subst_level(
    store: &mut impl LevelMut,
    id: LevelId,
    params: &[NameId],
    args: &[LevelId],
) -> LevelId {
    assert_eq!(params.len(), args.len(), "subst_level arity mismatch");
    let (v, m, _) = store.node(id);
    if m == 0 || params.is_empty() {
        return id;
    }
    if let LevelView::Param(p) = v {
        return params.iter().position(|&x| x == p).map_or(id, |i| args[i]);
    }
    subst_rec(store, id, params, args, &mut ([(0, 0); 16], 0, None))
}

type SubstMemo = (
    [(LevelId, LevelId); 16],
    usize,
    Option<FlatMap<LevelId, LevelId>>,
);

fn subst_rec(
    store: &mut impl LevelMut,
    id: LevelId,
    params: &[NameId],
    args: &[LevelId],
    memo: &mut SubstMemo,
) -> LevelId {
    let (v, m, _) = store.node(id);
    if m == 0 {
        return id;
    }
    if let Some(&(_, r)) = memo.0[..memo.1].iter().find(|&&(k, _)| k == id) {
        return r;
    }
    if let Some(&c) = memo.2.as_ref().and_then(|map| map.get(&id)) {
        return c;
    }
    let res = match v {
        LevelView::Zero => LEVEL_ZERO,
        LevelView::Param(p) => params.iter().position(|&x| x == p).map_or(id, |i| args[i]),
        LevelView::Succ(u) => {
            let su = subst_rec(store, u, params, args, memo);
            if su == u {
                id
            } else {
                intern_level_succ(store, su)
            }
        }
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            let (sa, sb) = (
                subst_rec(store, a, params, args, memo),
                subst_rec(store, b, params, args, memo),
            );
            if matches!(v, LevelView::Max(..)) {
                intern_level_max(store, sa, sb)
            } else {
                intern_level_imax(store, sa, sb)
            }
        }
    };
    if memo.1 < 16 {
        (memo.0[memo.1], memo.1) = ((id, res), memo.1 + 1);
    } else {
        memo.2.get_or_insert_with(FlatMap::new).insert(id, res);
    }
    res
}

/// Rewinds [`LevelBank`] back to `mark` in `O(|delta|)` without tombstones.
pub fn rewind_levels(bank: &mut LevelBank, mark: LevelMark) {
    let target_nodes = (mark.0 as usize).max(2);
    if target_nodes < bank.0.nodes.len() || (mark.1 as usize) < bank.0.param_names.len() {
        bank.1 += 1;
    }
    let v = &mut bank.0;
    for id in (target_nodes..v.nodes.len()).rev() {
        let _ = v.intern.remove_id(v.nodes[id].0.hash_key(), id as u32);
    }
    v.nodes.truncate(target_nodes);
    for p in v
        .param_names
        .drain((mark.1 as usize).min(v.param_names.len())..)
    {
        let _ = v.param_bits.remove(&p);
    }
}

/// Resets `scratch` and anchors it to `base`.
pub fn reset_level_scratch(scratch: &mut LevelScratch, base: &LevelBank) {
    (scratch.base_mark, scratch.base_epoch) = (base.mark(), base.1);
    scratch.local.clear();
    scratch.leq_cache.clear();
}

/// Synchronizes `scratch` with `base`, returning `true` if stale overlay or `leq` entries were purged.
pub fn sync_level_scratch_base(base: &LevelBank, scratch: &mut LevelScratch) -> bool {
    let bm = base.mark();
    if scratch.base_epoch == base.1 && scratch.base_mark == bm {
        false
    } else if scratch.base_epoch == base.1 && scratch.is_empty() {
        scratch.base_mark = bm;
        false
    } else {
        reset_level_scratch(scratch, base);
        true
    }
}

/// Promotes all overlay levels in `scratch` into permanent [`LevelBank`] at identical [`LevelId`]s.
pub fn merge_level_scratch(bank: &mut LevelBank, scratch: &mut LevelScratch) {
    prepare_scratch(bank, scratch);
    if scratch.is_empty() {
        return;
    }
    for p in scratch.local.param_names.drain(..) {
        let bit = scratch.local.param_bits.remove(&p).expect("param bit");
        bank.0.param_names.push(p);
        bank.0.param_bits.insert(p, bit);
    }
    let start = bank.0.nodes.len();
    let v = &mut bank.0;
    v.nodes.append(&mut scratch.local.nodes);
    for id in start..v.nodes.len() {
        let h = v.nodes[id].0.hash_key();
        v.intern
            .insert_unique(h, id as u32, |idx| v.nodes[idx as usize].0.hash_key());
    }
    scratch.local.clear();
    scratch.base_mark = bank.mark();
}

/// Returns `true` iff `id` is semantically equivalent to `0` (`Prop`) across all assignments.
pub fn level_is_zero(base: &LevelBank, scratch: &mut LevelScratch, id: LevelId) -> bool {
    id == LEVEL_ZERO || level_leq(base, scratch, id, LEVEL_ZERO)
}

/// Exact semantic universe inequality `u <= v` across `(base, scratch)`.
pub fn level_leq(base: &LevelBank, scratch: &mut LevelScratch, u: LevelId, v: LevelId) -> bool {
    prepare_scratch(base, scratch);
    if u == v || u == LEVEL_ZERO {
        return true;
    }
    if let Some(&c) = scratch.leq_cache.get(&(u, v)) {
        return c;
    }
    let mut seen = FlatSet::new();
    let p_opt = find_param(&(base, &*scratch), u, true, &mut seen)
        .or_else(|| find_param(&(base, &*scratch), v, true, &mut seen));
    let res = if let Some(p) = p_opt {
        let u0 = subst_level(&mut (base, &mut *scratch), u, &[p], &[LEVEL_ZERO]);
        let v0 = subst_level(&mut (base, &mut *scratch), v, &[p], &[LEVEL_ZERO]);
        level_leq(base, scratch, u0, v0) && {
            let pm = intern_level_param(&mut (base, &mut *scratch), p);
            let sp = intern_level_succ(&mut (base, &mut *scratch), pm);
            let u1 = subst_level(&mut (base, &mut *scratch), u, &[p], &[sp]);
            let v1 = subst_level(&mut (base, &mut *scratch), v, &[p], &[sp]);
            level_leq(base, scratch, u1, v1)
        }
    } else {
        let (mut lhs, mut rhs, ro) = (Vec::new(), Vec::new(), (base, &*scratch));
        collect_max(&ro, u, 0, &mut FlatSet::new(), &mut lhs);
        collect_max(&ro, v, 0, &mut FlatSet::new(), &mut rhs);
        lhs.iter().all(|&(la, lk)| {
            rhs.iter()
                .any(|&(ra, rk)| lk <= rk && (la.is_none() || la == ra))
        })
    };
    if scratch.leq_cache.len() > 8192 {
        scratch.leq_cache.clear();
    }
    scratch.leq_cache.insert((u, v), res);
    res
}

/// Exact semantic universe equality `u == v` across `(base, scratch)`.
pub fn level_eq(base: &LevelBank, scratch: &mut LevelScratch, u: LevelId, v: LevelId) -> bool {
    u == v || (level_leq(base, scratch, u, v) && level_leq(base, scratch, v, u))
}

fn find_param(
    store: &impl LevelRead,
    id: LevelId,
    imax_only: bool,
    seen: &mut FlatSet<LevelId>,
) -> Option<NameId> {
    let (v, m, _) = store.node(id);
    if m == 0 || !seen.insert(id) {
        return None;
    }
    match v {
        LevelView::Zero => None,
        LevelView::Param(p) => (!imax_only).then_some(p),
        LevelView::Succ(u) => find_param(store, u, imax_only, seen),
        LevelView::Max(a, b) => {
            find_param(store, a, imax_only, seen).or_else(|| find_param(store, b, imax_only, seen))
        }
        LevelView::IMax(a, b) if imax_only => (!store.node(b).2)
            .then(|| find_param(store, b, false, &mut FlatSet::new()))
            .flatten()
            .or_else(|| find_param(store, a, true, seen))
            .or_else(|| find_param(store, b, true, seen)),
        LevelView::IMax(_, b) => find_param(store, b, false, seen),
    }
}

fn collect_max(
    store: &impl LevelRead,
    id: LevelId,
    add: u32,
    vis: &mut FlatSet<(LevelId, u32)>,
    out: &mut Vec<(Option<NameId>, u32)>,
) {
    if !vis.insert((id, add)) {
        return;
    }
    let push = |out: &mut Vec<(Option<NameId>, u32)>, atom: Option<NameId>, k: u32| match out
        .iter_mut()
        .find(|(a, _)| *a == atom)
    {
        Some(s) => s.1 = s.1.max(k),
        None => out.push((atom, k)),
    };
    let (v, _, _) = store.node(id);
    match v {
        LevelView::Zero => push(out, None, add),
        LevelView::Param(p) => push(out, Some(p), add),
        LevelView::Succ(u) => collect_max(store, u, add + 1, vis, out),
        LevelView::Max(a, b) | LevelView::IMax(a, b) => {
            if matches!(v, LevelView::Max(..)) || store.node(b).2 {
                collect_max(store, a, add, vis, out);
                collect_max(store, b, add, vis, out);
            } else {
                push(out, None, add);
            }
        }
    }
}
