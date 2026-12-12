// SPDX-License-Identifier: BSD-2-Clause

//! Hash-consed universe level algebra (`Zero`, `Succ`, `Max`, `IMax`, `Param`) with 64-bit param masks.

use std::sync::Arc;
use stria::{
    EpochCache, FlatMap, FlatSet, IdTable, InternTable, WordMap, hash_u32_pair_slices,
    hash_u64_pair, mix64,
};

/// Identifier of an interned hierarchical `Name` (`0` = anonymous).
pub type NameId = u32;
/// Identifier of an interned universe `Level` (`0` = `LevelData::Zero`).
pub type LevelId = u32;

const OVERFLOW_PARAM_BIT: u64 = 1u64 << 63;

/// Canonical universe level node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelData {
    /// Universe `0` (`Prop`).
    Zero,
    /// `u + 1`.
    Succ(LevelId),
    /// `max(u, v)`.
    Max(LevelId, LevelId),
    /// Impredicative `imax(u, v)`.
    IMax(LevelId, LevelId),
    /// Universe parameter `u`.
    Param(NameId),
}

#[derive(Clone, Copy, Debug)]
struct LevelMeta {
    data: LevelData,
    param_mask: u64,
    always_nonzero: bool,
}

impl LevelData {
    fn hash_key(self) -> u64 {
        match self {
            Self::Zero => hash_u64_pair(0, 0),
            Self::Succ(u) => hash_u64_pair(1, u as u64),
            Self::Max(a, b) => hash_u64_pair(2, ((a as u64) << 32) | (b as u64)),
            Self::IMax(a, b) => hash_u64_pair(3, ((a as u64) << 32) | (b as u64)),
            Self::Param(p) => hash_u64_pair(4, p as u64),
        }
    }
}

#[derive(Clone, Debug)]
struct LevelBase {
    nodes: Vec<LevelMeta>,
    intern: InternTable,
    param_bits: FlatMap<NameId, u64>,
}

/// Arena-backed universe level table with exact semantic `leq` / `eq` decision.
#[derive(Clone, Debug)]
pub struct LevelArena {
    base: Option<Arc<LevelBase>>,
    base_len: u32,
    nodes: Vec<LevelMeta>,
    intern: InternTable,
    param_bits: FlatMap<NameId, u64>,
    leq_cache: FlatMap<(LevelId, LevelId), bool>,
}

impl Default for LevelArena {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelArena {
    /// Constant `LevelId` for `0` (`Prop`).
    pub const ZERO: LevelId = 0;
    /// Constant `LevelId` for `1` (`Type 0`).
    pub const ONE: LevelId = 1;

    /// Creates a new [`LevelArena`] pre-seeded with `0` and `1`.
    pub fn new() -> Self {
        let mut arena = Self {
            nodes: Vec::with_capacity(128),
            intern: InternTable::with_capacity(128),
            ..Self::empty_placeholder()
        };
        assert_eq!(arena.intern_raw(LevelData::Zero), Self::ZERO);
        assert_eq!(arena.intern_raw(LevelData::Succ(Self::ZERO)), Self::ONE);
        arena
    }

    /// Creates an empty arena placeholder.
    pub(crate) fn empty_placeholder() -> Self {
        Self {
            base: None,
            base_len: 0,
            nodes: Vec::new(),
            intern: InternTable::new(),
            param_bits: FlatMap::new(),
            leq_cache: FlatMap::new(),
        }
    }

    /// Seals current levels into an immutable `Arc` base so parallel workers fork in O(1).
    pub fn seal_shared(&mut self) {
        if self.base.is_some() && self.nodes.is_empty() {
            return;
        }
        let base = if let Some(prev) = self.base.take() {
            let mut b = Arc::unwrap_or_clone(prev);
            let start = b.nodes.len();
            b.nodes.append(&mut self.nodes);
            for id in start..b.nodes.len() {
                let h = b.nodes[id].data.hash_key();
                b.intern
                    .insert_unique(h, id as u32, |idx| b.nodes[idx as usize].data.hash_key());
            }
            for (&name, &bit) in self.param_bits.iter() {
                b.param_bits.insert(name, bit);
            }
            self.intern.clear();
            self.param_bits.clear();
            b
        } else {
            LevelBase {
                nodes: std::mem::take(&mut self.nodes),
                intern: std::mem::take(&mut self.intern),
                param_bits: std::mem::take(&mut self.param_bits),
            }
        };
        self.base_len = base.nodes.len() as u32;
        self.base = Some(Arc::new(base));
    }

    /// Total number of unique interned universe levels.
    pub fn len(&self) -> usize {
        self.base_len as usize + self.nodes.len()
    }

    /// Returns `true` if no universe levels are interned.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the number of shared levels.
    pub(crate) fn base_len(&self) -> u32 {
        self.base_len
    }

    /// Returns whether the overlay contains no levels.
    pub(crate) fn overlay_is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub(crate) fn overlay_bytes(&self) -> usize {
        self.nodes.capacity() * 24 + self.intern.allocated_bytes()
    }

    /// Clears the overlay when a shared base exists.
    pub(crate) fn reset_overlay(&mut self) {
        if self.base.is_some() {
            self.nodes.clear();
            self.intern.clear();
            self.param_bits.clear();
            self.leq_cache.clear();
        }
    }

    /// Forks a zero-copy worker overlay in O(1) when [`Self::seal_shared`] has been called.
    pub fn fork(&self) -> Self {
        if self.base.is_some() && self.nodes.is_empty() {
            Self {
                base: self.base.clone(),
                base_len: self.base_len,
                ..Self::empty_placeholder()
            }
        } else {
            self.clone()
        }
    }

    #[inline(always)]
    fn meta(&self, id: LevelId) -> LevelMeta {
        if id < self.base_len {
            self.base.as_ref().expect("level base").nodes[id as usize]
        } else {
            self.nodes[(id - self.base_len) as usize]
        }
    }

    fn bit_for_param(&mut self, p: NameId) -> u64 {
        if let Some(ref b) = self.base
            && let Some(&bit) = b.param_bits.get(&p)
        {
            return bit;
        }
        if let Some(&bit) = self.param_bits.get(&p) {
            return bit;
        }
        let used = self.base.as_ref().map_or(0, |b| b.param_bits.len()) + self.param_bits.len();
        let bit = if used < 63 {
            1u64 << used
        } else {
            OVERFLOW_PARAM_BIT
        };
        self.param_bits.insert(p, bit);
        bit
    }

    fn intern_raw(&mut self, data: LevelData) -> LevelId {
        let h = data.hash_key();
        if let Some(ref b) = self.base
            && let Some(id) = b.intern.find_id(h, |id| b.nodes[id as usize].data == data)
        {
            return id;
        }
        let (param_mask, always_nonzero) = match data {
            LevelData::Zero => (0, false),
            LevelData::Param(p) => (self.bit_for_param(p), false),
            LevelData::Succ(u) => (self.meta(u).param_mask, true),
            LevelData::Max(a, b) => {
                let (ma, mb) = (self.meta(a), self.meta(b));
                (
                    ma.param_mask | mb.param_mask,
                    ma.always_nonzero || mb.always_nonzero,
                )
            }
            LevelData::IMax(a, b) => {
                let (ma, mb) = (self.meta(a), self.meta(b));
                (ma.param_mask | mb.param_mask, mb.always_nonzero)
            }
        };
        let bl = self.base_len;
        self.intern.intern_in(
            &mut self.nodes,
            h,
            |bank, id| bank[(id - bl) as usize].data == data,
            |bank| {
                let id = bl + bank.len() as u32;
                bank.push(LevelMeta {
                    data,
                    param_mask,
                    always_nonzero,
                });
                id
            },
            |bank, id| bank[(id - bl) as usize].data.hash_key(),
        )
    }

    /// Retrieves the [`LevelData`] of `id`.
    #[inline(always)]
    pub fn get(&self, id: LevelId) -> LevelData {
        self.meta(id).data
    }

    /// Returns `true` if `id` mentions any universe parameter.
    #[inline(always)]
    pub fn has_param(&self, id: LevelId) -> bool {
        self.meta(id).param_mask != 0
    }

    /// Exact 64-bit universe-parameter bitmask for `id` (bit 63 = overflow `>= 63` params).
    #[inline(always)]
    pub fn param_mask(&self, id: LevelId) -> u64 {
        self.meta(id).param_mask
    }

    /// Bitmask of declared universe parameters in `allowed` (excluding bit 63 overflow sentinel).
    pub fn allowed_param_mask(&self, allowed: &[NameId]) -> u64 {
        let mut mask = 0u64;
        for &p in allowed {
            let b = self
                .base
                .as_ref()
                .and_then(|x| x.param_bits.get(&p).copied())
                .or_else(|| self.param_bits.get(&p).copied())
                .unwrap_or(0);
            mask |= b & !OVERFLOW_PARAM_BIT;
        }
        mask
    }

    /// Returns `true` iff `id` evaluates to `>= 1` under EVERY assignment of parameters.
    #[inline(always)]
    pub fn is_always_nonzero(&self, id: LevelId) -> bool {
        self.meta(id).always_nonzero
    }

    /// Constructs `succ(u)`.
    pub fn mk_succ(&mut self, u: LevelId) -> LevelId {
        self.intern_raw(LevelData::Succ(u))
    }

    /// Constructs `param(name)`.
    pub fn mk_param(&mut self, name: NameId) -> LevelId {
        self.intern_raw(LevelData::Param(name))
    }

    /// Constructs simplified `max(a, b)`.
    pub fn mk_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if a == b || b == Self::ZERO {
            return a;
        }
        if a == Self::ZERO {
            return b;
        }
        if let (Some(ka), Some(kb)) = (self.concrete_val(a), self.concrete_val(b)) {
            return if ka >= kb { a } else { b };
        }
        self.intern_raw(LevelData::Max(a, b))
    }

    /// Constructs simplified `imax(a, b)`.
    pub fn mk_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if b == Self::ZERO {
            return Self::ZERO;
        }
        if a == Self::ZERO || a == b {
            return b;
        }
        if self.is_always_nonzero(b) {
            return self.mk_max(a, b);
        }
        self.intern_raw(LevelData::IMax(a, b))
    }

    fn concrete_val(&self, mut id: LevelId) -> Option<u32> {
        let mut k = 0u32;
        loop {
            match self.get(id) {
                LevelData::Zero => return Some(k),
                LevelData::Succ(u) => {
                    k += 1;
                    id = u;
                }
                _ => return None,
            }
        }
    }

    /// Checks that every parameter referenced in `id` appears in `allowed`.
    pub fn check_params(&self, id: LevelId, allowed: &[NameId]) -> bool {
        let m = self.param_mask(id);
        if m == 0 {
            return true;
        }
        if (m & OVERFLOW_PARAM_BIT) == 0 {
            return (m & !self.allowed_param_mask(allowed)) == 0;
        }
        self.check_params_rec(id, allowed, &mut FlatSet::new())
    }

    fn check_params_rec(
        &self,
        id: LevelId,
        allowed: &[NameId],
        seen: &mut FlatSet<LevelId>,
    ) -> bool {
        if !self.has_param(id) || !seen.insert(id) {
            return true;
        }
        match self.get(id) {
            LevelData::Zero => true,
            LevelData::Param(p) => allowed.contains(&p),
            LevelData::Succ(u) => self.check_params_rec(u, allowed, seen),
            LevelData::Max(a, b) | LevelData::IMax(a, b) => {
                self.check_params_rec(a, allowed, seen) && self.check_params_rec(b, allowed, seen)
            }
        }
    }

    /// Substitutes `params[i] := args[i]` inside `id` in O(|DAG|) with memoization.
    #[inline]
    pub fn subst(&mut self, id: LevelId, params: &[NameId], args: &[LevelId]) -> LevelId {
        if !self.has_param(id) || params.is_empty() {
            return id;
        }
        match self.get(id) {
            LevelData::Param(p) => {
                return params.iter().position(|&x| x == p).map_or(id, |i| args[i]);
            }
            LevelData::Succ(u) => {
                if let LevelData::Param(p) = self.get(u) {
                    return params.iter().position(|&x| x == p).map_or(id, |i| {
                        let su = args[i];
                        if su == u { id } else { self.mk_succ(su) }
                    });
                }
            }
            _ => {}
        }
        let (mut inl, mut ilen, mut heap) = ([(0u32, 0u32); 16], 0usize, None);
        self.subst_rec(id, params, args, &mut inl, &mut ilen, &mut heap)
    }

    fn subst_rec(
        &mut self,
        id: LevelId,
        params: &[NameId],
        args: &[LevelId],
        inl: &mut [(LevelId, LevelId); 16],
        ilen: &mut usize,
        heap: &mut Option<FlatMap<LevelId, LevelId>>,
    ) -> LevelId {
        if !self.has_param(id) {
            return id;
        }
        for &(k, v) in &inl[..*ilen] {
            if k == id {
                return v;
            }
        }
        if let Some(m) = heap.as_ref()
            && let Some(&c) = m.get(&id)
        {
            return c;
        }
        let res = match self.get(id) {
            LevelData::Zero => Self::ZERO,
            LevelData::Param(p) => params.iter().position(|&x| x == p).map_or(id, |i| args[i]),
            LevelData::Succ(u) => {
                let su = self.subst_rec(u, params, args, inl, ilen, heap);
                if su == u { id } else { self.mk_succ(su) }
            }
            data @ (LevelData::Max(a, b) | LevelData::IMax(a, b)) => {
                let (sa, sb) = (
                    self.subst_rec(a, params, args, inl, ilen, heap),
                    self.subst_rec(b, params, args, inl, ilen, heap),
                );
                if matches!(data, LevelData::Max(..)) {
                    self.mk_max(sa, sb)
                } else {
                    self.mk_imax(sa, sb)
                }
            }
        };
        if *ilen < 16 {
            inl[*ilen] = (id, res);
            *ilen += 1;
        } else {
            heap.get_or_insert_with(FlatMap::new).insert(id, res);
        }
        res
    }

    /// Returns `true` iff `id` is semantically equivalent to `0` (`Prop`).
    pub fn is_zero(&mut self, id: LevelId) -> bool {
        id == Self::ZERO || self.leq(id, Self::ZERO)
    }

    /// Exact semantic universe inequality `u <= v`.
    pub fn leq(&mut self, u: LevelId, v: LevelId) -> bool {
        if u == v || u == Self::ZERO {
            return true;
        }
        if let Some(&c) = self.leq_cache.get(&(u, v)) {
            return c;
        }
        let mut seen = FlatSet::new();
        let res = if let Some(p) = self
            .imax_param(u, &mut seen)
            .or_else(|| self.imax_param(v, &mut seen))
        {
            let (u0, v0) = (
                self.subst(u, &[p], &[Self::ZERO]),
                self.subst(v, &[p], &[Self::ZERO]),
            );
            if !self.leq(u0, v0) {
                false
            } else {
                let pm = self.mk_param(p);
                let sp = self.mk_succ(pm);
                let (u1, v1) = (self.subst(u, &[p], &[sp]), self.subst(v, &[p], &[sp]));
                self.leq(u1, v1)
            }
        } else {
            let (mut lhs, mut rhs) = (Vec::new(), Vec::new());
            self.collect_max(u, 0, &mut FlatSet::new(), &mut lhs);
            self.collect_max(v, 0, &mut FlatSet::new(), &mut rhs);
            lhs.iter().all(|&(la, lk)| {
                rhs.iter()
                    .any(|&(ra, rk)| lk <= rk && (la.is_none() || la == ra))
            })
        };
        if self.leq_cache.len() > 8192 {
            self.leq_cache.clear();
        }
        self.leq_cache.insert((u, v), res);
        res
    }

    /// Exact semantic universe equality `u == v`.
    pub fn eq_level(&mut self, u: LevelId, v: LevelId) -> bool {
        u == v || (self.leq(u, v) && self.leq(v, u))
    }

    fn imax_param(&self, id: LevelId, seen: &mut FlatSet<LevelId>) -> Option<NameId> {
        if !self.has_param(id) || !seen.insert(id) {
            return None;
        }
        match self.get(id) {
            LevelData::Zero | LevelData::Param(_) => None,
            LevelData::Succ(u) => self.imax_param(u, seen),
            LevelData::Max(a, b) => self
                .imax_param(a, seen)
                .or_else(|| self.imax_param(b, seen)),
            LevelData::IMax(a, b) => (!self.is_always_nonzero(b))
                .then(|| self.first_param(b, &mut FlatSet::new()))
                .flatten()
                .or_else(|| self.imax_param(a, seen))
                .or_else(|| self.imax_param(b, seen)),
        }
    }

    fn first_param(&self, id: LevelId, seen: &mut FlatSet<LevelId>) -> Option<NameId> {
        if !self.has_param(id) || !seen.insert(id) {
            return None;
        }
        match self.get(id) {
            LevelData::Zero => None,
            LevelData::Param(p) => Some(p),
            LevelData::Succ(u) => self.first_param(u, seen),
            LevelData::Max(a, b) => self
                .first_param(a, seen)
                .or_else(|| self.first_param(b, seen)),
            LevelData::IMax(_, b) => self.first_param(b, seen),
        }
    }

    fn collect_max(
        &self,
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
        match self.get(id) {
            LevelData::Zero => push(out, None, add),
            LevelData::Param(p) => push(out, Some(p), add),
            LevelData::Succ(u) => self.collect_max(u, add + 1, vis, out),
            data @ (LevelData::Max(a, b) | LevelData::IMax(a, b)) => {
                if matches!(data, LevelData::Max(..)) || self.is_always_nonzero(b) {
                    self.collect_max(a, add, vis, out);
                    self.collect_max(b, add, vis, out);
                } else if add > 0 {
                    push(out, None, add);
                }
            }
        }
    }
}

pub(crate) type SubId = u32;
pub(crate) type LSliceId = u32;
pub(crate) const EMPTY_LSLICE: LSliceId = 0;
pub(crate) const SUB_ID: SubId = 0;
const SUB_NONE: u32 = u32::MAX;

pub(crate) struct SubBank {
    buf: Vec<u32>,
    slices: Vec<(u32, u32)>,
    subs: Vec<([NameId; 2], [LevelId; 2], u32, LSliceId)>,
    unit_ls: [LSliceId; 256],
    intern: IdTable,
    subs_map: WordMap<SubId>,
    sub_lvl: WordMap<LevelId>,
    const_ls: EpochCache<[u32; 2], LSliceId>,
}

impl SubBank {
    pub(crate) fn new() -> Self {
        let mut s = Self {
            buf: Vec::new(),
            slices: vec![(0, 0)],
            subs: vec![([SUB_NONE; 2], [0; 2], EMPTY_LSLICE, EMPTY_LSLICE)],
            unit_ls: [SUB_NONE; 256],
            intern: IdTable::with_capacity(1_024),
            subs_map: WordMap::with_capacity(256),
            sub_lvl: WordMap::with_capacity(512),
            const_ls: EpochCache::with_capacity(8_192),
        };
        s.intern
            .insert_unique(hash_u32_pair_slices(10, &[], &[]), EMPTY_LSLICE);
        s
    }

    pub(crate) fn reset(&mut self) {
        self.buf.clear();
        self.slices.truncate(1);
        self.subs.truncate(1);
        self.unit_ls = [SUB_NONE; 256];
        self.intern.clear_shrinking(1_024);
        self.subs_map.clear_shrinking(256);
        self.sub_lvl.clear_shrinking(512);
        self.const_ls.clear_shrinking(8_192);
        self.intern
            .insert_unique(hash_u32_pair_slices(10, &[], &[]), EMPTY_LSLICE);
    }

    pub(crate) fn bytes(&self) -> usize {
        self.buf.capacity() * 4
            + self.slices.capacity() * 8
            + self.subs.capacity() * 24
            + self.intern.allocated_bytes()
            + self.subs_map.allocated_bytes()
            + self.sub_lvl.allocated_bytes()
            + self.const_ls.allocated_bytes()
    }

    #[inline(always)]
    pub(crate) fn slice(&self, id: LSliceId) -> &[u32] {
        let (st, len) = self.slices[id as usize];
        &self.buf[st as usize..(st + len) as usize]
    }

    #[inline]
    pub(crate) fn intern_1(&mut self, l: LevelId) -> LSliceId {
        if (l as usize) < 256 {
            let id = self.unit_ls[l as usize];
            if id != SUB_NONE {
                return id;
            }
            let id = self.intern_raw(&[l]);
            self.unit_ls[l as usize] = id;
            return id;
        }
        self.intern_raw(&[l])
    }

    pub(crate) fn intern_lslice(&mut self, items: &[u32]) -> LSliceId {
        match items {
            [] => EMPTY_LSLICE,
            &[l] => self.intern_1(l),
            _ => self.intern_raw(items),
        }
    }

    fn intern_raw(&mut self, items: &[u32]) -> LSliceId {
        let h = hash_u32_pair_slices(10, items, &[]);
        let (buf, slices) = (&mut self.buf, &mut self.slices);
        self.intern.intern_in(
            &mut (buf, slices),
            h,
            |(b, sl), id| {
                let (s, l) = sl[id as usize];
                eq_u32(&b[s as usize..(s + l) as usize], items)
            },
            |(b, sl)| {
                let st = b.len() as u32;
                b.extend_from_slice(items);
                let id = sl.len() as u32;
                sl.push((st, items.len() as u32));
                id
            },
        )
    }

    pub(crate) fn mk_sub(
        &mut self,
        levels: &LevelArena,
        params: &[NameId],
        args: LSliceId,
    ) -> SubId {
        if params.is_empty() || args == EMPTY_LSLICE {
            return SUB_ID;
        }
        if let &[p0] = params
            && levels.get(self.slice(args)[0]) == LevelData::Param(p0)
        {
            return SUB_ID;
        }
        let ks = self.intern_lslice(params);
        let key = ((ks as u64) << 32) | (args as u64);
        if let Some(&id) = self.subs_map.get(key) {
            return id;
        }
        let vs = self.slice(args);
        if params.len() == vs.len()
            && params
                .iter()
                .zip(vs)
                .all(|(p, v)| levels.get(*v) == LevelData::Param(*p))
        {
            return SUB_ID;
        }
        let (mut p2, mut l2) = ([SUB_NONE; 2], [0; 2]);
        if params.len() <= 2 && params.len() == vs.len() {
            for k in 0..params.len() {
                (p2[k], l2[k]) = (params[k], vs[k]);
            }
        }
        let id = self.subs.len() as u32;
        self.subs.push((p2, l2, ks, args));
        self.subs_map.insert(key, id);
        id
    }

    #[inline]
    pub(crate) fn subst_level(
        &mut self,
        levels: &mut LevelArena,
        sub: SubId,
        lvl: LevelId,
    ) -> LevelId {
        if sub == SUB_ID || lvl <= LevelArena::ONE || !levels.has_param(lvl) {
            return lvl;
        }
        let (p, l, ks_id, vs_id) = self.subs[sub as usize];
        if p[0] != SUB_NONE {
            match levels.get(lvl) {
                LevelData::Param(pn) => {
                    return if pn == p[0] {
                        l[0]
                    } else if pn == p[1] {
                        l[1]
                    } else {
                        lvl
                    };
                }
                LevelData::Succ(u) => {
                    if let LevelData::Param(pn) = levels.get(u) {
                        let lu = if pn == p[0] {
                            l[0]
                        } else if pn == p[1] {
                            l[1]
                        } else {
                            u
                        };
                        return if lu == u { lvl } else { levels.mk_succ(lu) };
                    }
                }
                _ => {}
            }
        }
        let key = ((sub as u64) << 32) | (lvl as u64);
        let h = mix64(key);
        if let Some(&r) = self.sub_lvl.get_with_hash(h, key) {
            return r;
        }
        let r = levels.subst(lvl, self.slice(ks_id), self.slice(vs_id));
        self.sub_lvl.insert_with_hash(h, key, r);
        r
    }

    #[inline(always)]
    pub(crate) fn clear_const_ls(&mut self) {
        self.const_ls.clear();
    }

    #[inline(always)]
    pub(crate) fn probe_const_ls(&self, h: u64, expr_id: u32, eff: SubId) -> Option<LSliceId> {
        self.const_ls.get_with_hash(h, [expr_id, eff])
    }

    pub(crate) fn subst_slice(
        &mut self,
        h: u64,
        levels: &mut LevelArena,
        eff: SubId,
        expr_id: u32,
        raw: &[LevelId],
    ) -> LSliceId {
        let key = [expr_id, eff];
        if let Some(ls) = self.const_ls.get_with_hash(h, key) {
            return ls;
        }
        let ls = if eff == SUB_ID {
            self.intern_raw(raw)
        } else if raw.len() <= 8 {
            let mut stk = [0u32; 8];
            for (d, &x) in stk[..raw.len()].iter_mut().zip(raw) {
                *d = self.subst_level(levels, eff, x);
            }
            self.intern_raw(&stk[..raw.len()])
        } else {
            let v: Vec<u32> = raw
                .iter()
                .map(|&x| self.subst_level(levels, eff, x))
                .collect();
            self.intern_raw(&v)
        };
        self.const_ls.insert_with_hash(h, key, ls);
        ls
    }

    pub(crate) fn levels_eq(&self, levels: &mut LevelArena, a: LSliceId, b: LSliceId) -> bool {
        a == b || {
            let (sa, sb) = (self.slice(a), self.slice(b));
            sa.len() == sb.len() && sa.iter().zip(sb).all(|(&x, &y)| levels.eq_level(x, y))
        }
    }

    pub(crate) fn strip_motive_level(&mut self, rec_ls: LSliceId, nl: usize) -> Option<LSliceId> {
        let rlen = self.slice(rec_ls).len();
        if rlen == nl {
            Some(rec_ls)
        } else if rlen == nl + 1 {
            let tail = self.slice(rec_ls)[1..].to_vec();
            Some(self.intern_lslice(&tail))
        } else {
            None
        }
    }
}

#[inline(always)]
pub(crate) fn eq_u32(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}
