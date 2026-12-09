// SPDX-License-Identifier: BSD-2-Clause

//! Hash-consed universe level algebra (`Zero`, `Succ`, `Max`, `IMax`, `Param`)
//! backed by `dct8::TypedBank` and `stria::InternTable` with O(1) flags and DAG memoization.

use std::sync::Arc;

use dct8::{BankId, TypedBank};
use stria::{FlatMap, FlatSet, InternTable, hash_u64_pair};

/// Identifier of an interned hierarchical `Name` (`0` = anonymous).
pub type NameId = u32;
/// Identifier of an interned universe `Level` (`0` = `LevelData::Zero`).
pub type LevelId = u32;

/// Canonical universe level node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelData {
    /// Universe `0` (`Prop`).
    Zero,
    /// `u + 1`.
    Succ(LevelId),
    /// `max(u, v)`.
    Max(LevelId, LevelId),
    /// Impredicative `imax(u, v)` (`0` when `v == 0`, else `max(u, v)`).
    IMax(LevelId, LevelId),
    /// Universe parameter `u`.
    Param(NameId),
}

#[derive(Clone, Copy, Debug)]
struct LevelMeta {
    data: LevelData,
    has_param: bool,
    always_nonzero: bool,
}

impl LevelData {
    #[inline(always)]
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
    nodes: TypedBank<LevelMeta>,
    intern: InternTable,
}

/// Arena-backed universe level table with exact semantic `leq` / `eq` decision.
#[derive(Clone, Debug)]
pub struct LevelArena {
    base: Option<Arc<LevelBase>>,
    base_len: u32,
    nodes: TypedBank<LevelMeta>,
    intern: InternTable,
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
            base: None,
            base_len: 0,
            nodes: TypedBank::with_limits(256, TypedBank::<LevelMeta>::DEFAULT_MAX_ITEMS),
            intern: InternTable::with_capacity(256),
            leq_cache: FlatMap::with_capacity(64),
        };
        let z = arena.intern_raw(LevelData::Zero);
        debug_assert_eq!(z, Self::ZERO);
        let o = arena.intern_raw(LevelData::Succ(Self::ZERO));
        debug_assert_eq!(o, Self::ONE);
        arena
    }

    #[inline]
    pub(crate) fn empty_placeholder() -> Self {
        Self {
            base: None,
            base_len: 0,
            nodes: TypedBank::with_limits(0, 0),
            intern: InternTable::new(),
            leq_cache: FlatMap::new(),
        }
    }

    /// Seals current levels into an immutable `Arc` base so parallel workers fork in O(1).
    pub fn seal_shared(&mut self) {
        if self.base.is_some() && self.nodes.is_empty() {
            return;
        }
        if let Some(prev) = self.base.take() {
            let total = prev.nodes.len() + self.nodes.len();
            let mut mn =
                TypedBank::with_limits(total.max(64), TypedBank::<LevelMeta>::DEFAULT_MAX_ITEMS);
            let mut mi = InternTable::with_capacity(total.max(64));
            for i in 0..prev.nodes.len() as u32 {
                let m = *prev.nodes.get(BankId::from_raw(i));
                let id = mn.push(m).expect("level cap").raw();
                mi.insert_unique(m.data.hash_key(), id, |idx| {
                    mn.get(BankId::from_raw(idx)).data.hash_key()
                });
            }
            for i in 0..self.nodes.len() as u32 {
                let m = *self.nodes.get(BankId::from_raw(i));
                let id = mn.push(m).expect("level cap").raw();
                mi.insert_unique(m.data.hash_key(), id, |idx| {
                    mn.get(BankId::from_raw(idx)).data.hash_key()
                });
            }
            self.base_len = mn.len() as u32;
            self.base = Some(Arc::new(LevelBase {
                nodes: mn,
                intern: mi,
            }));
            self.nodes = TypedBank::with_limits(32, TypedBank::<LevelMeta>::DEFAULT_MAX_ITEMS);
            self.intern = InternTable::with_capacity(32);
        } else {
            let nodes = std::mem::replace(
                &mut self.nodes,
                TypedBank::with_limits(32, TypedBank::<LevelMeta>::DEFAULT_MAX_ITEMS),
            );
            let intern = std::mem::replace(&mut self.intern, InternTable::with_capacity(32));
            self.base_len = nodes.len() as u32;
            self.base = Some(Arc::new(LevelBase { nodes, intern }));
        }
    }

    /// Total number of unique interned universe levels (base + overlay).
    #[inline]
    pub fn len(&self) -> usize {
        self.base_len as usize + self.nodes.len()
    }

    /// Returns `true` if no universe levels are interned.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Discards all overlay levels allocated after [`Self::seal_shared`] in O(1).
    #[inline]
    pub(crate) fn base_len(&self) -> u32 {
        self.base_len
    }

    #[inline]
    pub(crate) fn overlay_is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub(crate) fn reset_overlay(&mut self) {
        if self.base.is_some() {
            self.nodes.clear();
            self.intern.clear();
            self.leq_cache.clear();
        }
    }

    /// Forks a zero-copy worker overlay in O(1) when [`Self::seal_shared`] has been called.
    #[inline]
    pub fn fork(&self) -> Self {
        if self.base.is_some() && self.nodes.is_empty() {
            Self {
                base: self.base.clone(),
                base_len: self.base_len,
                nodes: TypedBank::with_limits(32, TypedBank::<LevelMeta>::DEFAULT_MAX_ITEMS),
                intern: InternTable::with_capacity(32),
                leq_cache: FlatMap::with_capacity(64),
            }
        } else {
            self.clone()
        }
    }

    #[inline(always)]
    fn meta(&self, id: LevelId) -> LevelMeta {
        if id < self.base_len {
            *self
                .base
                .as_ref()
                .expect("level base")
                .nodes
                .get(BankId::from_raw(id))
        } else {
            *self.nodes.get(BankId::from_raw(id - self.base_len))
        }
    }

    #[inline]
    fn intern_raw(&mut self, data: LevelData) -> LevelId {
        let h = data.hash_key();
        if let Some(ref b) = self.base
            && let Some(id) = b
                .intern
                .find_id(h, |id| b.nodes.get(BankId::from_raw(id)).data == data)
        {
            return id;
        }
        let (has_param, always_nonzero) = match data {
            LevelData::Zero => (false, false),
            LevelData::Param(_) => (true, false),
            LevelData::Succ(u) => (self.meta(u).has_param, true),
            LevelData::Max(a, b) => {
                let ma = self.meta(a);
                let mb = self.meta(b);
                (
                    ma.has_param || mb.has_param,
                    ma.always_nonzero || mb.always_nonzero,
                )
            }
            LevelData::IMax(a, b) => {
                let ma = self.meta(a);
                let mb = self.meta(b);
                (ma.has_param || mb.has_param, mb.always_nonzero)
            }
        };
        let base_len = self.base_len;
        self.intern.intern_in(
            &mut self.nodes,
            h,
            |bank, id| bank.get(BankId::from_raw(id - base_len)).data == data,
            |bank| {
                base_len
                    + bank
                        .push(LevelMeta {
                            data,
                            has_param,
                            always_nonzero,
                        })
                        .expect("level cap")
                        .raw()
            },
            |bank, id| bank.get(BankId::from_raw(id - base_len)).data.hash_key(),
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
        self.meta(id).has_param
    }

    /// Returns `true` iff `id` evaluates to `>= 1` under EVERY assignment of parameters.
    #[inline(always)]
    pub fn is_always_nonzero(&self, id: LevelId) -> bool {
        self.meta(id).always_nonzero
    }

    /// Constructs `succ(u)`.
    #[inline]
    pub fn mk_succ(&mut self, u: LevelId) -> LevelId {
        self.intern_raw(LevelData::Succ(u))
    }

    /// Constructs `param(name)`.
    #[inline]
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
        if !self.has_param(id) {
            return true;
        }
        let mut seen = FlatSet::new();
        self.check_params_rec(id, allowed, &mut seen)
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
    pub fn subst(&mut self, id: LevelId, params: &[NameId], args: &[LevelId]) -> LevelId {
        if !self.has_param(id) || params.is_empty() {
            return id;
        }
        let mut memo = FlatMap::new();
        self.subst_rec(id, params, args, &mut memo)
    }

    fn subst_rec(
        &mut self,
        id: LevelId,
        params: &[NameId],
        args: &[LevelId],
        memo: &mut FlatMap<LevelId, LevelId>,
    ) -> LevelId {
        if !self.has_param(id) {
            return id;
        }
        if let Some(&cached) = memo.get(&id) {
            return cached;
        }
        let res = match self.get(id) {
            LevelData::Zero => Self::ZERO,
            LevelData::Param(p) => params
                .iter()
                .position(|&x| x == p)
                .map_or(id, |idx| args[idx]),
            LevelData::Succ(u) => {
                let su = self.subst_rec(u, params, args, memo);
                if su == u { id } else { self.mk_succ(su) }
            }
            LevelData::Max(a, b) => {
                let sa = self.subst_rec(a, params, args, memo);
                let sb = self.subst_rec(b, params, args, memo);
                self.mk_max(sa, sb)
            }
            LevelData::IMax(a, b) => {
                let sa = self.subst_rec(a, params, args, memo);
                let sb = self.subst_rec(b, params, args, memo);
                self.mk_imax(sa, sb)
            }
        };
        memo.insert(id, res);
        res
    }

    /// Returns `true` iff `id` is semantically equivalent to `0` (`Prop`).
    #[inline]
    pub fn is_zero(&mut self, id: LevelId) -> bool {
        id == Self::ZERO || self.leq(id, Self::ZERO)
    }

    /// Exact semantic universe inequality `u <= v` across arbitrary `Max`, `IMax`, `Succ`, `Param`.
    pub fn leq(&mut self, u: LevelId, v: LevelId) -> bool {
        if u == v || u == Self::ZERO {
            return true;
        }
        if let Some(&cached) = self.leq_cache.get(&(u, v)) {
            return cached;
        }
        let mut seen = FlatSet::new();
        let imax_p = self
            .find_imax_param(u, &mut seen)
            .or_else(|| self.find_imax_param(v, &mut seen));
        let res = if let Some(p) = imax_p {
            let u0 = self.subst(u, &[p], &[Self::ZERO]);
            let v0 = self.subst(v, &[p], &[Self::ZERO]);
            if !self.leq(u0, v0) {
                false
            } else {
                let pm = self.mk_param(p);
                let sp = self.mk_succ(pm);
                let u1 = self.subst(u, &[p], &[sp]);
                let v1 = self.subst(v, &[p], &[sp]);
                self.leq(u1, v1)
            }
        } else {
            let mut lhs = Vec::new();
            let mut rhs = Vec::new();
            let mut vis_l = FlatSet::new();
            let mut vis_r = FlatSet::new();
            self.collect_max_terms(u, 0, &mut vis_l, &mut lhs);
            self.collect_max_terms(v, 0, &mut vis_r, &mut rhs);
            lhs.iter().all(|&(la, lk)| {
                rhs.iter().any(|&(ra, rk)| match (la, ra) {
                    (None, None) | (None, Some(_)) => lk <= rk,
                    (Some(p), Some(q)) => p == q && lk <= rk,
                    (Some(_), None) => false,
                })
            })
        };
        if self.leq_cache.len() > 8192 {
            self.leq_cache.clear();
        }
        self.leq_cache.insert((u, v), res);
        res
    }

    /// Exact semantic universe equality `u == v`.
    #[inline]
    pub fn eq_level(&mut self, u: LevelId, v: LevelId) -> bool {
        u == v || (self.leq(u, v) && self.leq(v, u))
    }

    fn find_imax_param(&self, id: LevelId, seen: &mut FlatSet<LevelId>) -> Option<NameId> {
        if !self.has_param(id) || !seen.insert(id) {
            return None;
        }
        match self.get(id) {
            LevelData::Zero | LevelData::Param(_) => None,
            LevelData::Succ(u) => self.find_imax_param(u, seen),
            LevelData::Max(a, b) => self
                .find_imax_param(a, seen)
                .or_else(|| self.find_imax_param(b, seen)),
            LevelData::IMax(a, b) => {
                if !self.is_always_nonzero(b) {
                    let mut p_seen = FlatSet::new();
                    if let Some(p) = self.first_param_in(b, &mut p_seen) {
                        return Some(p);
                    }
                }
                self.find_imax_param(a, seen)
                    .or_else(|| self.find_imax_param(b, seen))
            }
        }
    }

    fn first_param_in(&self, id: LevelId, seen: &mut FlatSet<LevelId>) -> Option<NameId> {
        if !self.has_param(id) || !seen.insert(id) {
            return None;
        }
        match self.get(id) {
            LevelData::Zero => None,
            LevelData::Param(p) => Some(p),
            LevelData::Succ(u) => self.first_param_in(u, seen),
            LevelData::Max(a, b) => self
                .first_param_in(a, seen)
                .or_else(|| self.first_param_in(b, seen)),
            LevelData::IMax(_, b) => self.first_param_in(b, seen),
        }
    }

    fn collect_max_terms(
        &self,
        id: LevelId,
        add: u32,
        vis: &mut FlatSet<(LevelId, u32)>,
        out: &mut Vec<(Option<NameId>, u32)>,
    ) {
        if !vis.insert((id, add)) {
            return;
        }
        let push_dom = |out: &mut Vec<(Option<NameId>, u32)>, atom: Option<NameId>, k: u32| {
            if let Some(slot) = out.iter_mut().find(|(a, _)| *a == atom) {
                if k > slot.1 {
                    slot.1 = k;
                }
            } else {
                out.push((atom, k));
            }
        };
        match self.get(id) {
            LevelData::Zero => push_dom(out, None, add),
            LevelData::Param(p) => push_dom(out, Some(p), add),
            LevelData::Succ(u) => self.collect_max_terms(u, add + 1, vis, out),
            LevelData::Max(a, b) => {
                self.collect_max_terms(a, add, vis, out);
                self.collect_max_terms(b, add, vis, out);
            }
            LevelData::IMax(a, b) => {
                if self.is_always_nonzero(b) {
                    self.collect_max_terms(a, add, vis, out);
                    self.collect_max_terms(b, add, vis, out);
                } else {
                    debug_assert!(!self.has_param(b));
                    if add > 0 {
                        push_dom(out, None, add);
                    }
                }
            }
        }
    }
}
