// SPDX-License-Identifier: BSD-2-Clause

//! Worker-local NbE memoization and universe-substitution tables (`Stratum 1`).
//!
//! # Invariants
//! - [`EMPTY_LEVELS`] (`0`) is permanently interned for monomorphic constants (`[]`), and
//!   [`ID_LEVEL_SUB`] (`0`) represents the identity universe substitution.
//! - [`LevelSubTable`] is a `'static`, passive worker-local store with zero `Arc` or interior
//!   mutability; all universe substitutions resolve against [`LevelRead`] / [`LevelMut`] stores
//!   from Stratum 0 (`syntax`).

use stria::{EpochCache, IdTable, WordMap, hash_u32_pair_slices, mix64};

use crate::syntax::level::{
    LEVEL_ONE, LevelBank, LevelId, LevelMut, LevelRead, LevelScratch, LevelView, intern_level_succ,
    level_eq, level_has_param, level_view, subst_level,
};
use crate::syntax::name::NameId;

/// Identifier of an interned universe-parameter substitution inside [`LevelSubTable`].
pub type LevelSubId = u32;

/// Identifier of a hash-consed `&[LevelId]` universe argument list inside [`LevelSubTable`].
pub type LevelSliceId = u32;

/// Sentinel [`LevelSliceId`] (`0`) for the empty universe list `[]`.
pub const EMPTY_LEVELS: LevelSliceId = 0;

/// Sentinel [`LevelSubId`] (`0`) for the identity universe substitution.
pub const ID_LEVEL_SUB: LevelSubId = 0;

const SUB_NONE: u32 = u32::MAX;

/// Passive worker-local universe-slice interner and universe-substitution memo table.
#[derive(Debug)]
pub struct LevelSubTable {
    buf: Vec<u32>,
    slices: Vec<(u32, u32)>,
    subs: Vec<([NameId; 2], [LevelId; 2], u32, LevelSliceId)>,
    unit_slices: [LevelSliceId; 256],
    intern: IdTable,
    subs_map: WordMap<LevelSubId>,
    sub_lvl: WordMap<LevelId>,
    const_slices: EpochCache<[u32; 2], LevelSliceId>,
}

impl Default for LevelSubTable {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelSubTable {
    /// Creates a new [`LevelSubTable`] pre-seeded with [`EMPTY_LEVELS`] and [`ID_LEVEL_SUB`].
    pub fn new() -> Self {
        let mut s = Self {
            buf: Vec::new(),
            slices: vec![(0, 0)],
            subs: vec![([SUB_NONE; 2], [0; 2], EMPTY_LEVELS, EMPTY_LEVELS)],
            unit_slices: [SUB_NONE; 256],
            intern: IdTable::with_capacity(1_024),
            subs_map: WordMap::with_capacity(256),
            sub_lvl: WordMap::with_capacity(512),
            const_slices: EpochCache::with_capacity(8_192),
        };
        s.intern
            .insert_unique(hash_u32_pair_slices(10, &[], &[]), EMPTY_LEVELS);
        s
    }

    /// Approximate resident heap byte footprint of [`LevelSubTable`].
    pub fn allocated_bytes(&self) -> usize {
        self.buf.capacity() * 4
            + self.slices.capacity() * 8
            + self.subs.capacity() * 24
            + self.intern.allocated_bytes()
            + self.subs_map.allocated_bytes()
            + self.sub_lvl.allocated_bytes()
            + self.const_slices.allocated_bytes()
    }
}

/// Resets `tbl` back to its initial empty state while bounding retained capacity.
pub fn reset_level_subs(tbl: &mut LevelSubTable) {
    tbl.buf.clear();
    tbl.slices.truncate(1);
    tbl.subs.truncate(1);
    tbl.unit_slices = [SUB_NONE; 256];
    tbl.intern.clear_shrinking(1_024);
    tbl.subs_map.clear_shrinking(256);
    tbl.sub_lvl.clear_shrinking(512);
    tbl.const_slices.clear_shrinking(8_192);
    tbl.intern
        .insert_unique(hash_u32_pair_slices(10, &[], &[]), EMPTY_LEVELS);
}

/// Resolves `id` to its interned `&[LevelId]` slice.
#[inline(always)]
pub fn level_slice(tbl: &LevelSubTable, id: LevelSliceId) -> &[LevelId] {
    let (st, len) = tbl.slices[id as usize];
    &tbl.buf[st as usize..(st + len) as usize]
}

fn intern_raw_slice(tbl: &mut LevelSubTable, items: &[u32]) -> LevelSliceId {
    let h = hash_u32_pair_slices(10, items, &[]);
    let (buf, slices) = (&mut tbl.buf, &mut tbl.slices);
    tbl.intern.intern_in(
        &mut (buf, slices),
        h,
        |(b, sl), id| {
            let (s, l) = sl[id as usize];
            &b[s as usize..(s + l) as usize] == items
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

/// Interns a single-element `[l]` universe argument slice with `O(1)` small-ID lookup.
#[inline]
pub fn intern_level_1(tbl: &mut LevelSubTable, l: LevelId) -> LevelSliceId {
    if (l as usize) < 256 {
        let id = tbl.unit_slices[l as usize];
        if id != SUB_NONE {
            return id;
        }
        let id = intern_raw_slice(tbl, &[l]);
        tbl.unit_slices[l as usize] = id;
        return id;
    }
    intern_raw_slice(tbl, &[l])
}

/// Interns an arbitrary universe argument slice `items`.
pub fn intern_level_slice(tbl: &mut LevelSubTable, items: &[u32]) -> LevelSliceId {
    match items {
        [] => EMPTY_LEVELS,
        &[l] => intern_level_1(tbl, l),
        _ => intern_raw_slice(tbl, items),
    }
}

/// Interns universe parameter substitution `params := tbl[args]`, collapsing identity maps to `0`.
pub fn mk_level_sub(
    tbl: &mut LevelSubTable,
    levels: &impl LevelRead,
    params: &[NameId],
    args: LevelSliceId,
) -> LevelSubId {
    if params.is_empty() || args == EMPTY_LEVELS {
        return ID_LEVEL_SUB;
    }
    let vs = level_slice(tbl, args);
    if params.len() == vs.len()
        && params
            .iter()
            .zip(vs)
            .all(|(&p, &v)| level_view(levels, v) == LevelView::Param(p))
    {
        return ID_LEVEL_SUB;
    }
    let ks = intern_level_slice(tbl, params);
    let key = ((ks as u64) << 32) | (args as u64);
    if let Some(&id) = tbl.subs_map.get(key) {
        return id;
    }
    let vs = level_slice(tbl, args);
    let (mut p2, mut l2) = ([SUB_NONE; 2], [0; 2]);
    if params.len() <= 2 && params.len() == vs.len() {
        for k in 0..params.len() {
            (p2[k], l2[k]) = (params[k], vs[k]);
        }
    }
    let id = tbl.subs.len() as u32;
    tbl.subs.push((p2, l2, ks, args));
    tbl.subs_map.insert(key, id);
    id
}

/// Applies universe substitution `sub` to `lvl` with memoization inside `tbl` and `levels`.
#[inline]
pub fn apply_level_sub(
    tbl: &mut LevelSubTable,
    levels: &mut impl LevelMut,
    sub: LevelSubId,
    lvl: LevelId,
) -> LevelId {
    if sub == ID_LEVEL_SUB || lvl <= LEVEL_ONE || !level_has_param(levels, lvl) {
        return lvl;
    }
    let (p, l, ks_id, vs_id) = tbl.subs[sub as usize];
    if p[0] != SUB_NONE {
        match level_view(levels, lvl) {
            LevelView::Param(pn) => {
                return if pn == p[0] {
                    l[0]
                } else if pn == p[1] {
                    l[1]
                } else {
                    lvl
                };
            }
            LevelView::Succ(u) => {
                if let LevelView::Param(pn) = level_view(levels, u) {
                    let lu = if pn == p[0] {
                        l[0]
                    } else if pn == p[1] {
                        l[1]
                    } else {
                        u
                    };
                    return if lu == u {
                        lvl
                    } else {
                        intern_level_succ(levels, lu)
                    };
                }
            }
            _ => {}
        }
    }
    let key = ((sub as u64) << 32) | (lvl as u64);
    let h = mix64(key);
    if let Some(&r) = tbl.sub_lvl.get_with_hash(h, key) {
        return r;
    }
    let r = subst_level(
        levels,
        lvl,
        level_slice(tbl, ks_id),
        level_slice(tbl, vs_id),
    );
    tbl.sub_lvl.insert_with_hash(h, key, r);
    r
}

/// Clears the `(expr_raw, sub)` constant universe-slice epoch cache.
#[inline(always)]
pub fn clear_const_level_slices(tbl: &mut LevelSubTable) {
    tbl.const_slices.clear();
}

/// Probes the constant universe-slice epoch cache for `(expr_raw, eff)`.
#[inline(always)]
pub fn probe_const_level_slice(
    tbl: &LevelSubTable,
    h: u64,
    expr_raw: u32,
    eff: LevelSubId,
) -> Option<LevelSliceId> {
    tbl.const_slices.get_with_hash(h, [expr_raw, eff])
}

/// Substitutes `eff` across a constant's raw universe argument list `raw` with epoch memoization.
pub fn subst_const_level_slice(
    tbl: &mut LevelSubTable,
    levels: &mut impl LevelMut,
    (h, eff, expr_raw): (u64, LevelSubId, u32),
    raw: &[LevelId],
) -> LevelSliceId {
    let key = [expr_raw, eff];
    if let Some(ls) = tbl.const_slices.get_with_hash(h, key) {
        return ls;
    }
    let ls = if eff == ID_LEVEL_SUB {
        intern_raw_slice(tbl, raw)
    } else if raw.len() <= 8 {
        let mut stk = [0u32; 8];
        for (d, &x) in stk[..raw.len()].iter_mut().zip(raw) {
            *d = apply_level_sub(tbl, levels, eff, x);
        }
        intern_raw_slice(tbl, &stk[..raw.len()])
    } else {
        let v: Vec<u32> = raw
            .iter()
            .map(|&x| apply_level_sub(tbl, levels, eff, x))
            .collect();
        intern_raw_slice(tbl, &v)
    };
    tbl.const_slices.insert_with_hash(h, key, ls);
    ls
}

/// Checks element-wise semantic universe equality across two interned [`LevelSliceId`]s.
pub fn level_slices_eq(
    tbl: &LevelSubTable,
    base: &LevelBank,
    scratch: &mut LevelScratch,
    a: LevelSliceId,
    b: LevelSliceId,
) -> bool {
    a == b || {
        let (sa, sb) = (level_slice(tbl, a), level_slice(tbl, b));
        sa.len() == sb.len()
            && sa
                .iter()
                .zip(sb)
                .all(|(&x, &y)| level_eq(base, scratch, x, y))
    }
}

/// Strips a leading eliminator motive universe argument when `rec_ls` has length `nl + 1`.
pub fn strip_motive_level(
    tbl: &mut LevelSubTable,
    rec_ls: LevelSliceId,
    nl: usize,
) -> Option<LevelSliceId> {
    let rlen = level_slice(tbl, rec_ls).len();
    if rlen == nl {
        Some(rec_ls)
    } else if rlen == nl + 1 {
        let tail = level_slice(tbl, rec_ls)[1..].to_vec();
        Some(intern_level_slice(tbl, &tail))
    } else {
        None
    }
}
