// SPDX-License-Identifier: BSD-2-Clause

//! Expression bank constructors, bit-packed metadata builders, and bulk ingestion (`Stratum 0`).

use crate::syntax::expr::{
    BinderInfo, ExprBank, ExprEntry, ExprId, FLAG_BODY_B0, FLAG_HAS_FVAR, FLAG_HAS_LEVEL_PARAM,
    FVarId, MAX_PACKED_RANGE, TAG_APP, TAG_BVAR, TAG_CONST, TAG_FVAR, TAG_LAM, TAG_LET, TAG_NAT,
    TAG_PI, TAG_PROJ, TAG_SORT, TAG_STR,
};
use crate::syntax::{LevelId, LevelRead, NameId, NatLit, level_has_param};

#[derive(Clone, Copy)]
struct NodeMeta {
    id: ExprId,
    w0: u32,
    range: u32,
    mask: u64,
}

impl NodeMeta {
    #[inline(always)]
    const fn flags(self) -> u8 {
        ((self.w0 >> 4) & 0xF) as u8
    }
}

impl ExprEntry {
    #[inline(always)]
    const fn pack_w0(tag: u8, fl: u8, r: u32) -> u32 {
        let rc = if r < MAX_PACKED_RANGE {
            r
        } else {
            MAX_PACKED_RANGE
        };
        (tag as u32) | (((fl & 0xF) as u32) << 4) | (rc << 8)
    }

    #[inline(always)]
    fn pack_app_meta(f: NodeMeta, a: NodeMeta, slot: u32) -> (Self, u32, u64) {
        let fl = (f.flags() | a.flags()) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let r = f.range.max(a.range);
        (
            Self {
                w0: Self::pack_w0(TAG_APP, fl, r),
                w1: f.id,
                w2: a.id,
                w3: slot,
            },
            r,
            f.mask | a.mask,
        )
    }

    #[inline(always)]
    fn pack_binder_meta(tag: u8, t: NodeMeta, b: NodeMeta, slot: u32) -> (Self, u32, u64) {
        let b0 = if (b.w0 >> 8) != 0 && (b.mask & 1) != 0 {
            FLAG_BODY_B0
        } else {
            0
        };
        let fl = ((t.flags() | b.flags()) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM)) | b0;
        let r = t.range.max(b.range.saturating_sub(1));
        let m = if b.mask == u64::MAX {
            u64::MAX
        } else {
            t.mask | (b.mask >> 1)
        };
        (
            Self {
                w0: Self::pack_w0(tag, fl, r),
                w1: t.id,
                w2: b.id,
                w3: slot,
            },
            r,
            m,
        )
    }

    #[inline(always)]
    fn pack_let_meta(t: NodeMeta, v: NodeMeta, b: NodeMeta) -> (Self, u32, u64) {
        let fl = (t.flags() | v.flags() | b.flags()) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let r = t.range.max(v.range).max(b.range.saturating_sub(1));
        let m = if b.mask == u64::MAX {
            u64::MAX
        } else {
            t.mask | v.mask | (b.mask >> 1)
        };
        (
            Self {
                w0: Self::pack_w0(TAG_LET, fl, r),
                w1: t.id,
                w2: v.id,
                w3: b.id,
            },
            r,
            m,
        )
    }
}

impl ExprBank {
    #[inline(always)]
    fn node_meta(&self, id: ExprId) -> NodeMeta {
        let ent = self.entry(id);
        NodeMeta {
            id,
            w0: ent.w0,
            range: self.entry_range(id, ent),
            mask: self.mask(id),
        }
    }

    pub(super) fn emit(&mut self, mut cand: ExprEntry, range: u32, mask: u64) -> ExprId {
        let bn = self.base_len;
        let base_oa = self.base_store().map_or(0, |b| b.next_open_app);
        if !self.bulk_import {
            let h = cand.hash_non_const();
            if let Some(b) = self.base_store()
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
        let bn = self.base_store().map_or(0, |b| b.nats.len() as u32);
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
        let bs = self.base_store().map_or(0, |b| b.strings.len() as u32);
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
    pub fn mk_sort(&mut self, levels: &impl LevelRead, u: LevelId) -> ExprId {
        let fl = if level_has_param(levels, u) {
            FLAG_HAS_LEVEL_PARAM
        } else {
            0
        };
        self.emit(ExprEntry::pack(TAG_SORT, fl, 0, u, 0, 0), 0, 0)
    }

    /// Constructs `Const(name, us)`.
    pub fn mk_const(&mut self, levels: &impl LevelRead, name: NameId, us: &[LevelId]) -> ExprId {
        let fl = if us.iter().any(|&u| level_has_param(levels, u)) {
            FLAG_HAS_LEVEL_PARAM
        } else {
            0
        };
        let bn = self.base_len;
        let bl = self.base_store().map_or(0, |b| b.llists.len() as u32);
        if !self.bulk_import {
            let h = ExprEntry::hash_const(name, us);
            if let Some(b) = self.base_store()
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
    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let (ent, r, m) = ExprEntry::pack_app_meta(self.node_meta(f), self.node_meta(a), 0);
        self.emit(ent, r, m)
    }

    /// Constructs curried `f a_0 ... a_{n-1}`.
    pub fn mk_app_many(&mut self, mut f: ExprId, args: &[ExprId]) -> ExprId {
        for &a in args {
            f = self.mk_app(f, a);
        }
        f
    }

    fn mk_binder(&mut self, tag: u8, ty: ExprId, body: ExprId) -> ExprId {
        let (ent, r, m) =
            ExprEntry::pack_binder_meta(tag, self.node_meta(ty), self.node_meta(body), 0);
        self.emit(ent, r, m)
    }

    /// Constructs `Lam(name, bi, ty, body)`.
    pub fn mk_lam(&mut self, _name: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.mk_binder(TAG_LAM, ty, body)
    }

    /// Constructs `Pi(name, bi, ty, body)`.
    pub fn mk_pi(&mut self, _name: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.mk_binder(TAG_PI, ty, body)
    }

    /// Constructs `Let(name, ty, val, body)`.
    pub fn mk_let(&mut self, _name: NameId, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
        let (ent, r, m) = ExprEntry::pack_let_meta(
            self.node_meta(ty),
            self.node_meta(val),
            self.node_meta(body),
        );
        self.emit(ent, r, m)
    }

    /// Constructs `Proj(struct_name, idx, expr)`.
    pub fn mk_proj(&mut self, struct_name: NameId, idx: u32, expr: ExprId) -> ExprId {
        let m = self.node_meta(expr);
        let fl = m.flags() & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        self.emit(
            ExprEntry::pack(TAG_PROJ, fl, m.range, struct_name, idx, expr),
            m.range,
            m.mask,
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
    fn bulk_meta(&self, id: ExprId) -> NodeMeta {
        let i = id as usize;
        let w0 = self.local.entries[i].w0;
        let r = w0 >> 8;
        let range = if r < MAX_PACKED_RANGE {
            r
        } else {
            self.local
                .overflow_bvar
                .get(&id)
                .copied()
                .unwrap_or(MAX_PACKED_RANGE)
        };
        NodeMeta {
            id,
            w0,
            range,
            mask: self.local.masks[i],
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
        let fl = if has_param { FLAG_HAS_LEVEL_PARAM } else { 0 };
        self.bulk_push(ExprEntry::pack(TAG_SORT, fl, 0, u, 0, 0), 0, 0)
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
        let fl = if has_param { FLAG_HAS_LEVEL_PARAM } else { 0 };
        self.bulk_push(
            ExprEntry::pack(TAG_CONST, fl, 0, name, st, us.len() as u32),
            0,
            0,
        )
    }

    #[inline(always)]
    pub(crate) fn bulk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let (mf, ma) = (self.bulk_meta(f), self.bulk_meta(a));
        let slot = if (mf.range | ma.range) != 0 || ((mf.flags() | ma.flags()) & FLAG_HAS_FVAR) != 0
        {
            self.local.next_open_app += 1;
            self.local.next_open_app
        } else {
            0
        };
        let (ent, r, m) = ExprEntry::pack_app_meta(mf, ma, slot);
        self.bulk_push(ent, r, m)
    }

    #[inline(always)]
    pub(crate) fn bulk_binder(&mut self, tag: u8, ty: ExprId, body: ExprId) -> ExprId {
        let (mt, mb) = (self.bulk_meta(ty), self.bulk_meta(body));
        let r_pre = mt.range.max(mb.range.saturating_sub(1));
        let slot = if r_pre != 0 || ((mt.flags() | mb.flags()) & FLAG_HAS_FVAR) != 0 {
            self.local.next_open_app += 1;
            self.local.next_open_app
        } else {
            0
        };
        let (ent, r, m) = ExprEntry::pack_binder_meta(tag, mt, mb, slot);
        self.bulk_push(ent, r, m)
    }

    #[inline(always)]
    pub(crate) fn bulk_let(&mut self, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
        let (ent, r, m) = ExprEntry::pack_let_meta(
            self.bulk_meta(ty),
            self.bulk_meta(val),
            self.bulk_meta(body),
        );
        self.bulk_push(ent, r, m)
    }

    #[inline(always)]
    pub(crate) fn bulk_proj(&mut self, sname: NameId, idx: u32, expr: ExprId) -> ExprId {
        let m = self.bulk_meta(expr);
        let fl = m.flags() & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        self.bulk_push(
            ExprEntry::pack(TAG_PROJ, fl, m.range, sname, idx, expr),
            m.range,
            m.mask,
        )
    }
}
