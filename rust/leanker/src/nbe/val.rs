// SPDX-License-Identifier: BSD-2-Clause

//! Dual-tier NbE semantic value representation ([`ValBank`], `ValView`, `Clos`) (`Stratum 1`).
//!
//! # Architecture & Soundness Invariants
//! - Sole owner of the bit-30 tier tag separating permanent closed `Tier 0` values from
//!   binder-dependent `Tier 1` values across the 4-stratum architecture.
//! - Closed Subject Reduction: memo setters (`set_whnf_core`, `set_whnf`, `set_unfold`,
//!   `set_ty_if_none`, `set_ty_checked`) reject any `Tier 0 -> Tier 1` cross-tier edge.

use stria::{IdTable, hash_u32_pair_slices, hash_u64_pair, mix64};

use crate::nbe::memo::{LevelSliceId, LevelSubId};
use crate::syntax::expr::{ExprId, FLAG_BODY_B0};
use crate::syntax::level::{LEVEL_ONE, LEVEL_ZERO, LevelId};
use crate::syntax::name::NameId;
use crate::syntax::nat::NatLit;

/// Identifier of an interned semantic value inside [`ValBank`].
pub type ValId = u32;

/// Identifier of an NbE closure environment frame inside [`ValBank`].
pub type FrameId = u32;

const OPEN_BIT: u32 = 1 << 30;

pub(crate) const NONE: u32 = u32::MAX;
pub(crate) const CHECKED_BIT: u32 = 1 << 31;
pub(crate) const IDX_MASK: u32 = 0x3FFF_FFFF;
pub(crate) const FVAR_UID_BIT: u32 = 1 << 31;
pub(crate) const DERIVE_UID_BIT: u32 = 1 << 30;
pub(crate) const DUMMY_VAL: ValId = 0;
pub(crate) const SORT1_VAL: ValId = 1;
pub(crate) const NAT0_VAL: ValId = 2;
pub(crate) const SMALL_NAT_CAP: u64 = 4096;
pub(crate) const SENTINEL_VALS: usize = 2 + SMALL_NAT_CAP as usize;

pub(crate) const VT_SORT: u64 = 0;
pub(crate) const VT_NATS: u64 = 1;
pub(crate) const VT_NATB: u64 = 2;
pub(crate) const VT_STR: u64 = 3;
pub(crate) const VT_PI: u64 = 4;
pub(crate) const VT_LAM: u64 = 5;
pub(crate) const VT_NEU: u64 = 6;

/// Returns `true` when `id` belongs to transient open `Tier 1`.
#[inline(always)]
pub(crate) const fn is_open_id(id: u32) -> bool {
    (id & OPEN_BIT) != 0
}

/// Returns `true` when either `a` or `b` belongs to open `Tier 1`.
#[inline(always)]
pub(crate) const fn any_open_id(a: u32, b: u32) -> bool {
    ((a | b) & OPEN_BIT) != 0
}

/// Returns `true` when `a` and `b` reside in the same value tier.
#[inline(always)]
pub(crate) const fn same_tier_id(a: u32, b: u32) -> bool {
    ((a ^ b) & OPEN_BIT) == 0
}

/// Returns the tier index (`0` for closed, `1` for open) of `id`.
#[inline(always)]
pub(crate) const fn tier_of_id(id: u32) -> usize {
    ((id >> 30) & 1) as usize
}

/// Strips tier/checked flag bits, returning the raw slice index of `id`.
#[inline(always)]
pub(crate) const fn raw_idx(id: u32) -> usize {
    (id & IDX_MASK) as usize
}

/// Tags a raw tier-local index with the open `Tier 1` bit when `open` is `true`.
#[inline(always)]
pub(crate) const fn tag_open_id(raw: u32, open: bool) -> u32 {
    raw | if open { OPEN_BIT } else { 0 }
}

/// Returns `true` if any element in `ids` belongs to open `Tier 1`.
#[inline(always)]
pub(crate) fn slice_has_open(ids: &[u32]) -> bool {
    (ids.iter().fold(0u32, |o, &x| o | x) & OPEN_BIT) != 0
}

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
pub(crate) const fn pack_open(e: ExprId, sub: LevelSubId, frame: FrameId) -> u64 {
    let ei = ((e & 0x7FFF_FFFF) << 1) | (e >> 31);
    let fi = ((frame & IDX_MASK) << 1) | ((frame >> 30) & 1);
    if ((ei >> 26) | (sub >> 16) | (fi >> 22)) == 0 {
        ((ei as u64) << 38) | ((sub as u64) << 22) | (fi as u64)
    } else {
        u64::MAX
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Clos {
    pub(crate) frame: FrameId,
    pub(crate) sub: LevelSubId,
    pub(crate) body: ExprId,
    pub(crate) typed: bool,
    pub(crate) uses_b0: bool,
}

impl Clos {
    pub(crate) const fn same_key(self, o: Self) -> bool {
        self.frame == o.frame && self.sub == o.sub && self.body == o.body && self.typed == o.typed
    }
}

#[inline(always)]
pub(crate) const fn mk_clos(
    frame: FrameId,
    sub: LevelSubId,
    body: ExprId,
    binder_w0: u32,
    typed: bool,
) -> Clos {
    let uses_b0 = (binder_w0 & ((FLAG_BODY_B0 as u32) << 4)) != 0;
    Clos {
        frame,
        sub,
        body,
        typed,
        uses_b0,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Head {
    Local(u32),
    Const(NameId, LevelSliceId),
    Proj(NameId, u32, ValId),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ValView {
    Sort(LevelId),
    NatSmall(u64),
    NatBig(u32),
    Str(u32),
    Pi(ValId, Clos),
    Lam(ExprId, Clos),
    Neu(Head, u32, u32),
}

#[repr(C, align(16))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ValRaw(pub(crate) [u64; 2]);

const _: () = assert!(core::mem::size_of::<ValRaw>() == 16);

impl ValRaw {
    pub(crate) const fn binder(tag: u64, d: u32, c: Clos) -> Self {
        let lo = ((c.sub as u64) << 5)
            | (if c.uses_b0 { 16 } else { 0 })
            | (if c.typed { 8 } else { 0 })
            | tag;
        Self([((d as u64) << 32) | lo, pack_u64(c.frame, c.body)])
    }
    pub(crate) const fn decode_clos(w0: u64, w1: u64) -> Clos {
        Clos {
            frame: (w1 >> 32) as u32,
            sub: (w0 as u32) >> 5,
            body: w1 as u32,
            typed: (w0 & 8) != 0,
            uses_b0: (w0 & 16) != 0,
        }
    }
}

#[derive(Clone, Copy, Debug)]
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

#[derive(Clone, Copy, Debug)]
pub(crate) struct FrameNode(
    pub(crate) u32,
    pub(crate) u32,
    pub(crate) u32,
    pub(crate) u32,
);

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct OpenPinMark {
    pub(crate) raws: usize,
    pub(crate) spines: usize,
    pub(crate) projs: usize,
    pub(crate) frames: usize,
    pub(crate) frames_buf: usize,
    pub(crate) locals: usize,
}

#[repr(align(256))]
#[derive(Debug, Default)]
pub(crate) struct ValTier {
    pub(crate) raws: Vec<ValRaw>,
    pub(crate) memos: Vec<ValMemo>,
    pub(crate) rigid_fps: Vec<u32>,
    pub(crate) spines: Vec<ValId>,
    pub(crate) projs: Vec<(NameId, u32, ValId)>,
    pub(crate) frames: Vec<FrameNode>,
    pub(crate) frames_buf: Vec<ValId>,
}

impl ValTier {
    pub(crate) fn push_raw(&mut self, raw: ValRaw) -> u32 {
        let id = self.raws.len() as u32;
        self.raws.push(raw);
        self.memos.push(EMPTY_MEMO);
        self.rigid_fps.push(0);
        id
    }
    pub(crate) fn used_bytes(&self) -> usize {
        self.raws.len() * 36
            + self.frames.len() * 16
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
        self.frames.clear();
        self.frames.shrink_to(32_768);
        self.frames_buf.clear();
        self.frames_buf.shrink_to(65_536);
    }
}

/// Passive dual-tier semantic value store (`Tier 0` closed, `Tier 1` open).
#[derive(Debug, Default)]
pub struct ValBank {
    pub(crate) tiers: [ValTier; 2],
    pub(crate) locals: Vec<(u32, ValId, ValId)>,
    pub(crate) nats: Vec<NatLit>,
}

impl ValBank {
    /// Creates a new [`ValBank`] pre-populated with `Sort(0)`, `Sort(1)`, and `0..4096` `Nat` sentinels.
    pub fn new() -> Self {
        let mut b = Self::default();
        let c = &mut b.tiers[0];
        c.raws.reserve(SENTINEL_VALS + 1024);
        c.memos.reserve(SENTINEL_VALS + 1024);
        c.rigid_fps.reserve(SENTINEL_VALS + 1024);
        c.frames.push(FrameNode(0, 0, 0, 0));
        c.push_raw(ValRaw([(LEVEL_ZERO as u64) << 32, 0]));
        c.push_raw(ValRaw([(LEVEL_ONE as u64) << 32, 0]));
        for n in 0..SMALL_NAT_CAP {
            c.push_raw(ValRaw([VT_NATS, n]));
        }
        b
    }
}

const fn can_memo(v: ValId, target: ValId) -> bool {
    is_open_id(v) || !is_open_id(target)
}

#[inline(always)]
pub(crate) fn push_val(b: &mut ValBank, v: ValRaw, open: bool) -> ValId {
    tag_open_id(b.tiers[usize::from(open)].push_raw(v), open)
}

#[inline(always)]
pub(crate) fn val_raw(b: &ValBank, v: ValId) -> ValRaw {
    b.tiers[tier_of_id(v)].raws[raw_idx(v)]
}

#[inline(always)]
pub(crate) fn rigid_fp(b: &ValBank, id: ValId) -> u32 {
    b.tiers[tier_of_id(id)].rigid_fps[raw_idx(id)]
}

#[inline(always)]
pub(crate) fn set_rigid_fp(b: &mut ValBank, id: ValId, fp: u32) {
    b.tiers[tier_of_id(id)].rigid_fps[raw_idx(id)] = fp;
}

#[inline(always)]
pub(crate) fn decode_val(b: &ValBank, id: ValId) -> ValView {
    let tier = &b.tiers[tier_of_id(id)];
    let [w0, w1] = tier.raws[raw_idx(id)].0;
    let hi = (w0 >> 32) as u32;
    match w0 & 7 {
        VT_SORT => ValView::Sort(hi),
        VT_NATS => ValView::NatSmall(w1),
        VT_NATB => ValView::NatBig(hi),
        VT_STR => ValView::Str(hi),
        VT_PI => ValView::Pi(hi, ValRaw::decode_clos(w0, w1)),
        VT_LAM => ValView::Lam(hi, ValRaw::decode_clos(w0, w1)),
        _ => {
            let len = (w0 as u32) >> 5;
            match (w0 >> 3) & 3 {
                0 => ValView::Neu(Head::Local(hi), w1 as u32, len),
                1 => ValView::Neu(Head::Const(hi, (w1 >> 32) as u32), w1 as u32, len),
                _ => {
                    let (s, i, x) = tier.projs[hi as usize];
                    ValView::Neu(Head::Proj(s, i, x), w1 as u32, len)
                }
            }
        }
    }
}

#[inline(always)]
pub(crate) fn val_memo(b: &ValBank, id: ValId) -> ValMemo {
    b.tiers[tier_of_id(id)].memos[raw_idx(id)]
}

#[inline(always)]
pub(crate) fn set_whnf_core(b: &mut ValBank, v: ValId, r: ValId) {
    if can_memo(v, r) {
        b.tiers[tier_of_id(v)].memos[raw_idx(v)].whnf_core = r;
    }
}

#[inline(always)]
pub(crate) fn set_whnf(b: &mut ValBank, v: ValId, r: ValId) {
    if can_memo(v, r) {
        b.tiers[tier_of_id(v)].memos[raw_idx(v)].whnf = r;
    }
}

#[inline(always)]
pub(crate) fn set_unfold(b: &mut ValBank, v: ValId, r: ValId) {
    if r == NONE - 1 || can_memo(v, r) {
        b.tiers[tier_of_id(v)].memos[raw_idx(v)].unfold = r;
    }
}

#[inline(always)]
pub(crate) fn set_ty_if_none(b: &mut ValBank, v: ValId, t: ValId) {
    if can_memo(v, t) {
        let m = &mut b.tiers[tier_of_id(v)].memos[raw_idx(v)];
        if m.ty == NONE {
            m.ty = t;
        }
    }
}

#[inline(always)]
pub(crate) fn set_ty_checked(b: &mut ValBank, v: ValId, pt: ValId, checked: bool) {
    if can_memo(v, pt) {
        let m = &mut b.tiers[tier_of_id(v)].memos[raw_idx(v)];
        let cb = checked || (m.ty != NONE && (m.ty & CHECKED_BIT) != 0);
        m.ty = pt | if cb { CHECKED_BIT } else { 0 };
    }
}

#[inline(always)]
pub(crate) fn val_spine(b: &ValBank, st: u32, len: u32) -> &[ValId] {
    let s = raw_idx(st);
    &b.tiers[tier_of_id(st)].spines[s..s + len as usize]
}

#[inline(always)]
pub(crate) fn val_spine_at(b: &ValBank, pos: usize) -> ValId {
    b.tiers[(pos >> 30) & 1].spines[pos & (IDX_MASK as usize)]
}

#[inline(always)]
pub(crate) fn is_irred(b: &ValBank, v: ValId) -> bool {
    let w0 = val_raw(b, v).0[0];
    (w0 & 7) != VT_NEU || ((w0 & 24) == 0 && b.locals[(w0 >> 32) as usize].2 == NONE)
}

pub(crate) fn bare_local_ty(b: &ValBank, v: ValId) -> Option<ValId> {
    let w0 = val_raw(b, v).0[0];
    ((w0 & 31) == VT_NEU && ((w0 as u32) >> 5) == 0).then(|| b.locals[(w0 >> 32) as usize].1)
}

pub(crate) fn open_used_bytes(b: &ValBank) -> usize {
    b.tiers[1].used_bytes() + b.locals.len() * 12
}

pub(crate) fn val_used_bytes(b: &ValBank) -> usize {
    b.tiers[0].used_bytes() + b.tiers[1].used_bytes() + b.locals.len() * 12 + b.nats.len() * 48
}

pub(crate) fn open_mark(b: &ValBank) -> OpenPinMark {
    let o = &b.tiers[1];
    OpenPinMark {
        raws: o.raws.len(),
        spines: o.spines.len(),
        projs: o.projs.len(),
        frames: o.frames.len(),
        frames_buf: o.frames_buf.len(),
        locals: b.locals.len(),
    }
}

pub(crate) fn truncate_open(b: &mut ValBank, m: OpenPinMark) {
    let o = &mut b.tiers[1];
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
    o.frames.truncate(m.frames);
    o.frames.shrink_to(m.frames.max(32_768));
    o.frames_buf.truncate(m.frames_buf);
    o.frames_buf.shrink_to(m.frames_buf.max(65_536));
    b.locals.truncate(m.locals);
    b.locals.shrink_to(m.locals.max(16_384));
}

pub(crate) fn reset_open(b: &mut ValBank) {
    b.tiers[1].clear_open();
    b.locals.clear();
    b.locals.shrink_to(16_384);
}

pub(crate) fn reset_val_bank(b: &mut ValBank) {
    let c = &mut b.tiers[0];
    c.raws.truncate(SENTINEL_VALS);
    c.memos.truncate(SENTINEL_VALS);
    c.memos.fill(EMPTY_MEMO);
    c.rigid_fps.truncate(SENTINEL_VALS);
    c.spines.clear();
    c.projs.clear();
    c.frames.truncate(1);
    c.frames_buf.clear();
    reset_open(b);
    b.nats.clear();
}

#[inline(always)]
pub(crate) fn hc_val(b: &mut ValBank, it: &mut [[IdTable; 3]; 2], v: ValRaw, open: bool) -> ValId {
    let (t, h) = (usize::from(open), hash_u64_pair(v.0[0], v.0[1]));
    let raw = it[t][0].intern_in(
        &mut b.tiers[t],
        h,
        |tier, id| tier.raws[id as usize] == v,
        |tier| tier.push_raw(v),
    );
    tag_open_id(raw, open)
}

#[cold]
#[inline(never)]
fn alloc_neu(
    b: &mut ValBank,
    open: bool,
    head: Head,
    tw0: u64,
    (st1, len1): (u32, u32),
    sp2: &[ValId],
) -> u32 {
    let (t, n) = (usize::from(open), len1 as usize + sp2.len());
    let st = if n == 0 {
        tag_open_id(0, open)
    } else {
        let s = b.tiers[t].spines.len() as u32;
        if len1 != 0 {
            let (t1, i1) = (tier_of_id(st1), raw_idx(st1));
            if t1 == t {
                b.tiers[t].spines.extend_from_within(i1..i1 + len1 as usize);
            } else {
                let (lo, hi) = b.tiers.split_at_mut(1);
                hi[0]
                    .spines
                    .extend_from_slice(&lo[0].spines[i1..i1 + len1 as usize]);
            }
        }
        b.tiers[t].spines.extend_from_slice(sp2);
        tag_open_id(s, open)
    };
    let tier = &mut b.tiers[t];
    let enc = match head {
        Head::Local(_) => ValRaw([tw0, st as u64]),
        Head::Const(_, ls) => ValRaw([tw0, pack_u64(ls, st)]),
        Head::Proj(s, i, x) => {
            let pid = tier.projs.len() as u64;
            tier.projs.push((s, i, x));
            ValRaw([(pid << 32) | tw0, st as u64])
        }
    };
    tier.push_raw(enc)
}

#[inline(always)]
fn neu_tw0_and_hash(head: Head, open_base: bool, s1: &[ValId], s2: &[ValId]) -> (u64, bool, u64) {
    let (m, n) = (s1.len(), s1.len() + s2.len());
    let lbits = (n as u64) << 5;
    let (tw0, seed) = match head {
        Head::Local(li) => {
            let w = ((li as u64) << 32) | lbits | VT_NEU;
            (w, w)
        }
        Head::Const(c, ls) => {
            let w = ((c as u64) << 32) | lbits | 8 | VT_NEU;
            (w, w ^ ((ls as u64) << 19))
        }
        Head::Proj(s, i, x) => (
            lbits | 16 | VT_NEU,
            pack_u64(s, i) ^ ((x as u64) << 17) ^ lbits,
        ),
    };
    let (open, h) = if n <= 4 {
        let mut a = [0u32; 4];
        a[..m].copy_from_slice(s1);
        a[m..n].copy_from_slice(s2);
        let ob = open_base || is_open_id(a[0] | a[1] | a[2] | a[3]);
        let hv = match n {
            0 => mix64(seed),
            1 => hash_u64_pair(seed, a[0] as u64),
            2 => hash_u64_pair(seed, pack_u64(a[0], a[1])),
            3 => hash_u64_pair(hash_u64_pair(seed, pack_u64(a[0], a[1])), a[2] as u64),
            _ => hash_u64_pair(
                hash_u64_pair(seed, pack_u64(a[0], a[1])),
                pack_u64(a[2], a[3]),
            ),
        };
        (ob, hv)
    } else {
        (
            open_base || slice_has_open(s2),
            hash_u32_pair_slices(seed, s1, s2),
        )
    };
    (tw0, open, h)
}

pub(crate) fn mk_neu_in(
    b: &mut ValBank,
    it: &mut [[IdTable; 3]; 2],
    (head, open_base): (Head, bool),
    (st1, len1): (u32, u32),
    sp2: &[ValId],
    ind_arity: Option<usize>,
) -> (ValId, bool, bool) {
    let (m, n) = (len1 as usize, len1 as usize + sp2.len());
    let s1 = if len1 == 0 {
        &[]
    } else {
        val_spine(b, st1, len1)
    };
    let (tw0, open, h) = neu_tw0_and_hash(head, open_base, s1, sp2);
    let t = usize::from(open);
    if let Some(hit) = it[t][1].find_id(h, |sid| {
        let [w0, w1] = b.tiers[t].raws[sid as usize].0;
        let h_ok = match head {
            Head::Local(_) => w0 == tw0,
            Head::Const(_, ls) => w0 == tw0 && (w1 >> 32) as u32 == ls,
            Head::Proj(s, i, x) => {
                (w0 as u32) == (tw0 as u32) && b.tiers[t].projs[(w0 >> 32) as usize] == (s, i, x)
            }
        };
        h_ok && if n == 0 {
            true
        } else if m == 0 {
            val_spine(b, w1 as u32, n as u32) == sp2
        } else {
            let sl = val_spine(b, w1 as u32, n as u32);
            &sl[..m] == val_spine(b, st1, len1) && &sl[m..] == sp2
        }
    }) {
        return (tag_open_id(hit, open), open, true);
    }
    let id = alloc_neu(b, open, head, tw0, (st1, len1), sp2);
    let vid = tag_open_id(id, open);
    if let (Head::Const(cname, _), Some(ar)) = (head, ind_arity)
        && ar == n
    {
        let st = (b.tiers[t].raws[id as usize].0[1] as u32) as usize;
        let (mut rfp, mut ok) = (
            mix64(0x94D0_49BB_1331_11EB ^ pack_u64(cname, n as u32)),
            true,
        );
        for k in 0..n {
            let afp = rigid_fp(b, val_spine_at(b, st + k));
            if afp == 0 {
                ok = false;
                break;
            }
            rfp = hash_u64_pair(rfp, u64::from(afp));
        }
        if ok {
            set_rigid_fp(b, vid, (rfp as u32) | 1);
        }
    }
    it[t][1].insert_unique(h, id);
    (vid, open, false)
}
