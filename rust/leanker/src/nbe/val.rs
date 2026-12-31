// SPDX-License-Identifier: BSD-2-Clause

//! Dual-tier NbE value representation, closures, environments, and open-bit projections.

use crate::nbe::memo::{LevelSliceId, LevelSubId};
use crate::syntax::expr::{ExprId, FLAG_BODY_B0};
use crate::syntax::{LEVEL_ONE, LEVEL_ZERO, LevelId, NameId, NatLit};

const OPEN_BIT: u32 = 1 << 30;

/// Whether a value or environment handle belongs to the open tier.
#[inline(always)]
pub(crate) const fn is_open(value: u32) -> bool {
    value & OPEN_BIT != 0
}

/// The tag bits for the requested value tier.
#[inline(always)]
pub(crate) const fn open_tag(open: bool) -> u32 {
    if open { OPEN_BIT } else { 0 }
}

/// Projects a tier-tagged value, environment, or spine handle into `(tier, index)`.
#[inline(always)]
pub(crate) const fn tier_index(handle: u32) -> (usize, usize) {
    (((handle >> 30) & 1) as usize, (handle & IDX_MASK) as usize)
}

pub(crate) type ValId = u32;
pub(crate) type ValEnvId = u32;

pub(crate) const NONE: u32 = u32::MAX;
pub(crate) const CHECKED_BIT: u32 = 1 << 31;
const IDX_MASK: u32 = 0x3FFF_FFFF;
pub(crate) const FVAR_UID_BIT: u32 = 1 << 31;
pub(crate) const DERIVE_UID_BIT: u32 = 1 << 30;
pub(crate) const VENV_FRAME: u32 = 1 << 31;
pub(crate) const DUMMY_VAL: ValId = 0;
pub(crate) const SORT1_VAL: ValId = 1;
pub(crate) const NAT0_VAL: ValId = 2;
pub(crate) const SMALL_NAT_CAP: u64 = 4096;
pub(crate) const SENTINEL_VALS: usize = 2 + SMALL_NAT_CAP as usize;
pub(crate) const EMPTY_VENV: ValEnvId = 0;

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
pub(crate) const fn pack_open(e: ExprId, sub: LevelSubId, env: ValEnvId) -> u64 {
    let ei = ((env & IDX_MASK) << 1) | ((env >> 30) & 1);
    if ((e >> 26) | (sub >> 16) | (ei >> 22)) == 0 {
        ((e as u64) << 38) | ((sub as u64) << 22) | (ei as u64)
    } else {
        u64::MAX
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Clo {
    pub(crate) env: ValEnvId,
    pub(crate) sub: LevelSubId,
    pub(crate) body: ExprId,
    pub(crate) typed: bool,
    pub(crate) uses_b0: bool,
}

impl Clo {
    #[inline(always)]
    pub(crate) const fn from_binder(
        env: ValEnvId,
        sub: LevelSubId,
        body: ExprId,
        binder_w0: u32,
        typed: bool,
    ) -> Self {
        Self {
            env,
            sub,
            body,
            typed,
            uses_b0: (binder_w0 & ((FLAG_BODY_B0 as u32) << 4)) != 0,
        }
    }
    #[inline(always)]
    pub(crate) const fn same_key(self, o: Self) -> bool {
        self.env == o.env && self.sub == o.sub && self.body == o.body && self.typed == o.typed
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Head {
    Local(u32),
    Const(NameId, LevelSliceId),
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
pub(crate) struct ValEnvNode(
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
    pub(crate) venvs: Vec<ValEnvNode>,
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
pub(crate) struct ValBank {
    pub(crate) tiers: [ValTier; 2],
    pub(crate) locals: Vec<(u32, ValId, ValId)>,
    pub(crate) nats: Vec<NatLit>,
}

impl ValBank {
    pub(crate) fn new() -> Self {
        let mut b = Self::default();
        let c = &mut b.tiers[0];
        c.raws.reserve(SENTINEL_VALS + 1024);
        c.memos.reserve(SENTINEL_VALS + 1024);
        c.rigid_fps.reserve(SENTINEL_VALS + 1024);
        c.venvs.push(ValEnvNode(0, 0, 0, 0));
        c.push_raw(ValRaw([(LEVEL_ZERO as u64) << 32, 0]));
        c.push_raw(ValRaw([(LEVEL_ONE as u64) << 32, 0]));
        for n in 0..SMALL_NAT_CAP {
            c.push_raw(ValRaw([VT_NATS, n]));
        }
        b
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
        self.tiers[tier_index(id).0].rigid_fps[tier_index(id).1]
    }

    #[inline(always)]
    pub(crate) fn set_rigid_fp(&mut self, id: ValId, fp: u32) {
        self.tiers[tier_index(id).0].rigid_fps[tier_index(id).1] = fp;
    }

    #[inline(always)]
    pub(crate) fn decode(&self, id: ValId) -> Val {
        let (t, idx) = tier_index(id);
        let tier = &self.tiers[t];
        let [w0, w1] = tier.raws[idx].0;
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
        self.tiers[tier_index(id).0].memos[tier_index(id).1]
    }

    #[inline(always)]
    pub(crate) fn set_whnf_core(&mut self, v: ValId, r: ValId) {
        if Self::can_memo(v, r) {
            self.tiers[tier_index(v).0].memos[tier_index(v).1].whnf_core = r;
        }
    }

    #[inline(always)]
    pub(crate) fn set_whnf(&mut self, v: ValId, r: ValId) {
        if Self::can_memo(v, r) {
            self.tiers[tier_index(v).0].memos[tier_index(v).1].whnf = r;
        }
    }

    #[inline(always)]
    pub(crate) fn set_unfold(&mut self, v: ValId, r: ValId) {
        if r == NONE - 1 || Self::can_memo(v, r) {
            self.tiers[tier_index(v).0].memos[tier_index(v).1].unfold = r;
        }
    }

    #[inline(always)]
    pub(crate) fn set_ty_if_none(&mut self, v: ValId, t: ValId) {
        if Self::can_memo(v, t) {
            let m = &mut self.tiers[tier_index(v).0].memos[tier_index(v).1];
            if m.ty == NONE {
                m.ty = t;
            }
        }
    }

    #[inline(always)]
    pub(crate) fn set_ty_checked(&mut self, v: ValId, pt: ValId, checked: bool) {
        if Self::can_memo(v, pt) {
            let m = &mut self.tiers[tier_index(v).0].memos[tier_index(v).1];
            let cb = checked || (m.ty != NONE && (m.ty & CHECKED_BIT) != 0);
            m.ty = pt | if cb { CHECKED_BIT } else { 0 };
        }
    }

    #[inline(always)]
    pub(crate) fn spine(&self, st: u32, len: u32) -> &[ValId] {
        let (t, s) = tier_index(st);
        &self.tiers[t].spines[s..s + len as usize]
    }

    #[inline(always)]
    pub(crate) fn spine_at(&self, pos: usize) -> ValId {
        self.tiers[(pos >> 30) & 1].spines[pos & (IDX_MASK as usize)]
    }

    #[inline(always)]
    pub(crate) fn venv_node(&self, env: ValEnvId) -> ValEnvNode {
        self.tiers[tier_index(env).0].venvs[tier_index(env).1]
    }

    #[inline(always)]
    pub(crate) fn frame_at(&self, env: ValEnvId, pos: u32) -> ValId {
        self.tiers[tier_index(env).0].frames_buf[pos as usize]
    }

    #[inline(always)]
    pub(crate) fn frame_slice(&self, env: ValEnvId, st: u32, len: u32) -> &[ValId] {
        &self.tiers[tier_index(env).0].frames_buf[st as usize..(st + len) as usize]
    }

    #[inline(always)]
    pub(crate) fn env_size(&self, env: ValEnvId) -> usize {
        let ValEnvNode(_, b, base, meta) = self.venv_node(env);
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
    pub(crate) fn venv_get(&self, env: ValEnvId, mut idx: u32) -> Option<ValId> {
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
    pub(crate) fn adv_venv(&self, cur: &mut ValEnvId, at: &mut u32, bit: u32) -> Option<ValId> {
        loop {
            (*cur != EMPTY_VENV).then_some(())?;
            let ValEnvNode(a, b, base, meta) = self.venv_node(*cur);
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
        self.tiers[tier_index(v).0].raws[tier_index(v).1]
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

    pub(crate) fn same_env(&self, mut a: ValEnvId, mut b: ValEnvId, fuel: &mut u32) -> bool {
        loop {
            if a == b {
                return true;
            }
            let ValEnvNode(aa, ab, _, am) = self.venv_node(a);
            let ValEnvNode(ba, bb, _, bm) = self.venv_node(b);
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
