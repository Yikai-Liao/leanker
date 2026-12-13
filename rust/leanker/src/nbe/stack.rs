// SPDX-License-Identifier: BSD-2-Clause

//! NbE environment frame chains, relevance pruning, spine unwinding, and compaction (`Stratum 1`).
//!
//! # Architecture & Invariants
//! - Frames represent De Bruijn value environments as hybrid cons-chains (`depth <= 64`) backed by
//!   flat slice frames (`FRAME_SLICE_BIT`) once chain depth reaches 64 or after 64-bit relevance
//!   mask pruning (`trim_frame`).
//! - Tier propagation routes exclusively through `nbe::val` predicates so closed `Tier 0` frames
//!   never reference transient `Tier 1` values.

use stria::{EpochCache, IdTable, hash_u32_pair_slices, hash_u32x2, hash_u64_pair};

use crate::nbe::val::{
    Clos, DUMMY_VAL, FrameId, FrameNode, Head, NONE, VT_LAM, VT_NEU, VT_PI, ValBank, ValId, ValRaw,
    ValTier, ValView, any_open_id, decode_val, is_open_id, pack_u64, raw_idx, same_tier_id,
    tag_open_id, tier_of_id, val_raw, val_spine, val_spine_at,
};
use crate::syntax::expr::{ExprEntry, ExprId, MAX_EXPR_ID, TAG_APP};

/// Sentinel [`FrameId`] (`0`) representing the empty De Bruijn value environment.
pub const EMPTY_FRAME: FrameId = 0;

pub(crate) const FRAME_SLICE_BIT: u32 = 1 << 31;

#[inline(always)]
pub(crate) fn frame_node(b: &ValBank, f: FrameId) -> FrameNode {
    b.tiers[tier_of_id(f)].frames[raw_idx(f)]
}

#[inline(always)]
pub(crate) fn frame_at(b: &ValBank, f: FrameId, pos: u32) -> ValId {
    b.tiers[tier_of_id(f)].frames_buf[pos as usize]
}

#[inline(always)]
pub(crate) fn frame_slice(b: &ValBank, f: FrameId, st: u32, len: u32) -> &[ValId] {
    &b.tiers[tier_of_id(f)].frames_buf[st as usize..(st + len) as usize]
}

pub(crate) fn frame_size(b: &ValBank, f: FrameId) -> usize {
    let FrameNode(_, len_or_tail, base, meta) = frame_node(b, f);
    if (meta & FRAME_SLICE_BIT) != 0 {
        len_or_tail as usize
    } else {
        (meta & 0xFFFF) as usize
            + if base == 0 {
                0
            } else {
                frame_node(b, base).1 as usize
            }
    }
}

#[inline(always)]
pub(crate) fn frame_get(b: &ValBank, f: FrameId, mut idx: u32) -> Option<ValId> {
    let (mut cur, mut nd) = (f, frame_node(b, f));
    if (nd.3 & FRAME_SLICE_BIT) == 0 {
        let d = nd.3 & 0xFFFF;
        if idx < d {
            for _ in 0..idx {
                nd = frame_node(b, nd.1);
            }
            return Some(nd.0);
        }
        (nd.2 != 0).then_some(())?;
        (idx, cur, nd) = (idx - d, nd.2, frame_node(b, nd.2));
    }
    (idx < nd.1).then(|| frame_at(b, cur, nd.0 + idx))
}

pub(crate) fn adv_frame(b: &ValBank, cur: &mut FrameId, at: &mut u32, bit: u32) -> Option<ValId> {
    loop {
        (*cur != EMPTY_FRAME).then_some(())?;
        let FrameNode(a, tail, base, meta) = frame_node(b, *cur);
        if (meta & FRAME_SLICE_BIT) != 0 {
            let off = bit - *at;
            return (off < tail).then(|| frame_at(b, *cur, a + off));
        }
        let d = meta & 0xFFFF;
        if bit - *at >= d {
            (*cur, *at) = (base, *at + d);
        } else {
            let hit = bit == *at;
            (*cur, *at) = (tail, *at + 1);
            if hit {
                return Some(a);
            }
        }
    }
}

pub(crate) fn mk_frame_slice(
    b: &mut ValBank,
    it: &mut [[IdTable; 3]; 2],
    vals: &[ValId],
    open: bool,
) -> FrameId {
    if vals.is_empty() {
        return EMPTY_FRAME;
    }
    let t = usize::from(open);
    let raw = it[t][2].intern_in(
        &mut b.tiers[t],
        hash_u32_pair_slices(30, vals, &[]),
        |tier, id| {
            let FrameNode(a, len, _, m) = tier.frames[id as usize];
            (m & FRAME_SLICE_BIT) != 0 && &tier.frames_buf[a as usize..(a + len) as usize] == vals
        },
        |tier| {
            let st = tier.frames_buf.len() as u32;
            tier.frames_buf.extend_from_slice(vals);
            let id = tier.frames.len() as u32;
            tier.frames
                .push(FrameNode(st, vals.len() as u32, 0, FRAME_SLICE_BIT));
            id
        },
    );
    tag_open_id(raw, open)
}

#[inline(always)]
pub(crate) fn push_frame(
    b: &mut ValBank,
    ec2: &mut [EpochCache<[u32; 2], u32>; 4],
    it: &mut [[IdTable; 3]; 2],
    f: FrameId,
    v: ValId,
) -> FrameId {
    let open = any_open_id(f, v);
    let (slot, h) = (if open { 2 } else { 0 }, hash_u32x2(f, v));
    if let Some(id) = ec2[slot].get_with_hash(h, [f, v]) {
        return id;
    }
    push_frame_miss(b, ec2, it, f, v, (open, slot, h))
}

#[inline(never)]
fn push_frame_miss(
    b: &mut ValBank,
    ec2: &mut [EpochCache<[u32; 2], u32>; 4],
    it: &mut [[IdTable; 3]; 2],
    f: FrameId,
    v: ValId,
    (open, slot, h): (bool, usize, u64),
) -> FrameId {
    let FrameNode(_, _, nbase, meta) = frame_node(b, f);
    let (base, depth) = if (meta & FRAME_SLICE_BIT) == 0 && (meta & 0xFFFF) != 0 {
        (nbase, (meta & 0xFFFF) as u16)
    } else {
        (f, 0)
    };
    let id = if depth >= 64 {
        let (mut vals, mut cur) = (Vec::with_capacity(frame_size(b, f) + 1), f);
        vals.push(v);
        while cur != EMPTY_FRAME {
            let FrameNode(a, tail, _, cm) = frame_node(b, cur);
            if (cm & FRAME_SLICE_BIT) != 0 {
                vals.extend_from_slice(frame_slice(b, cur, a, tail));
                break;
            }
            vals.push(a);
            cur = tail;
        }
        mk_frame_slice(b, it, &vals, open)
    } else {
        let tier = &mut b.tiers[usize::from(open)];
        let raw = tier.frames.len() as u32;
        tier.frames.push(FrameNode(v, f, base, (depth + 1) as u32));
        tag_open_id(raw, open)
    };
    ec2[slot].insert_with_hash(h, [f, v], id);
    id
}

pub(crate) fn trim_frame(
    b: &mut ValBank,
    ec2: &mut [EpochCache<[u32; 2], u32>; 4],
    it: &mut [[IdTable; 3]; 2],
    prunes: &mut EpochCache<(FrameId, u64), FrameId>,
    f: FrameId,
    w0: u32,
    mask: u64,
) -> Option<FrameId> {
    if (w0 >> 8) == 0 || mask == 0 {
        return Some(EMPTY_FRAME);
    }
    if mask == u64::MAX {
        return Some(f);
    }
    if mask == 1 {
        let v0 = frame_get(b, f, 0)?;
        return Some(push_frame(b, ec2, it, EMPTY_FRAME, v0));
    }
    let n = (64 - mask.leading_zeros()) as usize;
    if mask.count_ones() as usize == n
        && frame_size(b, f) == n
        && (frame_node(b, f).3 & 0xFFFF) <= 8
    {
        return Some(f);
    }
    let h = hash_u64_pair(f as u64, mask);
    if let Some(id) = prunes.get_with_hash(h, (f, mask)) {
        return Some(id);
    }
    let (mut buf, mut open, mut rem, mut cur, mut at) = ([DUMMY_VAL; 64], false, mask, f, 0);
    while rem != 0 {
        let bit = rem.trailing_zeros();
        rem &= rem - 1;
        let v = adv_frame(b, &mut cur, &mut at, bit)?;
        buf[bit as usize] = v;
        open |= is_open_id(v);
    }
    let framed = mk_frame_slice(b, it, &buf[..n], open);
    prunes.insert_with_hash(h, (f, mask), framed);
    Some(framed)
}

#[inline(always)]
pub(crate) fn frame_projects(b: &ValBank, a: FrameId, c: FrameId, mask: u64) -> Option<bool> {
    if a == c || mask == 0 {
        return Some(true);
    }
    if mask == u64::MAX {
        return None;
    }
    if (mask & 1) == 0 {
        let (na, nc) = (frame_node(b, a), frame_node(b, c));
        if ((na.3 | nc.3) & FRAME_SLICE_BIT) == 0
            && (na.3 & 0xFFFF) != 0
            && (nc.3 & 0xFFFF) != 0
            && na.1 == nc.1
        {
            return Some(true);
        }
    }
    if (mask & (mask - 1)) == 0 {
        let i = mask.trailing_zeros();
        return Some(frame_get(b, a, i) == frame_get(b, c, i));
    }
    let (mut rem, mut ca, mut aa, mut cc, mut ac) = (mask, a, 0u32, c, 0u32);
    while rem != 0 {
        if ca == cc && aa == ac {
            return Some(true);
        }
        let bit = rem.trailing_zeros();
        rem &= rem - 1;
        if adv_frame(b, &mut ca, &mut aa, bit) != adv_frame(b, &mut cc, &mut ac, bit) {
            return Some(false);
        }
    }
    Some(true)
}

pub(crate) fn template_size(b: &ValBank, v: ValId, count: &mut usize) -> usize {
    if !is_open_id(v) || *count > 256 {
        return *count;
    }
    *count += 1;
    match decode_val(b, v) {
        ValView::Neu(head, st, len) => {
            if let Head::Proj(_, _, sv) = head {
                template_size(b, sv, count);
            }
            for i in 0..len {
                template_size(b, val_spine_at(b, (st + i) as usize), count);
            }
        }
        ValView::Pi(d, c) => {
            if c.body > MAX_EXPR_ID {
                *count = 257;
            }
            template_size(b, d, count);
            *count += frame_size(b, c.frame);
        }
        ValView::Lam(de, c) => {
            if (de | c.body) > MAX_EXPR_ID {
                *count = 257;
            }
            *count += frame_size(b, c.frame);
        }
        ValView::Str(sid) if sid > MAX_EXPR_ID => *count = 257,
        _ => {}
    }
    *count
}

pub(crate) fn same_val(b: &ValBank, a: ValId, c: ValId, fuel: &mut u32) -> bool {
    if a == c {
        return true;
    }
    let (ra, rc) = (val_raw(b, a), val_raw(b, c));
    if same_tier_id(a, c) && ra == rc {
        return true;
    }
    if *fuel == 0 || (ra.0[0] & 7) != (rc.0[0] & 7) {
        return false;
    }
    if (ra.0[0] & 7) == VT_NEU {
        if (ra.0[0] as u32) != (rc.0[0] as u32) {
            return false;
        }
        if (ra.0[0] & 24) != 16
            && (ra.0[0] != rc.0[0] || ((ra.0[0] & 24) == 8 && (ra.0[1] >> 32) != (rc.0[1] >> 32)))
        {
            return false;
        }
    }
    *fuel -= 1;
    match (decode_val(b, a), decode_val(b, c)) {
        (ValView::Neu(ha, sa, la), ValView::Neu(hc, sc, lc)) => {
            la == lc
                && match (ha, hc) {
                    (Head::Local(ia), Head::Local(ic)) => ia == ic,
                    (Head::Const(ca, lsa), Head::Const(cc, lsc)) => (ca, lsa) == (cc, lsc),
                    (Head::Proj(ma, ia, xa), Head::Proj(mc, ic, xc)) => {
                        (ma, ia) == (mc, ic) && same_val(b, xa, xc, fuel)
                    }
                    _ => false,
                }
                && val_spine(b, sa, la)
                    .iter()
                    .zip(val_spine(b, sc, lc))
                    .all(|(&x, &y)| same_val(b, x, y, fuel))
        }
        (ValView::Pi(da, ca), ValView::Pi(dc, cc)) => {
            same_val(b, da, dc, fuel)
                && (ca.body, ca.typed, ca.sub) == (cc.body, cc.typed, cc.sub)
                && same_frame(b, ca.frame, cc.frame, fuel)
        }
        (ValView::Lam(da, ca), ValView::Lam(dc, cc)) => {
            da == dc
                && (ca.body, ca.typed, ca.sub) == (cc.body, cc.typed, cc.sub)
                && same_frame(b, ca.frame, cc.frame, fuel)
        }
        _ => false,
    }
}

pub(crate) fn same_frame(b: &ValBank, mut a: FrameId, mut c: FrameId, fuel: &mut u32) -> bool {
    loop {
        if a == c {
            return true;
        }
        let FrameNode(aa, ab, _, am) = frame_node(b, a);
        let FrameNode(ca, cb, _, cm) = frame_node(b, c);
        if ((am | cm) & FRAME_SLICE_BIT) == 0 && (am & 0xFFFF) != 0 && (cm & 0xFFFF) != 0 {
            if !same_val(b, aa, ca, fuel) {
                return false;
            }
            (a, c) = (ab, cb);
        } else {
            let (sa, sc) = (frame_size(b, a), frame_size(b, c));
            return sa == sc
                && (0..sa as u32).all(|i| {
                    matches!((frame_get(b, a, i), frame_get(b, c, i)), (Some(x), Some(y)) if same_val(b, x, y, fuel))
                });
        }
    }
}

#[inline(always)]
pub(crate) fn collect_app_slice<const N: usize>(
    base_es: &[ExprEntry],
    mut cur: ExprId,
    out: &mut [ExprId; N],
    entry_of: impl Fn(ExprId) -> ExprEntry,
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
        let e = entry_of(cur);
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
    base_es: &[ExprEntry],
    mut c: ExprId,
    entry_of: impl Fn(ExprId) -> ExprEntry,
) -> (ExprId, Vec<ExprId>) {
    let (mut ov, bl) = (Vec::with_capacity(32), base_es.len() as u32);
    loop {
        let ce = if c < bl {
            base_es[c as usize]
        } else {
            entry_of(c)
        };
        if ce.tag() != TAG_APP {
            return (c, ov);
        }
        ov.push(ce.w2);
        c = ce.w1;
    }
}

pub(crate) fn remap_open_frame(
    b: &ValBank,
    dst: &mut ValTier,
    dst_locals: &mut Vec<(u32, ValId, ValId)>,
    maps: (&mut [u32], &mut [u32], &mut [u32]),
    f: FrameId,
) -> FrameId {
    if !is_open_id(f) {
        return f;
    }
    let (vmap, fmap, lmap) = maps;
    let idx = raw_idx(f);
    if fmap[idx] != NONE {
        return fmap[idx];
    }
    let FrameNode(a, tail, base, meta) = b.tiers[1].frames[idx];
    let raw = if (meta & FRAME_SLICE_BIT) != 0 {
        let mut vals = Vec::with_capacity(tail as usize);
        for &v in &b.tiers[1].frames_buf[a as usize..(a + tail) as usize] {
            vals.push(remap_open_template(
                b,
                dst,
                dst_locals,
                (vmap, fmap, lmap),
                v,
            ));
        }
        let st = dst.frames_buf.len() as u32;
        dst.frames_buf.extend_from_slice(&vals);
        let id = dst.frames.len() as u32;
        dst.frames.push(FrameNode(st, tail, 0, FRAME_SLICE_BIT));
        id
    } else {
        let nv = remap_open_template(b, dst, dst_locals, (vmap, fmap, lmap), a);
        let nt = remap_open_frame(b, dst, dst_locals, (vmap, fmap, lmap), tail);
        let nb = if base == 0 {
            0
        } else {
            remap_open_frame(b, dst, dst_locals, (vmap, fmap, lmap), base)
        };
        let id = dst.frames.len() as u32;
        dst.frames.push(FrameNode(nv, nt, nb, meta));
        id
    };
    let out = tag_open_id(raw, true);
    fmap[idx] = out;
    out
}

pub(crate) fn remap_open_template(
    b: &ValBank,
    dst: &mut ValTier,
    dst_locals: &mut Vec<(u32, ValId, ValId)>,
    maps: (&mut [u32], &mut [u32], &mut [u32]),
    v: ValId,
) -> ValId {
    if !is_open_id(v) {
        return v;
    }
    let (vmap, fmap, lmap) = maps;
    let idx = raw_idx(v);
    if vmap[idx] != NONE {
        return vmap[idx];
    }
    let raw = match decode_val(b, v) {
        ValView::Pi(dom, clo) => {
            let nd = remap_open_template(b, dst, dst_locals, (vmap, fmap, lmap), dom);
            let nf = remap_open_frame(b, dst, dst_locals, (vmap, fmap, lmap), clo.frame);
            dst.push_raw(ValRaw::binder(VT_PI, nd, Clos { frame: nf, ..clo }))
        }
        ValView::Lam(de, clo) => {
            let nf = remap_open_frame(b, dst, dst_locals, (vmap, fmap, lmap), clo.frame);
            dst.push_raw(ValRaw::binder(VT_LAM, de, Clos { frame: nf, ..clo }))
        }
        ValView::Neu(head, st, len) => {
            let nhead = match head {
                Head::Const(c, ls) => Head::Const(c, ls),
                Head::Proj(s, i, x) => Head::Proj(
                    s,
                    i,
                    remap_open_template(b, dst, dst_locals, (vmap, fmap, lmap), x),
                ),
                Head::Local(li) => {
                    let nli = if lmap[li as usize] != NONE {
                        lmap[li as usize]
                    } else {
                        let (uid, ty, lv) = b.locals[li as usize];
                        let nty = remap_open_template(b, dst, dst_locals, (vmap, fmap, lmap), ty);
                        let nlv = if lv == NONE {
                            NONE
                        } else {
                            remap_open_template(b, dst, dst_locals, (vmap, fmap, lmap), lv)
                        };
                        let id = dst_locals.len() as u32;
                        dst_locals.push((uid, nty, nlv));
                        lmap[li as usize] = id;
                        id
                    };
                    Head::Local(nli)
                }
            };
            let n = len as usize;
            let nst = if n == 0 {
                tag_open_id(0, true)
            } else {
                let mut args = Vec::with_capacity(n);
                for &a in val_spine(b, st, len) {
                    args.push(remap_open_template(
                        b,
                        dst,
                        dst_locals,
                        (vmap, fmap, lmap),
                        a,
                    ));
                }
                let s = dst.spines.len() as u32;
                dst.spines.extend_from_slice(&args);
                tag_open_id(s, true)
            };
            let lbits = (n as u64) << 5;
            let enc = match nhead {
                Head::Local(li) => ValRaw([((li as u64) << 32) | lbits | VT_NEU, nst as u64]),
                Head::Const(c, ls) => {
                    ValRaw([((c as u64) << 32) | lbits | 8 | VT_NEU, pack_u64(ls, nst)])
                }
                Head::Proj(s, i, x) => {
                    let pid = dst.projs.len() as u64;
                    dst.projs.push((s, i, x));
                    ValRaw([(pid << 32) | lbits | 16 | VT_NEU, nst as u64])
                }
            };
            dst.push_raw(enc)
        }
        _ => return v,
    };
    let out = tag_open_id(raw, true);
    vmap[idx] = out;
    out
}
