// SPDX-License-Identifier: BSD-2-Clause

//! Allocation-free byte scanners for canonical `lean4export` NDJSON `"ie"` lines
//! during Pass-1 dependency extraction and Pass-2 cone materialization.

use crate::syntax::NameId;

pub(super) const LET_EXTRA_TAG: u32 = 0x8000_0000;
pub(super) const CONST_REF_TAG: u32 = 0x4000_0000;
pub(super) const TAG_HI_MASK: u32 = 0xC000_0000;
pub(super) const NONE_IE: u32 = u32::MAX;

#[inline]
pub(super) fn get_bit(bits: &[u64], idx: u32) -> bool {
    let word = (idx as usize) >> 6;
    word < bits.len() && ((bits[word] >> (idx & 63)) & 1) != 0
}

#[inline]
fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

/// Returns `true` when `line` cannot possibly materialize a marked `keep_ie` node in Pass 2.
#[inline]
pub(super) fn unmarked_ie_line(line: &[u8], keep_ie: &[u64]) -> bool {
    const IE_KEY: &[u8] = &[34, b'i', b'e', 34, b':'];
    const STR_KEY: &[u8] = &[34, b's', b't', b'r', b'V', b'a', b'l', 34];
    let Some(pos) = find_subslice(line, IE_KEY) else {
        return true;
    };
    if find_subslice(line, STR_KEY).is_some() {
        return false;
    }
    let mut i = pos + 5;
    while i < line.len() && line[i] == b' ' {
        i += 1;
    }
    let start = i;
    let mut id = 0u32;
    while i < line.len() && line[i].is_ascii_digit() {
        let Some(next) = id
            .checked_mul(10)
            .and_then(|v| v.checked_add((line[i] - b'0') as u32))
        else {
            return false;
        };
        id = next;
        i += 1;
    }
    i > start && !get_bit(keep_ie, id)
}

pub(super) struct Pass1IeTables<'a> {
    pub(super) name_map: &'a [NameId],
    pub(super) ie_edges: &'a mut Vec<[u32; 2]>,
    pub(super) ie_ax_mask: &'a mut Vec<u32>,
    pub(super) ax_masks: &'a [u32],
    pub(super) track_ax: bool,
}

#[inline(always)]
fn eat_pat(s: &[u8], pos: &mut usize, pat: &[u8]) -> bool {
    let rem = &s[*pos..];
    if rem.len() < pat.len() {
        return false;
    }
    for i in 0..pat.len() {
        let want = if pat[i] == b'\'' { 34 } else { pat[i] };
        if rem[i] != want {
            return false;
        }
    }
    *pos += pat.len();
    true
}

#[inline(always)]
fn read_dec_u32(s: &[u8], pos: &mut usize) -> Option<u32> {
    let i0 = *pos;
    if i0 >= s.len() || !s[i0].is_ascii_digit() {
        return None;
    }
    if s[i0] == b'0' && i0 + 1 < s.len() && s[i0 + 1].is_ascii_digit() {
        return None;
    }
    let mut val = 0u32;
    let mut i = i0;
    while i < s.len() && s[i].is_ascii_digit() {
        val = val.checked_mul(10)?.checked_add((s[i] - b'0') as u32)?;
        i += 1;
    }
    *pos = i;
    Some(val)
}

#[inline(always)]
fn read_dec_u64(s: &[u8], pos: &mut usize) -> Option<u64> {
    let i0 = *pos;
    if i0 >= s.len() || !s[i0].is_ascii_digit() {
        return None;
    }
    if s[i0] == b'0' && i0 + 1 < s.len() && s[i0 + 1].is_ascii_digit() {
        return None;
    }
    let mut val = 0u64;
    let mut i = i0;
    while i < s.len() && s[i].is_ascii_digit() {
        val = val.checked_mul(10)?.checked_add((s[i] - b'0') as u64)?;
        i += 1;
    }
    *pos = i;
    Some(val)
}

#[inline(always)]
fn eat_binder_kind(s: &[u8], pos: &mut usize) -> bool {
    eat_pat(s, pos, b"default'")
        || eat_pat(s, pos, b"implicit'")
        || eat_pat(s, pos, b"strictImplicit'")
        || eat_pat(s, pos, b"instImplicit'")
}

#[inline(always)]
fn mask_at(ie_ax_mask: &[u32], raw: u32) -> u32 {
    ie_ax_mask.get(raw as usize).copied().unwrap_or(0)
}

/// Scans canonical single-line `lean4export` `"ie"` records directly without `JsonCursor`.
/// Returns `false` for non-canonical or non-`"ie"` lines so the general cursor handles them.
#[inline]
pub(super) fn scan_pass1_canonical_ie(line: &[u8], t: &mut Pass1IeTables<'_>) -> bool {
    let mut s = line;
    while let Some(&b'\n' | &b'\r') = s.last() {
        s = &s[..s.len() - 1];
    }
    if s.len() < 14 || s[0] != b'{' {
        return false;
    }
    let mut p = 0usize;
    let (id, edge, mask) = if eat_pat(s, &mut p, b"{'app':{'arg':") {
        let Some(a) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if !eat_pat(s, &mut p, b",'fn':") {
            return false;
        }
        let Some(f) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if !eat_pat(s, &mut p, b"},'ie':") {
            return false;
        }
        let Some(id) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if p + 1 != s.len() || s[p] != b'}' {
            return false;
        }
        let m = if t.track_ax {
            mask_at(t.ie_ax_mask, f) | mask_at(t.ie_ax_mask, a)
        } else {
            0
        };
        (id, [f, a], m)
    } else if eat_pat(s, &mut p, b"{'const':{'name':") {
        let Some(rn) = read_dec_u64(s, &mut p) else {
            return false;
        };
        let Some(&nid) = t.name_map.get(rn as usize) else {
            return false;
        };
        if rn == 0 || !eat_pat(s, &mut p, b",'us':[") {
            return false;
        }
        if p < s.len() && s[p] == b']' {
            p += 1;
        } else {
            loop {
                if read_dec_u64(s, &mut p).is_none() || p >= s.len() {
                    return false;
                }
                if s[p] == b',' {
                    p += 1;
                } else if s[p] == b']' {
                    p += 1;
                    break;
                } else {
                    return false;
                }
            }
        }
        if !eat_pat(s, &mut p, b"},'ie':") {
            return false;
        }
        let Some(id) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if p + 1 != s.len() || s[p] != b'}' {
            return false;
        }
        let m = if t.track_ax {
            t.ax_masks.get(nid as usize).copied().unwrap_or(0)
        } else {
            0
        };
        (id, [CONST_REF_TAG | nid, NONE_IE], m)
    } else if eat_pat(s, &mut p, b"{'forallE':{'binderInfo':'") {
        if !eat_binder_kind(s, &mut p) || !eat_pat(s, &mut p, b",'body':") {
            return false;
        }
        let Some(b) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if !eat_pat(s, &mut p, b",'name':") || read_dec_u64(s, &mut p).is_none() {
            return false;
        }
        if !eat_pat(s, &mut p, b",'type':") {
            return false;
        }
        let Some(ty) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if !eat_pat(s, &mut p, b"},'ie':") {
            return false;
        }
        let Some(id) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if p + 1 != s.len() || s[p] != b'}' {
            return false;
        }
        let m = if t.track_ax {
            mask_at(t.ie_ax_mask, ty) | mask_at(t.ie_ax_mask, b)
        } else {
            0
        };
        (id, [ty, b], m)
    } else if eat_pat(s, &mut p, b"{'bvar':") {
        if read_dec_u32(s, &mut p).is_none() || !eat_pat(s, &mut p, b",'ie':") {
            return false;
        }
        let Some(id) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if p + 1 != s.len() || s[p] != b'}' {
            return false;
        }
        (id, [NONE_IE, NONE_IE], 0)
    } else if eat_pat(s, &mut p, b"{'ie':") {
        let Some(id) = read_dec_u32(s, &mut p) else {
            return false;
        };
        if eat_pat(s, &mut p, b",'sort':") {
            if read_dec_u64(s, &mut p).is_none() || p + 1 != s.len() || s[p] != b'}' {
                return false;
            }
            (id, [NONE_IE, NONE_IE], 0)
        } else if eat_pat(s, &mut p, b",'lam':{'binderInfo':'") {
            if !eat_binder_kind(s, &mut p) || !eat_pat(s, &mut p, b",'body':") {
                return false;
            }
            let Some(b) = read_dec_u32(s, &mut p) else {
                return false;
            };
            if !eat_pat(s, &mut p, b",'name':") || read_dec_u64(s, &mut p).is_none() {
                return false;
            }
            if !eat_pat(s, &mut p, b",'type':") {
                return false;
            }
            let Some(ty) = read_dec_u32(s, &mut p) else {
                return false;
            };
            if p + 2 != s.len() || s[p] != b'}' || s[p + 1] != b'}' {
                return false;
            }
            let m = if t.track_ax {
                mask_at(t.ie_ax_mask, ty) | mask_at(t.ie_ax_mask, b)
            } else {
                0
            };
            (id, [ty, b], m)
        } else {
            return false;
        }
    } else {
        return false;
    };

    let idx = id as usize;
    if idx >= t.ie_edges.len() {
        t.ie_edges.resize(idx + 1, [NONE_IE, NONE_IE]);
        if t.track_ax {
            t.ie_ax_mask.resize(idx + 1, 0);
        }
    }
    t.ie_edges[idx] = edge;
    if t.track_ax {
        t.ie_ax_mask[idx] = mask;
    }
    true
}
