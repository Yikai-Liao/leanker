// SPDX-License-Identifier: BSD-2-Clause

//! Allocation-free byte scanners for canonical `lean4export` NDJSON `"ie"` lines
//! during Pass-1 causal-cone dependency extraction and Pass-2 cone materialization.

use crate::level::NameId;

/// High-bit tag marking a side-table `letE` triple index inside Pass-1 edge slots.
pub const LET_EXTRA_TAG: u32 = 0x8000_0000;
/// High-bit tag marking a direct `NameId` constant reference inside Pass-1 edge slots.
pub const CONST_REF_TAG: u32 = 0x4000_0000;
/// Combined 2-bit tag mask reserved on Pass-1 edge and `"ie"` node indices.
pub const TAG_HI_MASK: u32 = 0xC000_0000;
/// Sentinel indicating an empty Pass-1 outgoing edge slot.
pub const NONE_IE: u32 = u32::MAX;

/// Tests bit `idx` inside a packed 64-bit word bitset (`keep_ie`).
#[inline]
pub fn get_bit(bits: &[u64], idx: u32) -> bool {
    let word = (idx as usize) >> 6;
    word < bits.len() && ((bits[word] >> (idx & 63)) & 1) != 0
}

#[inline]
fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

/// Returns `true` when `line` cannot materialize a marked `keep_ie` expression node in Pass 2.
///
/// Lines containing `"strVal"` always return `false` so string literals carrying `"\"ie\":"`
/// substrings are parsed conservatively through `JsonCursor`.
#[inline]
pub fn unmarked_ie_line(line: &[u8], keep_ie: &[u64]) -> bool {
    const IE_KEY: &[u8] = b"\"ie\":";
    const STR_KEY: &[u8] = b"\"strVal\"";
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

/// Mutable Pass-1 dependency and axiom-taint tables populated while streaming NDJSON `"ie"` lines.
pub struct Pass1IeTables<'a> {
    /// Raw NDJSON `"in"` index -> interned [`NameId`] table.
    pub name_map: &'a [NameId],
    /// Outgoing expression/constant dependency pair per raw `"ie"` index.
    pub ie_edges: &'a mut Vec<[u32; 2]>,
    /// Transitive axiom bitmask per raw `"ie"` index (populated when `track_ax` is set).
    pub ie_ax_mask: &'a mut Vec<u32>,
    /// Axiom bitmask indexed by [`NameId`].
    pub ax_masks: &'a [u32],
    /// Whether transitive axiom bitmasks are being tracked during Pass 1.
    pub track_ax: bool,
}

#[inline(always)]
fn eat_pat(s: &[u8], pos: &mut usize, pat: &[u8]) -> bool {
    let rem = &s[*pos..];
    if rem.len() < pat.len() {
        return false;
    }
    for i in 0..pat.len() {
        let want = if pat[i] == b'\'' { b'"' } else { pat[i] };
        if rem[i] != want {
            return false;
        }
    }
    *pos += pat.len();
    true
}

#[inline(always)]
fn read_untagged_u32(s: &[u8], pos: &mut usize) -> Option<u32> {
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
    if (val & TAG_HI_MASK) != 0 {
        return None;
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
///
/// Returns `false` for non-canonical or non-`"ie"` lines (such as `"in"`, `"il"`, `"letE"`,
/// `"proj"`, literals, or arbitrary key ordering) so the caller falls back to full JSON parsing.
#[inline]
pub fn scan_pass1_canonical_ie(line: &[u8], t: &mut Pass1IeTables<'_>) -> bool {
    let mut s = line;
    while let Some(&b'\n' | &b'\r') = s.last() {
        s = &s[..s.len() - 1];
    }
    if s.len() < 14 || s[0] != b'{' {
        return false;
    }
    let mut p = 0usize;
    let (id, edge, mask) = if eat_pat(s, &mut p, b"{'app':{'arg':") {
        let Some(a) = read_untagged_u32(s, &mut p) else {
            return false;
        };
        if !eat_pat(s, &mut p, b",'fn':") {
            return false;
        }
        let Some(f) = read_untagged_u32(s, &mut p) else {
            return false;
        };
        if !eat_pat(s, &mut p, b"},'ie':") {
            return false;
        }
        let Some(id) = read_untagged_u32(s, &mut p) else {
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
        if rn == 0 || (nid & TAG_HI_MASK) != 0 || !eat_pat(s, &mut p, b",'us':[") {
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
        let Some(id) = read_untagged_u32(s, &mut p) else {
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
        let Some(b) = read_untagged_u32(s, &mut p) else {
            return false;
        };
        if !eat_pat(s, &mut p, b",'name':") || read_dec_u64(s, &mut p).is_none() {
            return false;
        }
        if !eat_pat(s, &mut p, b",'type':") {
            return false;
        }
        let Some(ty) = read_untagged_u32(s, &mut p) else {
            return false;
        };
        if !eat_pat(s, &mut p, b"},'ie':") {
            return false;
        }
        let Some(id) = read_untagged_u32(s, &mut p) else {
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
        if read_untagged_u32(s, &mut p).is_none() || !eat_pat(s, &mut p, b",'ie':") {
            return false;
        }
        let Some(id) = read_untagged_u32(s, &mut p) else {
            return false;
        };
        if p + 1 != s.len() || s[p] != b'}' {
            return false;
        }
        (id, [NONE_IE, NONE_IE], 0)
    } else if eat_pat(s, &mut p, b"{'ie':") {
        let Some(id) = read_untagged_u32(s, &mut p) else {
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
            let Some(b) = read_untagged_u32(s, &mut p) else {
                return false;
            };
            if !eat_pat(s, &mut p, b",'name':") || read_dec_u64(s, &mut p).is_none() {
                return false;
            }
            if !eat_pat(s, &mut p, b",'type':") {
                return false;
            }
            let Some(ty) = read_untagged_u32(s, &mut p) else {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn get_bit_and_unmarked_ie_line_preserve_str_literals() {
        let mut keep = vec![0u64; 2];
        keep[0] |= 1u64 << 5;
        keep[1] |= 1u64 << (70 - 64);

        assert!(get_bit(&keep, 5));
        assert!(get_bit(&keep, 70));
        assert!(!get_bit(&keep, 6));
        assert!(!get_bit(&keep, 200));

        assert!(!unmarked_ie_line(br#"{"ie":5,"sort":0}"#, &keep));
        assert!(unmarked_ie_line(br#"{"ie":6,"sort":0}"#, &keep));
        assert!(unmarked_ie_line(
            br#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            &keep
        ));
        assert!(!unmarked_ie_line(
            br#"{"ie":6,"lit":{"strVal":"\"ie\":6"}}"#,
            &keep
        ));
    }

    #[test]
    fn scan_pass1_canonical_ie_extracts_edges_and_axiom_masks() {
        let name_map: Vec<NameId> = vec![0, 3, 7];
        let mut ax_masks = vec![0u32; 8];
        ax_masks[3] = 0b001;
        ax_masks[7] = 0b100;

        let mut ie_edges = Vec::new();
        let mut ie_ax_mask = Vec::new();
        let mut tbl = Pass1IeTables {
            name_map: &name_map,
            ie_edges: &mut ie_edges,
            ie_ax_mask: &mut ie_ax_mask,
            ax_masks: &ax_masks,
            track_ax: true,
        };

        assert!(scan_pass1_canonical_ie(br#"{"ie":0,"sort":0}"#, &mut tbl));
        assert!(scan_pass1_canonical_ie(br#"{"bvar":0,"ie":1}"#, &mut tbl));
        assert!(scan_pass1_canonical_ie(
            br#"{"const":{"name":1,"us":[]},"ie":2}"#,
            &mut tbl
        ));
        assert!(scan_pass1_canonical_ie(
            br#"{"const":{"name":2,"us":[1,2]},"ie":3}"#,
            &mut tbl
        ));
        assert!(scan_pass1_canonical_ie(
            br#"{"app":{"arg":3,"fn":2},"ie":4}"#,
            &mut tbl
        ));
        assert!(scan_pass1_canonical_ie(
            br#"{"forallE":{"binderInfo":"implicit","body":4,"name":1,"type":0},"ie":5}"#,
            &mut tbl
        ));
        assert!(scan_pass1_canonical_ie(
            br#"{"ie":6,"lam":{"binderInfo":"default","body":1,"name":1,"type":3}}"#,
            &mut tbl
        ));

        assert_eq!(tbl.ie_edges[0], [NONE_IE, NONE_IE]);
        assert_eq!(tbl.ie_edges[1], [NONE_IE, NONE_IE]);
        assert_eq!(tbl.ie_edges[2], [CONST_REF_TAG | 3, NONE_IE]);
        assert_eq!(tbl.ie_edges[3], [CONST_REF_TAG | 7, NONE_IE]);
        assert_eq!(tbl.ie_edges[4], [2, 3]);
        assert_eq!(tbl.ie_edges[5], [0, 4]);
        assert_eq!(tbl.ie_edges[6], [3, 1]);

        assert_eq!(tbl.ie_ax_mask[2], 0b001);
        assert_eq!(tbl.ie_ax_mask[3], 0b100);
        assert_eq!(tbl.ie_ax_mask[4], 0b101);
        assert_eq!(tbl.ie_ax_mask[5], 0b101);
        assert_eq!(tbl.ie_ax_mask[6], 0b100);

        // Non-canonical, non-`ie`, and tag-colliding indices must fall back (`false`).
        assert!(!scan_pass1_canonical_ie(
            br#"{"in":1,"str":{"pre":0,"str":"P"}}"#,
            &mut tbl
        ));
        assert!(!scan_pass1_canonical_ie(
            br#"{"bvar":0,"ie":1073741824}"#,
            &mut tbl
        ));
        assert!(!scan_pass1_canonical_ie(
            br#"{"const":{"name":99,"us":[]},"ie":7}"#,
            &mut tbl
        ));
    }
}
