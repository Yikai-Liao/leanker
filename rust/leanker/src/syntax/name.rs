// SPDX-License-Identifier: BSD-2-Clause

//! Hierarchical Lean `Name` representation and hash-consed [`NameBank`] (`Stratum 0`).
//!
//! # Invariants
//! - `NameId(0)` ([`ANON_NAME`]) is permanently reserved for the anonymous root `NameView::Anon`.
//! - String segments are packed into a single append-only UTF-8 slab; segment byte lengths are
//!   bounded strictly below `NAME_KIND_NUM` (`u32::MAX - 1`) so kind sentinels never alias lengths.
//! - [`rewind_names`] truncates entries, UTF-8 slab bytes, and `stria::InternTable` slots in
//!   `O(|delta|)` without tombstones.
//! - [`format_name`] walks parent pointers iteratively rather than recursively, guaranteeing
//!   `O(depth)` single-allocation formatting and immunity to stack overflow on deep hierarchies.

use stria::{InternTable, hash_bytes, hash_u64_pair};

/// Identifier of an interned hierarchical `Name` (`0` = [`ANON_NAME`]).
pub type NameId = u32;

/// Root anonymous [`NameId`] (`0`).
pub const ANON_NAME: NameId = 0;

const NAME_KIND_ANON: u32 = u32::MAX;
const NAME_KIND_NUM: u32 = u32::MAX - 1;

/// Single segment view of an interned hierarchical `Name` borrowing from [`NameBank`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameView<'a> {
    /// Root anonymous name (`0`).
    Anon,
    /// String child segment `prefix.seg`.
    Str(NameId, &'a str),
    /// Numeric child segment `prefix.num`.
    Num(NameId, u64),
}

#[derive(Clone, Copy)]
struct NameEntry {
    hash: u64,
    payload: u64,
    pre: NameId,
    kind_len: u32,
}

#[derive(Clone)]
struct NameStore {
    entries: Vec<NameEntry>,
    text: String,
}

/// Passive hash-consed hierarchical `Name` store (`0` is always [`ANON_NAME`]).
#[derive(Clone)]
pub struct NameBank {
    store: NameStore,
    intern: InternTable,
}

impl Default for NameBank {
    fn default() -> Self {
        Self::new()
    }
}

impl core::fmt::Debug for NameBank {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "NameBank(len={})", self.store.entries.len())
    }
}

impl NameBank {
    /// Anonymous root [`NameId`] (`0`).
    pub const ANON: NameId = ANON_NAME;

    /// Creates a new [`NameBank`] pre-seeded with `0 = Anon`.
    pub fn new() -> Self {
        Self::with_capacity(512)
    }

    /// Creates a [`NameBank`] pre-sized for `cap` unique hierarchical names.
    pub fn with_capacity(cap: usize) -> Self {
        let cap = cap.max(16);
        let mut entries = Vec::with_capacity(cap);
        let mut intern = InternTable::with_capacity(cap);
        let h = hash_u64_pair(0, 0);
        entries.push(NameEntry {
            hash: h,
            payload: 0,
            pre: ANON_NAME,
            kind_len: NAME_KIND_ANON,
        });
        intern.insert_unique(h, ANON_NAME, |i| entries[i as usize].hash);
        Self {
            store: NameStore {
                entries,
                text: String::with_capacity(cap.saturating_mul(10)),
            },
            intern,
        }
    }

    /// Total number of interned names (including `0 = Anon`).
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.store.entries.len()
    }

    /// Returns `true` when only the root `Anon` entry is present.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.store.entries.len() <= 1
    }

    /// Captures the current entry watermark for a subsequent [`rewind_names`] rollback.
    #[inline(always)]
    pub fn mark(&self) -> usize {
        self.store.entries.len()
    }
}

/// Projects `id` into its top-level [`NameView`] segment.
#[inline(always)]
pub fn name_view(bank: &NameBank, id: NameId) -> NameView<'_> {
    let e = bank.store.entries[id as usize];
    match e.kind_len {
        NAME_KIND_ANON => NameView::Anon,
        NAME_KIND_NUM => NameView::Num(e.pre, e.payload),
        len => NameView::Str(
            e.pre,
            &bank.store.text[e.payload as usize..e.payload as usize + len as usize],
        ),
    }
}

/// Rewinds any names interned after `mark` in `O(|delta|)` without tombstones.
pub fn rewind_names(bank: &mut NameBank, mark: usize) {
    let target = mark.max(1);
    let mut min_off = bank.store.text.len();
    for id in (target..bank.store.entries.len()).rev() {
        let e = bank.store.entries[id];
        let _ = bank.intern.remove_id(e.hash, id as u32);
        if e.kind_len < NAME_KIND_NUM {
            min_off = min_off.min(e.payload as usize);
        }
    }
    bank.store.entries.truncate(target);
    bank.store.text.truncate(min_off);
}

/// Interns string child segment `pre.seg` into `bank`.
#[inline]
pub fn intern_name_str(bank: &mut NameBank, pre: NameId, seg: &str) -> NameId {
    // SOUNDNESS: Prevent `seg.len() as u32` from colliding with `NAME_KIND_NUM` / `NAME_KIND_ANON`.
    assert!(
        seg.len() < NAME_KIND_NUM as usize,
        "name segment length exceeds u32 sentinel ceiling"
    );
    let h = hash_u64_pair((pre as u64) ^ 1, hash_bytes(seg.as_bytes()));
    let slen = seg.len() as u32;
    bank.intern.intern_in(
        &mut bank.store,
        h,
        |st, i| {
            let e = st.entries[i as usize];
            e.pre == pre
                && e.kind_len == slen
                && &st.text[e.payload as usize..e.payload as usize + slen as usize] == seg
        },
        |st| {
            let off = st.text.len() as u64;
            st.text.push_str(seg);
            let id = st.entries.len() as u32;
            st.entries.push(NameEntry {
                hash: h,
                payload: off,
                pre,
                kind_len: slen,
            });
            id
        },
        |st, i| st.entries[i as usize].hash,
    )
}

/// Interns numeric child segment `pre.num` into `bank`.
#[inline]
pub fn intern_name_num(bank: &mut NameBank, pre: NameId, num: u64) -> NameId {
    let h = hash_u64_pair((pre as u64) ^ 2, num);
    bank.intern.intern_in(
        &mut bank.store,
        h,
        |st, i| {
            let e = st.entries[i as usize];
            e.kind_len == NAME_KIND_NUM && e.pre == pre && e.payload == num
        },
        |st| {
            let id = st.entries.len() as u32;
            st.entries.push(NameEntry {
                hash: h,
                payload: num,
                pre,
                kind_len: NAME_KIND_NUM,
            });
            id
        },
        |st, i| st.entries[i as usize].hash,
    )
}

/// Looks up string child segment `pre.seg` without mutating `bank`.
pub fn lookup_name_str(bank: &NameBank, pre: NameId, seg: &str) -> Option<NameId> {
    if seg.len() >= NAME_KIND_NUM as usize {
        return None;
    }
    let h = hash_u64_pair((pre as u64) ^ 1, hash_bytes(seg.as_bytes()));
    let slen = seg.len() as u32;
    bank.intern.find_id(h, |i| {
        let e = bank.store.entries[i as usize];
        e.pre == pre
            && e.kind_len == slen
            && &bank.store.text[e.payload as usize..e.payload as usize + slen as usize] == seg
    })
}

/// Looks up numeric child segment `pre.num` without mutating `bank`.
pub fn lookup_name_num(bank: &NameBank, pre: NameId, num: u64) -> Option<NameId> {
    let h = hash_u64_pair((pre as u64) ^ 2, num);
    bank.intern.find_id(h, |i| {
        let e = bank.store.entries[i as usize];
        e.kind_len == NAME_KIND_NUM && e.pre == pre && e.payload == num
    })
}

/// Looks up a kernel policy name consisting strictly of non-empty string segments.
pub fn lookup_policy_name(bank: &NameBank, path: &str) -> Option<NameId> {
    path.split('.').try_fold(ANON_NAME, |pre, part| {
        if part.is_empty() {
            None
        } else {
            lookup_name_str(bank, pre, part)
        }
    })
}

/// Looks up a dotted path (matching numeric segments when present, otherwise string segments).
pub fn lookup_dotted_name(bank: &NameBank, dotted: &str) -> Option<NameId> {
    let mut cur = ANON_NAME;
    for part in dotted.split('.').filter(|p| !p.is_empty()) {
        cur = match part
            .parse::<u64>()
            .ok()
            .and_then(|n| lookup_name_num(bank, cur, n))
        {
            Some(id) => id,
            None => lookup_name_str(bank, cur, part)?,
        };
    }
    Some(cur)
}

/// Interns a dotted string path such as `"Nat.add"` into `bank`.
pub fn intern_dotted_name(bank: &mut NameBank, dotted: &str) -> NameId {
    dotted
        .split('.')
        .filter(|p| !p.is_empty())
        .fold(ANON_NAME, |cur, part| intern_name_str(bank, cur, part))
}

/// Formats `id` into human-readable dotted notation iteratively in `O(depth)` time.
pub fn format_name(bank: &NameBank, id: NameId) -> String {
    if id == ANON_NAME {
        return "[anonymous]".to_owned();
    }
    enum Seg<'a> {
        Str(&'a str),
        Num(u64),
    }
    let mut segs = Vec::new();
    let mut byte_cap = 0usize;
    let mut cur = id;
    while cur != ANON_NAME {
        match name_view(bank, cur) {
            NameView::Anon => break,
            NameView::Str(pre, s) => {
                byte_cap += s.len() + 1;
                segs.push(Seg::Str(s));
                cur = pre;
            }
            NameView::Num(pre, n) => {
                byte_cap += 21;
                segs.push(Seg::Num(n));
                cur = pre;
            }
        }
    }
    let mut out = String::with_capacity(byte_cap);
    for (idx, seg) in segs.iter().rev().enumerate() {
        if idx > 0 {
            out.push('.');
        }
        match *seg {
            Seg::Str(s) => out.push_str(s),
            Seg::Num(n) => {
                use core::fmt::Write as _;
                let _ = write!(out, "{n}");
            }
        }
    }
    out
}
