// SPDX-License-Identifier: BSD-2-Clause

//! Pure 10-tag closed De Bruijn expression DAG ([`ExprBank`]) (`Stratum 0`).
//!
//! # Architecture & Soundness Invariants
//! - Strict 10-tag closed CIC syntax (`BVar`, `Sort`, `Const`, `App`, `Lam`, `Pi`, `Let`,
//!   `NatVal`, `StrVal`, `Proj`) with zero free-variable tags and zero upward dependencies.
//! - [`ExprBank`] is a single-tier, `'static`, `Arc`-free permanent store whose valid [`ExprId`]s
//!   keep bit 31 cleared (`<= 0x7FFF_FFFF`) and support `O(|delta|)` [`rewind_exprs`] rollback.
//! - [`WfExpr`] is a capability token witnessing an in-bounds closed 10-tag [`ExprId`] with
//!   `loose_bvar_range == 0`; only `syntax/{expr,theory}.rs` may call `mint_wf_expr`.

use stria::{FlatMap, FlatSet, InternTable, hash_u64_pair};

use crate::syntax::level::{LevelBank, LevelId, LevelMut, LevelRead, level_has_param, subst_level};
use crate::syntax::name::NameId;
use crate::syntax::nat::NatLit;

/// Identifier of a 10-tag closed De Bruijn expression node (`bit 31 == 0` in [`ExprBank`]).
pub type ExprId = u32;

pub(crate) const MAX_EXPR_ID: u32 = 0x7FFF_FFFF;
pub(crate) const MAX_PACKED_RANGE: u32 = 0x00FF_FFFF;
pub(crate) const FLAG_HAS_LEVEL_PARAM: u8 = 1 << 1;
pub(crate) const FLAG_BODY_B0: u8 = 1 << 2;
const FL_LP: u8 = FLAG_HAS_LEVEL_PARAM;

pub(crate) const TAG_BVAR: u8 = 0;
pub(crate) const TAG_SORT: u8 = 2;
pub(crate) const TAG_CONST: u8 = 3;
pub(crate) const TAG_APP: u8 = 4;
pub(crate) const TAG_LAM: u8 = 5;
pub(crate) const TAG_PI: u8 = 6;
pub(crate) const TAG_LET: u8 = 7;
pub(crate) const TAG_NAT: u8 = 8;
pub(crate) const TAG_STR: u8 = 9;
pub(crate) const TAG_PROJ: u8 = 10;

/// Compact 8-byte `(start, len)` slice descriptor into an expression store buffer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BankSlice<T>(u32, u32, core::marker::PhantomData<fn() -> T>);

impl<T> BankSlice<T> {
    /// Constructs a slice descriptor from raw `(start, len)` coordinates.
    pub const fn from_raw(start: u32, len: u32) -> Self {
        Self(start, len, core::marker::PhantomData)
    }
    /// Raw starting element offset.
    pub const fn start_raw(self) -> u32 {
        self.0
    }
    /// Slice element count.
    pub const fn len(self) -> usize {
        self.1 as usize
    }
    /// Returns `true` when `len == 0`.
    pub const fn is_empty(self) -> bool {
        self.1 == 0
    }
}

/// Binder annotation (`default`, `implicit`, `strictImplicit`, `instImplicit`).
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinderInfo {
    /// Explicit `(x : A)`.
    Default = 0,
    /// Implicit `{x : A}`.
    Implicit = 1,
    /// Strict implicit `{{x : A}}`.
    StrictImplicit = 2,
    /// Typeclass instance `[x : A]`.
    InstImplicit = 3,
}

/// Pure 10-tag De Bruijn structural view of an interned [`ExprId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExprView {
    /// Bound De Bruijn index `#bvar` (`0` = innermost binder).
    BVar(u32),
    /// Universe `Sort u`.
    Sort(LevelId),
    /// Global constant `c.{u_1, ...}`.
    Const(NameId, BankSlice<LevelId>),
    /// Application `f a`.
    App(ExprId, ExprId),
    /// Lambda `fun (x : ty) => body`.
    Lam(NameId, BinderInfo, ExprId, ExprId),
    /// Dependent product `forall (x : ty), body`.
    Pi(NameId, BinderInfo, ExprId, ExprId),
    /// Let-binding `let x : ty := val; body`.
    Let(NameId, ExprId, ExprId, ExprId),
    /// Native natural number literal slot.
    NatVal(u32),
    /// Native UTF-8 string literal slot.
    StrVal(u32),
    /// Structure projection `struct_expr.idx` on `struct_name`.
    Proj(NameId, u32, ExprId),
}

/// Sealed capability token witnessing a closed 10-tag De Bruijn [`ExprId`] (`loose_bvar_range == 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WfExpr(ExprId);

impl WfExpr {
    /// Underlying validated closed [`ExprId`].
    pub const fn id(self) -> ExprId {
        self.0
    }
}

/// Validates that `id` is an in-bounds closed 10-tag De Bruijn term in `bank`.
pub(crate) fn mint_wf_expr(bank: &ExprBank, id: ExprId) -> Option<WfExpr> {
    ((id as usize) < bank.len() && loose_bvar_range(bank, id) == 0).then_some(WfExpr(id))
}

#[repr(C, align(16))]
#[derive(Clone, Copy, Debug)]
pub(crate) struct ExprEntry {
    pub(crate) w0: u32,
    pub(crate) w1: u32,
    pub(crate) w2: u32,
    pub(crate) w3: u32,
}

const _: () = assert!(core::mem::size_of::<ExprEntry>() == 16);

pub(crate) fn pack_entry(tag: u8, fl: u8, range: u32, [w1, w2, w3]: [u32; 3]) -> ExprEntry {
    let w0 = (tag as u32) | (((fl & 0xF) as u32) << 4) | (range.min(MAX_PACKED_RANGE) << 8);
    ExprEntry { w0, w1, w2, w3 }
}

pub(crate) fn hash_const(name: NameId, us: &[LevelId]) -> u64 {
    let seed = hash_u64_pair(TAG_CONST as u64, name as u64);
    us.iter().fold(seed, |a, &u| hash_u64_pair(a, u as u64))
}

impl ExprEntry {
    pub(crate) const fn tag(self) -> u8 {
        (self.w0 & 0xF) as u8
    }
    pub(crate) const fn flags(self) -> u8 {
        ((self.w0 >> 4) & 0xF) as u8
    }
    pub(crate) const fn has_open_slot_tag(tag: u8) -> bool {
        matches!(tag, TAG_APP | TAG_PI | TAG_LAM)
    }
    pub(crate) fn same_non_const(self, o: Self) -> bool {
        (self.tag(), self.w1, self.w2) == (o.tag(), o.w1, o.w2)
            && (Self::has_open_slot_tag(self.tag()) || self.w3 == o.w3)
    }
    pub(crate) fn hash_non_const(self) -> u64 {
        let w3 = u32::from(!Self::has_open_slot_tag(self.tag())) * self.w3;
        let hi = ((self.tag() as u64) << 32) | (w3 as u64);
        hash_u64_pair(hi, ((self.w1 as u64) << 32) | (self.w2 as u64))
    }
    pub(crate) fn hash_in(self, llists: &[LevelId]) -> u64 {
        let st = (self.w2 & MAX_EXPR_ID) as usize;
        if self.tag() == TAG_CONST {
            hash_const(self.w1, &llists[st..st + self.w3 as usize])
        } else {
            self.hash_non_const()
        }
    }
    pub(crate) fn view(self) -> ExprView {
        match self.tag() {
            TAG_BVAR => ExprView::BVar(self.w1),
            TAG_SORT => ExprView::Sort(self.w1),
            TAG_CONST => ExprView::Const(self.w1, BankSlice::from_raw(self.w2, self.w3)),
            TAG_APP => ExprView::App(self.w1, self.w2),
            TAG_LAM => ExprView::Lam(0, BinderInfo::Default, self.w1, self.w2),
            TAG_PI => ExprView::Pi(0, BinderInfo::Default, self.w1, self.w2),
            TAG_LET => ExprView::Let(0, self.w1, self.w2, self.w3),
            TAG_NAT => ExprView::NatVal(self.w1),
            TAG_STR => ExprView::StrVal(self.w1),
            TAG_PROJ => ExprView::Proj(self.w1, self.w2, self.w3),
            _ => unreachable!(),
        }
    }
}

/// Prefix watermark `(nodes, llists, nats, strings, open_apps)` of [`ExprBank`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExprMark(u32, u32, u32, u32, u32);

impl ExprMark {
    /// Recorded permanent expression count at checkpoint time.
    pub const fn nodes_len(self) -> u32 {
        self.0
    }
}

/// Permanent, `'static`, `Arc`-free 10-tag closed De Bruijn syntax store.
#[derive(Clone, Debug, Default)]
pub struct ExprBank {
    pub(crate) entries: Vec<ExprEntry>,
    pub(crate) masks: Vec<u64>,
    pub(crate) llists: Vec<LevelId>,
    pub(crate) intern: InternTable,
    pub(crate) nats: Vec<NatLit>,
    pub(crate) nat_intern: FlatMap<NatLit, u32>,
    pub(crate) strings: Vec<String>,
    pub(crate) str_intern: FlatMap<String, u32>,
    pub(crate) overflow_bvar: FlatMap<ExprId, u32>,
    pub(crate) next_open_app: u32,
    pub(crate) epoch: u64,
    pub(crate) bulk: bool,
    pub(crate) bvar_lut: [u32; 32],
}

impl ExprBank {
    /// Creates an empty [`ExprBank`] with default capacity.
    pub fn new() -> Self {
        Self::with_node_capacity(1024)
    }
    /// Creates an [`ExprBank`] pre-sized for `cap` expression nodes.
    pub fn with_node_capacity(cap: usize) -> Self {
        let (c, mut b) = (cap.max(64), Self::default());
        b.entries.reserve(c);
        b.masks.reserve(c);
        b.llists.reserve((c / 16).max(16));
        if c < 65_536 {
            b.intern = InternTable::with_capacity(c);
        }
        b
    }
    /// Number of permanent expression nodes.
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    /// Returns `true` when zero expressions are present.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    /// Returns `true` when uninterned bulk-import ingestion is active.
    pub fn is_bulk_import(&self) -> bool {
        self.bulk
    }
    /// Monotonic rollback epoch counter incremented on every destructive [`rewind_exprs`].
    pub fn epoch(&self) -> u64 {
        self.epoch
    }
    /// Captures the current watermark for [`rewind_exprs`].
    pub fn mark(&self) -> ExprMark {
        let (a, b) = (self.entries.len() as u32, self.llists.len() as u32);
        let (c, d) = (self.nats.len() as u32, self.strings.len() as u32);
        ExprMark(a, b, c, d, self.next_open_app)
    }
}

fn shift_mask(m: u64, mb: u64) -> u64 {
    if mb == u64::MAX { mb } else { m | (mb >> 1) }
}

#[inline(always)]
fn emit(b: &mut ExprBank, mut cand: ExprEntry, r: u32, mask: u64) -> ExprId {
    let h = if b.bulk { 0 } else { cand.hash_non_const() };
    if !b.bulk {
        ensure_intern_ready(b);
        if let Some(id) = b
            .intern
            .find_id(h, |i| b.entries[i as usize].same_non_const(cand))
        {
            return id;
        }
    }
    if ExprEntry::has_open_slot_tag(cand.tag()) && r != 0 {
        b.next_open_app += 1;
        cand.w3 = b.next_open_app;
    }
    let id = b.entries.len() as u32;
    assert!(id <= MAX_EXPR_ID, "ExprBank capacity exceeded 2^31");
    b.entries.push(cand);
    b.masks.push(mask);
    if r >= MAX_PACKED_RANGE {
        b.overflow_bvar.insert(id, r);
    }
    if !b.bulk {
        b.intern
            .insert_unique(h, id, |i| b.entries[i as usize].hash_non_const());
    }
    id
}

fn ensure_intern_ready(b: &mut ExprBank) {
    if b.intern.is_empty() && !b.entries.is_empty() {
        b.intern = InternTable::with_capacity(b.entries.len());
        for (i, ent) in b.entries.iter().copied().enumerate() {
            let h = ent.hash_in(&b.llists);
            b.intern.insert_unique(h, i as u32, |idx| {
                b.entries[idx as usize].hash_in(&b.llists)
            });
        }
    }
}

/// Toggles uninterned `O(1)` bulk ingestion mode on `bank`.
pub fn set_bulk_import(bank: &mut ExprBank, bulk: bool) {
    bank.bulk = bulk;
}
/// Ensures `bank`'s hash-cons table is populated for subsequent deduplicated lookups.
pub fn ensure_expr_intern(b: &mut ExprBank) {
    b.bulk = false;
    ensure_intern_ready(b);
}
/// Rewinds [`ExprBank`] back to `mark` in `O(|delta|)` without tombstones.
pub fn rewind_exprs(b: &mut ExprBank, mark: ExprMark) {
    if b.mark() == mark {
        return;
    }
    (b.epoch, b.next_open_app) = (b.epoch + 1, mark.4);
    let tn = mark.0 as usize;
    if !b.intern.is_empty() {
        for id in (tn..b.entries.len()).rev() {
            let h = b.entries[id].hash_in(&b.llists);
            let _ = b.intern.remove_id(h, id as u32);
        }
    }
    for id in tn..b.entries.len() {
        let _ = b.overflow_bvar.remove(&(id as u32));
    }
    b.entries.truncate(tn);
    b.masks.truncate(tn);
    b.llists.truncate(mark.1 as usize);
    for nl in b.nats.drain(mark.2 as usize..) {
        let _ = b.nat_intern.remove(&nl);
    }
    for st in b.strings.drain(mark.3 as usize..) {
        let _ = b.str_intern.remove(&st);
    }
}

/// Projects `id` into its 10-tag [`ExprView`].
pub fn expr_view(b: &ExprBank, id: ExprId) -> ExprView {
    b.entries[id as usize].view()
}
/// Resolves a universe argument slice from `bank`.
pub fn expr_level_slice(b: &ExprBank, s: BankSlice<LevelId>) -> &[LevelId] {
    let st = s.start_raw() as usize;
    &b.llists[st..st + s.len()]
}
/// Resolves an interned [`NatLit`] slot from `bank`.
pub fn expr_nat(b: &ExprBank, id: u32) -> &NatLit {
    &b.nats[id as usize]
}
/// Resolves an interned UTF-8 string slot from `bank`.
pub fn expr_str(b: &ExprBank, id: u32) -> &str {
    &b.strings[id as usize]
}
/// Smallest `k` such that every loose `BVar(i)` in `id` satisfies `i < k`.
#[inline(always)]
pub fn loose_bvar_range(b: &ExprBank, id: ExprId) -> u32 {
    let r = b.entries[id as usize].w0 >> 8;
    if r < MAX_PACKED_RANGE {
        return r;
    }
    b.overflow_bvar.get(&id).copied().unwrap_or(r)
}
/// Exact 63-bit free `BVar` mask when all referenced `BVar`s through `id` are `< 63`.
pub fn bvar_mask63(b: &ExprBank, id: ExprId) -> Option<u64> {
    Some(b.masks[id as usize]).filter(|&m| m != u64::MAX)
}
/// Returns `true` if `id` mentions any universe parameter.
pub fn expr_has_level_param(b: &ExprBank, id: ExprId) -> bool {
    (b.entries[id as usize].flags() & FL_LP) != 0
}
/// Unwinds curried applications `f a_0 ... a_{n-1}` into `out` (left-to-right).
pub fn unfold_apps(b: &ExprBank, mut e: ExprId, out: &mut Vec<ExprId>) -> ExprId {
    let base = out.len();
    while b.entries[e as usize].tag() == TAG_APP {
        let ent = b.entries[e as usize];
        (e, _) = (ent.w1, out.push(ent.w2));
    }
    out[base..].reverse();
    e
}

/// Interns a [`NatLit`] literal expression.
pub fn intern_nat_expr(b: &mut ExprBank, n: NatLit) -> ExprId {
    let nid = b.nat_intern.get(&n).copied().unwrap_or_else(|| {
        let id = b.nats.len() as u32;
        b.nat_intern.insert(n.clone(), id);
        b.nats.push(n);
        id
    });
    emit(b, pack_entry(TAG_NAT, 0, 0, [nid, 0, 0]), 0, 0)
}
/// Interns a UTF-8 string literal expression.
pub fn intern_str_expr(b: &mut ExprBank, s: &str) -> ExprId {
    let sid = b.str_intern.get(s).copied().unwrap_or_else(|| {
        let (id, owned) = (b.strings.len() as u32, s.to_owned());
        b.str_intern.insert(owned.clone(), id);
        b.strings.push(owned);
        id
    });
    emit(b, pack_entry(TAG_STR, 0, 0, [sid, 0, 0]), 0, 0)
}
/// Constructs `BVar(idx)`.
pub fn mk_bvar(b: &mut ExprBank, idx: u32) -> ExprId {
    if !b.bulk && idx < 32 {
        let c = b.bvar_lut[idx as usize] as usize;
        if c < b.entries.len() && (b.entries[c].tag(), b.entries[c].w1) == (TAG_BVAR, idx) {
            return c as u32;
        }
    }
    let r = idx.saturating_add(1);
    let m = if idx < 63 { 1u64 << idx } else { u64::MAX };
    let id = emit(b, pack_entry(TAG_BVAR, 0, r, [idx, 0, 0]), r, m);
    if idx < 32 {
        b.bvar_lut[idx as usize] = id;
    }
    id
}
/// Constructs `Sort(u)` with a precomputed `has_param` flag.
pub fn mk_sort_known(b: &mut ExprBank, hp: bool, u: LevelId) -> ExprId {
    let e = pack_entry(TAG_SORT, u8::from(hp) * FL_LP, 0, [u, 0, 0]);
    emit(b, e, 0, 0)
}
/// Constructs `Sort(u)`.
pub fn mk_sort(b: &mut ExprBank, lvls: &impl LevelRead, u: LevelId) -> ExprId {
    mk_sort_known(b, level_has_param(lvls, u), u)
}
/// Constructs `Const(name, us)` with a precomputed `has_param` flag.
pub fn mk_const_known(b: &mut ExprBank, hp: bool, name: NameId, us: &[LevelId]) -> ExprId {
    let h = if b.bulk { 0 } else { hash_const(name, us) };
    if !b.bulk {
        ensure_intern_ready(b);
        if let Some(id) = b.intern.find_id(h, |i| {
            let (e, st) = (b.entries[i as usize], b.entries[i as usize].w2 as usize);
            (e.tag(), e.w1, e.w3 as usize) == (TAG_CONST, name, us.len())
                && &b.llists[st..st + us.len()] == us
        }) {
            return id;
        }
    }
    let st = u32::from(!us.is_empty()) * (b.llists.len() as u32);
    let fl = u8::from(hp) * FL_LP;
    b.llists.extend_from_slice(us);
    let e = pack_entry(TAG_CONST, fl, 0, [name, st, us.len() as u32]);
    let id = b.entries.len() as u32;
    assert!(id <= MAX_EXPR_ID, "ExprBank capacity exceeded 2^31");
    b.entries.push(e);
    b.masks.push(0);
    if !b.bulk {
        b.intern
            .insert_unique(h, id, |i| b.entries[i as usize].hash_in(&b.llists));
    }
    id
}
/// Constructs `Const(name, us)`.
pub fn mk_const(b: &mut ExprBank, lvls: &impl LevelRead, name: NameId, us: &[LevelId]) -> ExprId {
    mk_const_known(b, us.iter().any(|&u| level_has_param(lvls, u)), name, us)
}
/// Constructs `App(f, a)`.
pub fn mk_app(b: &mut ExprBank, f: ExprId, a: ExprId) -> ExprId {
    let fl = (b.entries[f as usize].flags() | b.entries[a as usize].flags()) & FL_LP;
    let r = loose_bvar_range(b, f).max(loose_bvar_range(b, a));
    let e = pack_entry(TAG_APP, fl, r, [f, a, 0]);
    emit(b, e, r, b.masks[f as usize] | b.masks[a as usize])
}
/// Constructs curried `f a_0 ... a_{n-1}`.
pub fn mk_app_many(b: &mut ExprBank, mut f: ExprId, args: &[ExprId]) -> ExprId {
    for &a in args {
        f = mk_app(b, f, a);
    }
    f
}
pub(crate) fn mk_bin(b: &mut ExprBank, tag: u8, ty: ExprId, body: ExprId) -> ExprId {
    let [et, eb] = [ty, body].map(|x| b.entries[x as usize]);
    let [mt, mb] = [ty, body].map(|x| b.masks[x as usize]);
    let b0 = u8::from((eb.w0 >> 8) != 0 && (mb & 1) != 0) * FLAG_BODY_B0;
    let r = loose_bvar_range(b, ty).max(loose_bvar_range(b, body).saturating_sub(1));
    let fl = ((et.flags() | eb.flags()) & FL_LP) | b0;
    let e = pack_entry(tag, fl, r, [ty, body, 0]);
    emit(b, e, r, shift_mask(mt, mb))
}
/// Constructs `Lam(name, bi, ty, body)`.
pub fn mk_lam(b: &mut ExprBank, _n: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
    mk_bin(b, TAG_LAM, ty, body)
}
/// Constructs `Pi(name, bi, ty, body)`.
pub fn mk_pi(b: &mut ExprBank, _n: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
    mk_bin(b, TAG_PI, ty, body)
}
/// Constructs `Let(name, ty, val, body)`.
pub fn mk_let(b: &mut ExprBank, _n: NameId, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
    let [et, ev, eb] = [ty, val, body].map(|x| b.entries[x as usize]);
    let [mt, mv, mb] = [ty, val, body].map(|x| b.masks[x as usize]);
    let [rt, rv, rb] = [ty, val, body].map(|x| loose_bvar_range(b, x));
    let fl = (et.flags() | ev.flags() | eb.flags()) & FL_LP;
    let r = rt.max(rv).max(rb.saturating_sub(1));
    let e = pack_entry(TAG_LET, fl, r, [ty, val, body]);
    emit(b, e, r, shift_mask(mt | mv, mb))
}
/// Constructs `Proj(struct_name, idx, expr)`.
pub fn mk_proj(b: &mut ExprBank, sname: NameId, idx: u32, expr: ExprId) -> ExprId {
    let fl = b.entries[expr as usize].flags() & FL_LP;
    let (r, m) = (loose_bvar_range(b, expr), b.masks[expr as usize]);
    emit(b, pack_entry(TAG_PROJ, fl, r, [sname, idx, expr]), r, m)
}

enum DagOp<'a, L> {
    Inst(&'a [ExprId]),
    Lift(u32),
    Subst(&'a mut L, &'a [NameId], &'a [LevelId]),
}

/// Lean `instantiate_rev(e, subst)`: `BVar(0)` maps to `subst.last()`.
pub fn instantiate_rev(b: &mut ExprBank, e: ExprId, s: &[ExprId]) -> ExprId {
    fold_dag::<LevelBank>(b, e, 0, &mut DagOp::Inst(s))
}
/// Shifts loose `BVar(i)` with `i >= from` up by `amount`.
pub fn lift_loose_bvars(b: &mut ExprBank, e: ExprId, from: u32, amt: u32) -> ExprId {
    fold_dag::<LevelBank>(b, e, from, &mut DagOp::Lift(amt))
}
/// Substitutes universe parameters `ps[i] := us[i]` across `e`.
pub fn subst_expr_levels(
    b: &mut ExprBank,
    l: &mut impl LevelMut,
    e: ExprId,
    ps: &[NameId],
    us: &[LevelId],
) -> ExprId {
    assert_eq!(ps.len(), us.len(), "subst_expr_levels arity mismatch");
    fold_dag(b, e, 0, &mut DagOp::Subst(l, ps, us))
}

fn eval_leaf<L: LevelMut>(b: &mut ExprBank, op: &mut DagOp<'_, L>, id: ExprId, d: u32) -> ExprId {
    match (op, expr_view(b, id)) {
        (DagOp::Inst(s), ExprView::BVar(i)) if i >= d => {
            match s.len().checked_sub(1 + (i - d) as usize) {
                Some(k) => lift_loose_bvars(b, s[k], 0, d),
                None => mk_bvar(b, i - s.len() as u32),
            }
        }
        (DagOp::Lift(amt), ExprView::BVar(i)) if i >= d => mk_bvar(b, i + *amt),
        (DagOp::Subst(lv, ps, us), ExprView::Sort(u)) => {
            let nu = subst_level(*lv, u, ps, us);
            if nu == u { id } else { mk_sort(b, *lv, nu) }
        }
        (DagOp::Subst(lv, ps, us), ExprView::Const(nm, sl)) => {
            let old = expr_level_slice(b, sl).to_vec();
            let nus: Vec<_> = old.iter().map(|&u| subst_level(*lv, u, ps, us)).collect();
            if nus == old {
                return id;
            }
            mk_const(b, *lv, nm, &nus)
        }
        _ => id,
    }
}

fn fold_dag<L: LevelMut>(b: &mut ExprBank, root: ExprId, d0: u32, op: &mut DagOp<'_, L>) -> ExprId {
    let skip = |b: &ExprBank, id, d, op: &DagOp<'_, L>| match op {
        DagOp::Inst(s) => s.is_empty() || loose_bvar_range(b, id) <= d,
        DagOp::Lift(a) => *a == 0 || loose_bvar_range(b, id) <= d,
        DagOp::Subst(_, ps, _) => ps.is_empty() || !expr_has_level_param(b, id),
    };
    if skip(b, root, d0, op) {
        return root;
    }
    let (mut memo, mut work, mut vals) = (FlatMap::new(), vec![(root, d0, false)], Vec::new());
    while let Some((id, d, post)) = work.pop() {
        let ent = b.entries[id as usize];
        if !post {
            if skip(b, id, d, op) {
                vals.push(id);
            } else if let Some(&m) = memo.get(&(id, d)) {
                vals.push(m);
            } else {
                let nd = d + u32::from(!matches!(op, DagOp::Subst(..)));
                work.push((id, d, true));
                match ent.tag() {
                    TAG_APP => work.extend([(ent.w2, d, false), (ent.w1, d, false)]),
                    TAG_LAM | TAG_PI => work.extend([(ent.w2, nd, false), (ent.w1, d, false)]),
                    TAG_LET => {
                        work.extend([(ent.w3, nd, false), (ent.w2, d, false), (ent.w1, d, false)])
                    }
                    TAG_PROJ => work.push((ent.w3, d, false)),
                    _ => {
                        work.pop();
                        vals.push(eval_leaf(b, op, id, d));
                    }
                }
            }
            continue;
        }
        let (w1, w2, w3, c) = (ent.w1, ent.w2, ent.w3, vals.pop().unwrap());
        let r = match ent.tag() {
            TAG_APP => {
                let f = vals.pop().unwrap();
                if (f, c) == (w1, w2) {
                    id
                } else {
                    mk_app(b, f, c)
                }
            }
            t @ (TAG_LAM | TAG_PI) => {
                let a = vals.pop().unwrap();
                if (a, c) == (w1, w2) {
                    id
                } else {
                    mk_bin(b, t, a, c)
                }
            }
            TAG_LET => {
                let (v, a) = (vals.pop().unwrap(), vals.pop().unwrap());
                if (a, v, c) == (w1, w2, w3) {
                    id
                } else {
                    mk_let(b, 0, a, v, c)
                }
            }
            _ if c == w3 => id,
            _ => mk_proj(b, w1, w2, c),
        };
        memo.insert((id, d), r);
        vals.push(r);
    }
    vals.pop().unwrap()
}

/// Iterative DAG-memoized structural alpha-equivalence over 10-tag De Bruijn terms.
pub fn expr_struct_eq(b: &ExprBank, a: ExprId, c: ExprId) -> bool {
    let (mut stk, mut visits, mut seen) = (vec![(a, c)], 0usize, FlatSet::new());
    while let Some((x, y)) = stk.pop() {
        if x == y || (visits >= 32 && !seen.insert((x, y))) {
            continue;
        }
        visits += 1;
        let (ea, eb) = (b.entries[x as usize], b.entries[y as usize]);
        if ea.tag() != eb.tag() {
            return false;
        }
        match ea.tag() {
            TAG_BVAR | TAG_SORT if ea.w1 == eb.w1 => {}
            TAG_NAT if expr_nat(b, ea.w1) == expr_nat(b, eb.w1) => {}
            TAG_STR if expr_str(b, ea.w1) == expr_str(b, eb.w1) => {}
            TAG_CONST => {
                let ls = |e: ExprEntry| &b.llists[e.w2 as usize..][..e.w3 as usize];
                if (ea.w1, ls(ea)) != (eb.w1, ls(eb)) {
                    return false;
                }
            }
            TAG_APP | TAG_LAM | TAG_PI => stk.extend([(ea.w1, eb.w1), (ea.w2, eb.w2)]),
            TAG_LET => stk.extend([(ea.w1, eb.w1), (ea.w2, eb.w2), (ea.w3, eb.w3)]),
            TAG_PROJ if (ea.w1, ea.w2) == (eb.w1, eb.w2) => stk.push((ea.w3, eb.w3)),
            _ => return false,
        }
    }
    true
}
