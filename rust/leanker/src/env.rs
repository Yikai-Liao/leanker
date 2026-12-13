// SPDX-License-Identifier: BSD-2-Clause

//! Kernel `Environment`, declaration table, and causal `WfCache`.

use std::sync::Arc;
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};
use stria::{EpochCache, FlatMap, FlatSet, IdTable, WordMap, hash_u32x2, hash_u64_pair, mix64};

pub(crate) use crate::nbe::{
    APP_MEMO_CAP, APP_MEMO_MASK, MONO_CONST_CAP, MONO_CONST_MASK, MonoConstSlot, OpenAppSlot,
};
use crate::nbe::{
    CHECKED_BIT, DUMMY_VAL, EMPTY_LEVELS, FrameId, Head, ID_LEVEL_SUB, LevelSliceId, LevelSubId,
    LevelSubTable, NAT0_VAL, NONE, OpenPinMark, SEEN_PI_WORDS, SENTINEL_VALS, SMALL_NAT_CAP,
    SORT1_VAL, VT_NATB, VT_NATS, VT_NEU, VT_SORT, ValBank, ValId, ValRaw, ValTier, ValView,
    apply_level_sub, clear_const_level_slices, decode_val, hc_val, intern_level_1, is_open_id,
    mk_neu_in, open_mark, open_used_bytes, pack_u64, probe_const_level_slice, push_frame, push_val,
    remap_open_template, reset_level_subs, reset_open, reset_val_bank, set_rigid_fp,
    strip_motive_level, subst_const_level_slice, template_size, truncate_open, val_memo, val_raw,
    val_spine, val_spine_at, val_used_bytes,
};
use crate::perf::TcCounters;
use crate::syntax::expr::{
    ExprEntry, FLAG_BODY_B0, FLAG_HAS_LEVEL_PARAM, MAX_EXPR_ID, MAX_PACKED_RANGE, TAG_APP,
    TAG_BVAR, TAG_CONST, TAG_LAM, TAG_LET, TAG_NAT, TAG_PI, TAG_PROJ, TAG_SORT, TAG_STR,
    hash_const, mint_wf_expr, mk_bin, pack_entry,
};
use crate::syntax::{
    BankSlice, BinderInfo, ExprBank, ExprId, ExprMark, ExprView, LEVEL_ONE, LEVEL_ZERO, LevelBank,
    LevelId, LevelMark, LevelMut, LevelRead, LevelScratch, NameBank, NameId, NameView, NatLit,
    NatOp, WfExpr, allowed_level_param_mask, bvar_mask63, check_level_params, ensure_expr_intern,
    expr_level_slice, expr_nat, expr_str, expr_struct_eq, expr_view, format_name,
    intern_dotted_name, intern_nat_expr, intern_str_expr, level_has_param, level_is_always_nonzero,
    level_param_mask, loose_bvar_range, merge_level_scratch, mk_app, mk_bvar, mk_const, mk_let,
    mk_proj, mk_sort, name_view, nat_pred, reset_level_scratch, rewind_exprs, rewind_levels,
    rewind_names, set_bulk_import, subst_level, sync_level_scratch_base, unfold_apps,
};

/// Thread-local free-variable identifier used strictly inside open typechecking / tactic scopes.
pub type FVarId = u32;

pub(crate) const OPEN_EXPR_BIT: u32 = 0x8000_0000;
pub(crate) const TAG_FVAR: u8 = 1;
pub(crate) const FLAG_HAS_FVAR: u8 = 1 << 0;

/// Read-only projection of an expression node inside [`TcExprs`] (10 closed tags + `FVar`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenExprView {
    /// Bound de Bruijn variable `BVar(idx)`.
    BVar(u32),
    /// Scoped free variable `FVar(id)` active inside a [`ScopedTcSession`] or [`crate::tc::TypeChecker`].
    FVar(FVarId),
    /// Universe sort `Sort(u)`.
    Sort(LevelId),
    /// Global constant reference `Const(name, levels)`.
    Const(NameId, BankSlice<LevelId>),
    /// Curried application `App(fn, arg)`.
    App(ExprId, ExprId),
    /// Lambda binder `Lam(name, binder_info, domain, body)`.
    Lam(NameId, BinderInfo, ExprId, ExprId),
    /// Dependent product `Pi(name, binder_info, domain, body)`.
    Pi(NameId, BinderInfo, ExprId, ExprId),
    /// Local definition `Let(name, ty, val, body)`.
    Let(NameId, ExprId, ExprId, ExprId),
    /// Interned natural literal `NatVal(nat_id)`.
    NatVal(u32),
    /// Interned UTF-8 string literal `StrVal(str_id)`.
    StrVal(u32),
    /// Structure projection `Proj(struct_name, field_idx, struct_expr)`.
    Proj(NameId, u32, ExprId),
}

impl From<ExprView> for OpenExprView {
    fn from(v: ExprView) -> Self {
        use ExprView as E;
        match v {
            E::BVar(i) => Self::BVar(i),
            E::Sort(u) => Self::Sort(u),
            E::Const(n, s) => Self::Const(n, s),
            E::App(f, a) => Self::App(f, a),
            E::Lam(n, b, d, c) => Self::Lam(n, b, d, c),
            E::Pi(n, b, d, c) => Self::Pi(n, b, d, c),
            E::Let(n, t, val, b) => Self::Let(n, t, val, b),
            E::NatVal(i) => Self::NatVal(i),
            E::StrVal(i) => Self::StrVal(i),
            E::Proj(s, i, e) => Self::Proj(s, i, e),
        }
    }
}

#[derive(Default)]
pub(crate) struct OpenExprScratch {
    pub(crate) base_epoch: u64,
    pub(crate) local: ExprBank,
}

impl OpenExprScratch {
    pub(crate) fn new(base_epoch: u64) -> Self {
        Self {
            base_epoch,
            local: ExprBank::default(),
        }
    }

    pub(crate) fn clear(&mut self) {
        let b = &mut self.local;
        if b.entries.capacity() > 4_096 || b.llists.capacity() > 2_048 {
            *b = ExprBank::with_node_capacity(1_024);
            return;
        }
        b.entries.clear();
        b.masks.clear();
        b.llists.clear();
        b.intern.clear();
        b.nats.clear();
        b.nat_intern.clear();
        b.strings.clear();
        b.str_intern.clear();
        b.overflow_bvar.clear();
        b.next_open_app = 0;
    }

    pub(crate) fn allocated_bytes(&self) -> usize {
        let b = &self.local;
        b.entries.capacity() * 16
            + b.masks.capacity() * 8
            + b.llists.capacity() * 4
            + b.intern.allocated_bytes()
            + b.nats.capacity() * 32
            + b.strings.capacity() * 24
    }

    pub(crate) fn commit_closed(
        &self,
        dst: &mut ExprBank,
        lvls: &LevelBank,
        root: ExprId,
    ) -> ExprId {
        if (root & OPEN_EXPR_BIT) == 0 {
            assert!((root as usize) < dst.len(), "OOB closed ExprId");
            return root;
        }
        let (b, mut memo, mut stack) = (
            &self.local,
            FlatMap::<u32, ExprId>::new(),
            vec![(root, false)],
        );
        while let Some((cur, post)) = stack.pop() {
            if (cur & OPEN_EXPR_BIT) == 0 {
                assert!((cur as usize) < dst.len(), "OOB base ExprId in scratch");
                continue;
            }
            let li = cur & MAX_EXPR_ID;
            if memo.contains_key(&li) {
                continue;
            }
            let (ent, tag) = (b.entries[li as usize], b.entries[li as usize].tag());
            assert_ne!(tag, TAG_FVAR, "unabstracted TAG_FVAR cannot enter ExprBank");
            if !post {
                stack.push((cur, true));
                match tag {
                    TAG_APP | TAG_LAM | TAG_PI => stack.extend([(ent.w2, false), (ent.w1, false)]),
                    TAG_LET => stack.extend([(ent.w3, false), (ent.w2, false), (ent.w1, false)]),
                    TAG_PROJ => stack.push((ent.w3, false)),
                    _ => {}
                }
                continue;
            }
            let [c1, c2, c3] = [ent.w1, ent.w2, ent.w3].map(|x| {
                if (x & OPEN_EXPR_BIT) == 0 {
                    x
                } else {
                    memo.get(&(x & MAX_EXPR_ID)).copied().unwrap_or(0)
                }
            });
            let out = match tag {
                TAG_BVAR => mk_bvar(dst, ent.w1),
                TAG_SORT => mk_sort(dst, lvls, ent.w1),
                TAG_NAT => {
                    let nl = if (ent.w1 & OPEN_EXPR_BIT) == 0 {
                        expr_nat(dst, ent.w1)
                    } else {
                        expr_nat(b, ent.w1 & MAX_EXPR_ID)
                    }
                    .clone();
                    intern_nat_expr(dst, nl)
                }
                TAG_STR => {
                    let s = if (ent.w1 & OPEN_EXPR_BIT) == 0 {
                        expr_str(dst, ent.w1).to_owned()
                    } else {
                        expr_str(b, ent.w1 & MAX_EXPR_ID).to_owned()
                    };
                    intern_str_expr(dst, &s)
                }
                TAG_CONST => {
                    let (sb, st) = if (ent.w2 & OPEN_EXPR_BIT) == 0 {
                        (&*dst, ent.w2)
                    } else {
                        (b, ent.w2 & MAX_EXPR_ID)
                    };
                    let us = sb.llists[st as usize..][..ent.w3 as usize].to_vec();
                    mk_const(dst, lvls, ent.w1, &us)
                }
                TAG_APP => mk_app(dst, c1, c2),
                TAG_LAM | TAG_PI => mk_bin(dst, tag, c1, c2),
                TAG_LET => mk_let(dst, 0, c1, c2, c3),
                TAG_PROJ => mk_proj(dst, ent.w1, ent.w2, c3),
                _ => unreachable!(),
            };
            memo.insert(li, out);
        }
        memo.get(&(root & MAX_EXPR_ID)).copied().expect("root")
    }
}

enum OpenOp<'a, L> {
    Inst(&'a [ExprId]),
    Lift(u32),
    Abs(&'a [FVarId], bool),
    Lvl(&'a mut L, &'a [NameId], &'a [LevelId]),
}

/// MSB-disjoint worker expression overlay (`0..2^31` read-only [`ExprBank`], `0x8000_0000 | i` local scratch).
pub struct TcExprs<'env> {
    pub(crate) base: &'env ExprBank,
    pub(crate) scratch: OpenExprScratch,
}

impl<'env> TcExprs<'env> {
    #[inline(always)]
    fn bank(&self, id: u32) -> (&ExprBank, u32) {
        if (id & OPEN_EXPR_BIT) == 0 {
            (self.base, id)
        } else {
            (&self.scratch.local, id & MAX_EXPR_ID)
        }
    }
    #[inline(always)]
    pub(crate) fn entry(&self, id: ExprId) -> ExprEntry {
        let (b, i) = self.bank(id);
        b.entries[i as usize]
    }
    #[inline(always)]
    pub(crate) fn mask(&self, id: ExprId) -> u64 {
        let (b, i) = self.bank(id);
        b.masks[i as usize]
    }
    fn meta(&self, id: ExprId) -> (u8, u32, u64) {
        (
            self.entry(id).flags(),
            self.loose_bvar_range(id),
            self.mask(id),
        )
    }
    /// Projects `id` into an [`OpenExprView`].
    pub fn view(&self, id: ExprId) -> OpenExprView {
        let e = self.entry(id);
        if e.tag() == TAG_FVAR {
            OpenExprView::FVar(e.w1)
        } else {
            OpenExprView::from(e.view())
        }
    }
    /// Returns the minimum binder depth closing all loose `BVar`s in `id`.
    pub fn loose_bvar_range(&self, id: ExprId) -> u32 {
        let (b, i) = self.bank(id);
        loose_bvar_range(b, i)
    }
    /// Returns `true` when `id` contains any scoped `FVar`.
    pub fn has_fvar(&self, id: ExprId) -> bool {
        (id & OPEN_EXPR_BIT) != 0 && (self.entry(id).flags() & FLAG_HAS_FVAR) != 0
    }
    /// Returns the 63-bit loose `BVar` usage mask when `loose_bvar_range(id) <= 63`.
    pub fn bvar_mask63(&self, id: ExprId) -> Option<u64> {
        let (b, i) = self.bank(id);
        bvar_mask63(b, i)
    }
    /// Returns `true` if `id` is syntactically a `Pi` node.
    pub fn is_pi(&self, id: ExprId) -> bool {
        self.entry(id).tag() == TAG_PI
    }
    /// Unwinds nested `App` nodes, returning `(head, arity)`.
    pub fn app_head_and_arity(&self, mut e: ExprId) -> (ExprId, usize) {
        let mut n = 0usize;
        while self.entry(e).tag() == TAG_APP {
            (e, n) = (self.entry(e).w1, n + 1);
        }
        (e, n)
    }
    /// Resolves a universe argument slice across base and worker scratch storage.
    pub fn level_slice(&self, sl: BankSlice<LevelId>) -> &[LevelId] {
        if sl.is_empty() {
            return &[];
        }
        let (b, i) = self.bank(sl.start_raw());
        &b.llists[i as usize..][..sl.len()]
    }
    /// Resolves an interned [`NatLit`] literal ID.
    pub fn nat(&self, id: u32) -> &NatLit {
        let (b, i) = self.bank(id);
        expr_nat(b, i)
    }
    /// Resolves an interned UTF-8 string literal ID.
    pub fn string(&self, id: u32) -> &str {
        let (b, i) = self.bank(id);
        expr_str(b, i)
    }
    pub(crate) fn overlay_bytes(&self) -> usize {
        self.scratch.allocated_bytes()
    }

    fn emit(&mut self, mut cand: ExprEntry, r: u32, mask: u64, base_ok: bool) -> ExprId {
        let h = cand.hash_non_const();
        if base_ok
            && !self.base.intern.is_empty()
            && let Some(id) = self
                .base
                .intern
                .find_id(h, |i| self.base.entries[i as usize].same_non_const(cand))
        {
            return id;
        }
        let b = &mut self.scratch.local;
        if let Some(id) = b
            .intern
            .find_id(h, |i| b.entries[i as usize].same_non_const(cand))
        {
            return OPEN_EXPR_BIT | id;
        }
        if ExprEntry::has_open_slot_tag(cand.tag())
            && (r != 0 || (cand.flags() & FLAG_HAS_FVAR) != 0)
        {
            b.next_open_app = b.next_open_app.wrapping_add(1).max(1);
            cand.w3 = b.next_open_app;
        }
        let raw = b.entries.len() as u32;
        assert!(raw <= MAX_EXPR_ID, "OpenExprScratch capacity exceeded 2^31");
        b.entries.push(cand);
        b.masks.push(mask);
        if r >= MAX_PACKED_RANGE {
            b.overflow_bvar.insert(raw, r);
        }
        b.intern
            .insert_unique(h, raw, |i| b.entries[i as usize].hash_in(&b.llists));
        OPEN_EXPR_BIT | raw
    }

    /// Interns a [`NatLit`] literal expression.
    pub fn intern_nat(&mut self, n: NatLit) -> ExprId {
        let (nid, ok) = match self.base.nat_intern.get(&n) {
            Some(&id) => (id, true),
            None => {
                let b = &mut self.scratch.local;
                let i = b.nat_intern.get(&n).copied().unwrap_or_else(|| {
                    let k = b.nats.len() as u32;
                    b.nat_intern.insert(n.clone(), k);
                    b.nats.push(n);
                    k
                });
                (OPEN_EXPR_BIT | i, false)
            }
        };
        self.emit(pack_entry(TAG_NAT, 0, 0, [nid, 0, 0]), 0, 0, ok)
    }

    /// Interns a UTF-8 string literal expression.
    pub fn intern_str(&mut self, s: &str) -> ExprId {
        let (sid, ok) = match self.base.str_intern.get(s) {
            Some(&id) => (id, true),
            None => {
                let b = &mut self.scratch.local;
                let i = b.str_intern.get(s).copied().unwrap_or_else(|| {
                    let (k, owned) = (b.strings.len() as u32, s.to_owned());
                    b.str_intern.insert(owned.clone(), k);
                    b.strings.push(owned);
                    k
                });
                (OPEN_EXPR_BIT | i, false)
            }
        };
        self.emit(pack_entry(TAG_STR, 0, 0, [sid, 0, 0]), 0, 0, ok)
    }

    /// Constructs `BVar(idx)`.
    pub fn mk_bvar(&mut self, idx: u32) -> ExprId {
        if idx < 32 {
            let c = self.base.bvar_lut[idx as usize] as usize;
            if c < self.base.entries.len()
                && (self.base.entries[c].tag(), self.base.entries[c].w1) == (TAG_BVAR, idx)
            {
                return c as u32;
            }
        }
        let (r, m) = (
            idx.saturating_add(1),
            if idx < 63 { 1u64 << idx } else { u64::MAX },
        );
        self.emit(pack_entry(TAG_BVAR, 0, r, [idx, 0, 0]), r, m, true)
    }

    /// Constructs scoped `FVar(id)`.
    pub fn mk_fvar(&mut self, id: FVarId) -> ExprId {
        self.emit(
            pack_entry(TAG_FVAR, FLAG_HAS_FVAR, 0, [id, 0, 0]),
            0,
            0,
            false,
        )
    }

    /// Constructs `Sort(u)`.
    pub fn mk_sort(&mut self, lvls: &impl LevelRead, u: LevelId) -> ExprId {
        let fl = u8::from(level_has_param(lvls, u)) * FLAG_HAS_LEVEL_PARAM;
        self.emit(pack_entry(TAG_SORT, fl, 0, [u, 0, 0]), 0, 0, true)
    }

    /// Constructs `Const(name, us)`.
    pub fn mk_const(&mut self, lvls: &impl LevelRead, name: NameId, us: &[LevelId]) -> ExprId {
        let fl = u8::from(us.iter().any(|&u| level_has_param(lvls, u))) * FLAG_HAS_LEVEL_PARAM;
        let h = hash_const(name, us);
        let eq_c = |b: &ExprBank, i: u32| {
            let (e, st) = (
                b.entries[i as usize],
                (b.entries[i as usize].w2 & MAX_EXPR_ID) as usize,
            );
            (e.tag(), e.w1, e.w3 as usize) == (TAG_CONST, name, us.len())
                && &b.llists[st..st + us.len()] == us
        };
        if !self.base.intern.is_empty()
            && let Some(id) = self.base.intern.find_id(h, |i| eq_c(self.base, i))
        {
            return id;
        }
        let b = &mut self.scratch.local;
        if let Some(id) = b.intern.find_id(h, |i| eq_c(b, i)) {
            return OPEN_EXPR_BIT | id;
        }
        let st = if us.is_empty() {
            0
        } else {
            OPEN_EXPR_BIT | (b.llists.len() as u32)
        };
        b.llists.extend_from_slice(us);
        let raw = b.entries.len() as u32;
        assert!(raw <= MAX_EXPR_ID, "OpenExprScratch capacity exceeded 2^31");
        b.entries
            .push(pack_entry(TAG_CONST, fl, 0, [name, st, us.len() as u32]));
        b.masks.push(0);
        b.intern
            .insert_unique(h, raw, |i| b.entries[i as usize].hash_in(&b.llists));
        OPEN_EXPR_BIT | raw
    }

    /// Constructs `App(f, a)`.
    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        let ((ff, rf, mf), (fa, ra, ma)) = (self.meta(f), self.meta(a));
        let (fl, r) = (
            (ff | fa) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM),
            rf.max(ra),
        );
        let ok = ((f | a) & OPEN_EXPR_BIT) == 0 && (fl & FLAG_HAS_FVAR) == 0;
        self.emit(pack_entry(TAG_APP, fl, r, [f, a, 0]), r, mf | ma, ok)
    }

    /// Constructs curried `f a_0 ... a_{n-1}`.
    pub fn mk_app_many(&mut self, mut f: ExprId, args: &[ExprId]) -> ExprId {
        for &a in args {
            f = self.mk_app(f, a);
        }
        f
    }

    fn mk_binder(&mut self, tag: u8, ty: ExprId, body: ExprId) -> ExprId {
        let ((ft, rt, mt), (fb, rb, mb)) = (self.meta(ty), self.meta(body));
        let b0 = u8::from(rb != 0 && (mb & 1) != 0) * FLAG_BODY_B0;
        let (fl, r) = (
            ((ft | fb) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM)) | b0,
            rt.max(rb.saturating_sub(1)),
        );
        let m = if mb == u64::MAX {
            u64::MAX
        } else {
            mt | (mb >> 1)
        };
        let ok = ((ty | body) & OPEN_EXPR_BIT) == 0 && (fl & FLAG_HAS_FVAR) == 0;
        self.emit(pack_entry(tag, fl, r, [ty, body, 0]), r, m, ok)
    }

    /// Constructs `Lam(name, bi, ty, body)`.
    pub fn mk_lam(&mut self, _n: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.mk_binder(TAG_LAM, ty, body)
    }
    /// Constructs `Pi(name, bi, ty, body)`.
    pub fn mk_pi(&mut self, _n: NameId, _bi: BinderInfo, ty: ExprId, body: ExprId) -> ExprId {
        self.mk_binder(TAG_PI, ty, body)
    }

    /// Constructs `Let(name, ty, val, body)`.
    pub fn mk_let(&mut self, _n: NameId, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
        let ((ft, rt, mt), (fv, rv, mv), (fb, rb, mb)) =
            (self.meta(ty), self.meta(val), self.meta(body));
        let (fl, r) = (
            (ft | fv | fb) & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM),
            rt.max(rv).max(rb.saturating_sub(1)),
        );
        let m = if mb == u64::MAX {
            u64::MAX
        } else {
            mt | mv | (mb >> 1)
        };
        let ok = ((ty | val | body) & OPEN_EXPR_BIT) == 0 && (fl & FLAG_HAS_FVAR) == 0;
        self.emit(pack_entry(TAG_LET, fl, r, [ty, val, body]), r, m, ok)
    }

    /// Constructs `Proj(struct_name, idx, expr)`.
    pub fn mk_proj(&mut self, sname: NameId, idx: u32, expr: ExprId) -> ExprId {
        let (fe, r, m) = self.meta(expr);
        let fl = fe & (FLAG_HAS_FVAR | FLAG_HAS_LEVEL_PARAM);
        let ok = (expr & OPEN_EXPR_BIT) == 0 && (fl & FLAG_HAS_FVAR) == 0;
        self.emit(pack_entry(TAG_PROJ, fl, r, [sname, idx, expr]), r, m, ok)
    }

    /// Unwinds curried applications `f a_0 ... a_{n-1}` into `out_args` (left-to-right).
    pub fn unfold_apps(&self, mut e: ExprId, out_args: &mut Vec<ExprId>) -> ExprId {
        let base = out_args.len();
        while self.entry(e).tag() == TAG_APP {
            out_args.push(self.entry(e).w2);
            e = self.entry(e).w1;
        }
        out_args[base..].reverse();
        e
    }

    fn can_skip<L>(&self, op: &OpenOp<'_, L>, id: ExprId, off: u32) -> bool {
        match op {
            OpenOp::Inst(_) | OpenOp::Lift(_) => self.loose_bvar_range(id) <= off,
            OpenOp::Abs(..) => !self.has_fvar(id),
            OpenOp::Lvl(..) => (self.entry(id).flags() & FLAG_HAS_LEVEL_PARAM) == 0,
        }
    }

    fn run_dag<L: LevelMut>(&mut self, root: ExprId, init: u32, mut op: OpenOp<'_, L>) -> ExprId {
        if self.can_skip(&op, root, init) {
            return root;
        }
        let (bump, mut memo, mut stack) = (
            !matches!(op, OpenOp::Lvl(..)),
            FlatMap::<(ExprId, u32), ExprId>::new(),
            vec![(root, init, false)],
        );
        while let Some((cur, off, post)) = stack.pop() {
            if self.can_skip(&op, cur, off) || memo.contains_key(&(cur, off)) {
                continue;
            }
            let (ioff, ent, tag) = (
                off + u32::from(bump),
                self.entry(cur),
                self.entry(cur).tag(),
            );
            if !post {
                stack.push((cur, off, true));
                match tag {
                    TAG_APP => stack.extend([(ent.w2, off, false), (ent.w1, off, false)]),
                    TAG_LAM | TAG_PI => stack.extend([(ent.w2, ioff, false), (ent.w1, off, false)]),
                    TAG_LET => stack.extend([
                        (ent.w3, ioff, false),
                        (ent.w2, off, false),
                        (ent.w1, off, false),
                    ]),
                    TAG_PROJ => stack.push((ent.w3, off, false)),
                    _ => {}
                }
                continue;
            }
            let g = |m: &FlatMap<(ExprId, u32), ExprId>, x: ExprId, k: u32| {
                m.get(&(x, k)).copied().unwrap_or(x)
            };
            let out = match tag {
                TAG_APP => {
                    let (nf, na) = (g(&memo, ent.w1, off), g(&memo, ent.w2, off));
                    if (nf, na) == (ent.w1, ent.w2) {
                        cur
                    } else {
                        self.mk_app(nf, na)
                    }
                }
                TAG_LAM | TAG_PI => {
                    let (nd, nb) = (g(&memo, ent.w1, off), g(&memo, ent.w2, ioff));
                    if (nd, nb) == (ent.w1, ent.w2) {
                        cur
                    } else {
                        self.mk_binder(tag, nd, nb)
                    }
                }
                TAG_LET => {
                    let (nt, nv, nb) = (
                        g(&memo, ent.w1, off),
                        g(&memo, ent.w2, off),
                        g(&memo, ent.w3, ioff),
                    );
                    if (nt, nv, nb) == (ent.w1, ent.w2, ent.w3) {
                        cur
                    } else {
                        self.mk_let(0, nt, nv, nb)
                    }
                }
                TAG_PROJ => {
                    let ns = g(&memo, ent.w3, off);
                    if ns == ent.w3 {
                        cur
                    } else {
                        self.mk_proj(ent.w1, ent.w2, ns)
                    }
                }
                _ => match (&mut op, tag) {
                    (OpenOp::Inst(s), TAG_BVAR) if ent.w1 >= off => {
                        match s.len().checked_sub(1 + (ent.w1 - off) as usize) {
                            Some(k) => self.lift_loose_bvars(s[k], 0, off),
                            None => self.mk_bvar(ent.w1 - s.len() as u32),
                        }
                    }
                    (OpenOp::Lift(amt), TAG_BVAR) if ent.w1 >= off => self.mk_bvar(ent.w1 + *amt),
                    (OpenOp::Abs(fvs, sorted), TAG_FVAR) => {
                        let pos = if *sorted {
                            fvs.binary_search(&ent.w1).ok()
                        } else {
                            fvs.iter().rposition(|&x| x == ent.w1)
                        };
                        pos.map_or(cur, |p| self.mk_bvar(off + (fvs.len() - 1 - p) as u32))
                    }
                    (OpenOp::Lvl(lv, ps, as_), TAG_SORT) => {
                        let nu = subst_level(*lv, ent.w1, ps, as_);
                        if nu == ent.w1 {
                            cur
                        } else {
                            self.mk_sort(*lv, nu)
                        }
                    }
                    (OpenOp::Lvl(lv, ps, as_), TAG_CONST) => {
                        let old = self
                            .level_slice(BankSlice::from_raw(ent.w2, ent.w3))
                            .to_vec();
                        let nus: Vec<_> =
                            old.iter().map(|&u| subst_level(*lv, u, ps, as_)).collect();
                        if nus == old {
                            cur
                        } else {
                            self.mk_const(*lv, ent.w1, &nus)
                        }
                    }
                    _ => cur,
                },
            };
            memo.insert((cur, off), out);
        }
        memo.get(&(root, init)).copied().expect("root")
    }

    /// Lean `instantiate_rev(e, subst)`: `BVar(0)` maps to `subst.last()`.
    pub fn instantiate_rev(&mut self, e: ExprId, subst: &[ExprId]) -> ExprId {
        if subst.is_empty() {
            e
        } else {
            self.run_dag::<LevelBank>(e, 0, OpenOp::Inst(subst))
        }
    }
    /// Single-binder instantiation (`BVar(0) -> arg`).
    pub fn instantiate1(&mut self, e: ExprId, arg: ExprId) -> ExprId {
        self.instantiate_rev(e, &[arg])
    }
    /// Shifts loose `BVar(i)` with `i >= from` up by `amount`.
    pub fn lift_loose_bvars(&mut self, e: ExprId, from: u32, amount: u32) -> ExprId {
        if amount == 0 {
            e
        } else {
            self.run_dag::<LevelBank>(e, from, OpenOp::Lift(amount))
        }
    }
    /// Abstracts `fvars[0..n]` into `BVar(n-1) .. BVar(0)`.
    pub fn abstract_fvars(&mut self, e: ExprId, fvars: &[FVarId]) -> ExprId {
        if fvars.is_empty() {
            return e;
        }
        let sorted = fvars.windows(2).all(|w| w[0] < w[1]);
        self.run_dag::<LevelBank>(e, 0, OpenOp::Abs(fvars, sorted))
    }
    /// Substitutes universe parameters `params := args` across `e`.
    pub fn subst_levels(
        &mut self,
        lvls: &mut impl LevelMut,
        e: ExprId,
        params: &[NameId],
        args: &[LevelId],
    ) -> ExprId {
        assert_eq!(params.len(), args.len(), "subst_levels arity mismatch");
        if params.is_empty() {
            e
        } else {
            self.run_dag(e, 0, OpenOp::Lvl(lvls, params, args))
        }
    }

    /// Structural alpha/DAG equality across base and worker scratch expressions.
    pub fn struct_eq(&self, a: ExprId, b: ExprId) -> bool {
        if a == b {
            return true;
        }
        if ((a | b) & OPEN_EXPR_BIT) == 0 {
            return expr_struct_eq(self.base, a, b);
        }
        let (mut seen, mut stack) = (FlatSet::<(ExprId, ExprId)>::new(), vec![(a, b)]);
        while let Some((x, y)) = stack.pop() {
            if x == y || !seen.insert((x, y)) {
                continue;
            }
            let (ex, ey) = (self.entry(x), self.entry(y));
            if ex.tag() != ey.tag() {
                return false;
            }
            match ex.tag() {
                TAG_BVAR | TAG_FVAR | TAG_SORT if ex.w1 == ey.w1 => {}
                TAG_NAT if ex.w1 == ey.w1 || self.nat(ex.w1) == self.nat(ey.w1) => {}
                TAG_STR if ex.w1 == ey.w1 || self.string(ex.w1) == self.string(ey.w1) => {}
                TAG_CONST
                    if (ex.w1, self.level_slice(BankSlice::from_raw(ex.w2, ex.w3)))
                        == (ey.w1, self.level_slice(BankSlice::from_raw(ey.w2, ey.w3))) => {}
                TAG_APP | TAG_LAM | TAG_PI => stack.extend([(ex.w2, ey.w2), (ex.w1, ey.w1)]),
                TAG_LET => stack.extend([(ex.w3, ey.w3), (ex.w2, ey.w2), (ex.w1, ey.w1)]),
                TAG_PROJ if (ex.w1, ex.w2) == (ey.w1, ey.w2) => stack.push((ex.w3, ey.w3)),
                _ => return false,
            }
        }
        true
    }
}

fn kerr(msg: impl Into<String>) -> KernelError {
    KernelError::new(None, msg)
}

/// Declaration safety tier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Safety {
    /// Sound logical declaration.
    Safe,
    /// Potentially non-terminating (`partial`), opaque to conversion.
    Partial,
    /// Unrestricted (`unsafe`), forbidden inside `Safe` and `Partial`.
    Unsafe,
}

/// Reducibility hint controlling lazy delta-unfolding order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reducibility {
    /// Transparent abbreviation (`abbrev`).
    Abbrev,
    /// Standard semireducible definition with unfolding height `h`.
    Regular(u32),
    /// Never unfolded (`opaque`, `thm`, `partial`).
    Opaque,
}

impl Reducibility {
    pub(crate) fn cmp_prio(self, other: Self) -> core::cmp::Ordering {
        let key = |r| match r {
            Self::Abbrev => (0u8, 0),
            Self::Regular(h) => (1, !h),
            Self::Opaque => (2, 0),
        };
        key(self).cmp(&key(other))
    }
}

/// Recursor computation rule for one constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecRule {
    /// Constructor constant name.
    pub ctor: NameId,
    /// Number of non-parameter constructor fields.
    pub nfields: u32,
    /// Right-hand side expression.
    pub rhs: ExprId,
}

/// Quotient constant role.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    /// `Quot`.
    Type,
    /// `Quot.mk`.
    Mk,
    /// `Quot.lift`.
    Lift,
    /// `Quot.ind`.
    Ind,
}

/// Admitted declaration payload inside [`Environment`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclKind {
    /// Postulated axiom.
    Axiom,
    /// Definition (`value` present when `Safe` and non-opaque).
    Def {
        /// Optional reducible body.
        value: Option<ExprId>,
        /// Unfolding priority hint.
        reducibility: Reducibility,
    },
    /// Proved theorem.
    Theorem,
    /// Opaque constant.
    Opaque,
    /// Quotient primitive.
    Quot(QuotKind),
    /// Inductive type header.
    Inductive {
        /// Number of uniform parameters.
        num_params: u32,
        /// Number of indices.
        num_indices: u32,
        /// Constructor names in declaration order.
        ctors: Vec<NameId>,
        /// All inductive type names in the mutual group.
        all: Vec<NameId>,
        /// Whether recursive occurrences exist.
        is_rec: bool,
        /// Whether recursive fields live under function binders.
        is_reflexive: bool,
    },
    /// Inductive constructor.
    Constructor {
        /// Owning inductive type name.
        induct: NameId,
        /// Constructor ordinal.
        cidx: u32,
        /// Number of inductive parameters.
        num_params: u32,
        /// Number of constructor fields.
        num_fields: u32,
    },
    /// Inductive recursor / eliminator.
    Recursor {
        /// Mutual inductive group names.
        all: Vec<NameId>,
        /// Number of parameters.
        num_params: u32,
        /// Number of indices.
        num_indices: u32,
        /// Number of motives.
        num_motives: u32,
        /// Number of minor premises.
        num_minors: u32,
        /// Per-constructor reduction rules.
        rules: Vec<RecRule>,
        /// K-like reduction enabled.
        k: bool,
    },
}

/// Admitted global constant metadata.
#[derive(Clone, Debug)]
pub struct ConstantInfo {
    /// Constant name.
    pub name: NameId,
    /// Distinct universe parameter names.
    pub level_params: Vec<NameId>,
    /// Closed well-typed type expression.
    pub ty: ExprId,
    /// Safety tier.
    pub safety: Safety,
    /// Monotonic admission order stamp (`0..`).
    pub order_id: u32,
    /// Kind-specific metadata.
    pub kind: DeclKind,
}

macro_rules! def_wk {
    ($($field:ident => $lit:literal),* $(,)?) => {
        /// Pre-interned well-known names for structurally-verified kernel primitives.
        #[derive(Clone, Copy, Debug)]
        pub struct WellKnownNames { $(#[doc = $lit] pub $field: NameId,)* }
        impl WellKnownNames {
            /// Interns all well-known names in `names`.
            pub fn new(names: &mut NameBank) -> Self {
                Self { $($field: intern_dotted_name(names, $lit),)* }
            }
        }
    };
}

def_wk! {
    nat => "Nat", nat_zero => "Nat.zero", nat_succ => "Nat.succ", nat_add => "Nat.add",
    nat_sub => "Nat.sub", nat_mul => "Nat.mul", nat_pow => "Nat.pow", nat_div => "Nat.div",
    nat_mod => "Nat.mod", nat_gcd => "Nat.gcd", nat_beq => "Nat.beq", nat_ble => "Nat.ble",
    nat_land => "Nat.land", nat_lor => "Nat.lor", nat_xor => "Nat.xor",
    nat_shl => "Nat.shiftLeft", nat_shr => "Nat.shiftRight",
    bool_ty => "Bool", bool_false => "Bool.false", bool_true => "Bool.true",
    string_ty => "String", string_mk => "String.mk", string_of_list => "String.ofList",
    char_ty => "Char", char_of_nat => "Char.ofNat",
    list_ty => "List", list_nil => "List.nil", list_cons => "List.cons",
    quot => "Quot", quot_mk => "Quot.mk", quot_lift => "Quot.lift", quot_ind => "Quot.ind",
    out_param => "outParam", semi_out_param => "semiOutParam",
    opt_param => "optParam", auto_param => "autoParam",
}

/// Kernel verification error with precise diagnostic reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelError {
    /// Declaration name (if known) where the error occurred.
    pub decl: Option<String>,
    /// Diagnostic explanation.
    pub message: String,
}

impl KernelError {
    /// Creates a new [`KernelError`].
    pub fn new(decl: Option<String>, message: impl Into<String>) -> Self {
        Self {
            decl,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.decl {
            Some(d) => write!(f, "in `{d}`: {}", self.message),
            None => f.write_str(&self.message),
        }
    }
}

impl std::error::Error for KernelError {}

/// Surface binder name and implicitness metadata for one telescope slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParamMeta {
    /// Original binder name.
    pub name: NameId,
    /// Original Lean binder info.
    pub bi: BinderInfo,
}

/// Surface signature metadata attached to a [`ConstantInfo`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeclSigMeta {
    /// Outer `Pi` telescope parameter names and `BinderInfo`s.
    pub params: Vec<ParamMeta>,
    /// Outer `Lam` + leading `Let` binder names/infos on the body.
    pub val_binders: Vec<ParamMeta>,
}

/// Single-owner watermark capturing [`Environment`] state for O(|delta|) session rollback.
#[derive(Clone, Debug)]
pub struct EnvMark {
    names_mark: usize,
    const_log_len: usize,
    expr_mark: ExprMark,
    level_mark: LevelMark,
    nat_verified: bool,
    bool_verified: bool,
    quot_initialized: bool,
}

#[derive(Default)]
struct CachedTcHolder(Option<Box<SavedTcState>>);

impl Clone for CachedTcHolder {
    fn clone(&self) -> Self {
        Self(None)
    }
}

impl std::fmt::Debug for CachedTcHolder {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CachedTcHolder")
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct DefProjPlan {
    pub(crate) struct_name: NameId,
    pub(crate) fields_start: u32,
    pub(crate) arity: u16,
    pub(crate) num_fields: u16,
    pub(crate) proj_idx: u16,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct StructFieldPlan {
    pub(crate) ctor_name: NameId,
    pub(crate) num_params: u16,
    pub(crate) num_fields: u16,
    pub(crate) always_nonzero_sort: bool,
    pub(crate) fields_start: u32,
}

#[derive(Debug)]
pub(crate) struct SealedPlans {
    pub(crate) pin_ceiling: u32,
    pub(crate) name_to_order: Vec<u32>,
    pub(crate) ind_total_arity: Vec<u16>,
    pub(crate) def_lam_arity: Vec<u8>,
    pub(crate) def_projs: Vec<DefProjPlan>,
    pub(crate) def_proj_fields: Vec<ExprId>,
    pub(crate) struct_plans: Vec<StructFieldPlan>,
    pub(crate) struct_fields: Vec<(ExprId, bool)>,
    pub(crate) rel_state: Vec<AtomicU8>,
    pub(crate) rel_untyped: Vec<AtomicU64>,
    pub(crate) rel_typed: Vec<AtomicU64>,
    pub(crate) mono_ground: Vec<AtomicU64>,
}

/// Verified Lean 4 kernel environment.
#[derive(Clone, Debug)]
pub struct Environment {
    /// Interned names.
    pub names: NameBank,
    /// Interned universe levels.
    pub levels: LevelBank,
    /// Interned closed De Bruijn expressions.
    pub exprs: ExprBank,
    /// Well-known primitive identifiers.
    pub wk: WellKnownNames,
    pub(crate) const_vec: Vec<ConstantInfo>,
    const_idx: Vec<u32>,
    sigs: FlatMap<NameId, DeclSigMeta>,
    axioms_used: FlatSet<NameId>,
    /// True only after `Nat` has been verified with standard `zero` / `succ` shape.
    pub nat_verified: bool,
    nat_verified_at: u32,
    /// True only after `Bool` has been verified with standard `false` / `true` shape.
    pub bool_verified: bool,
    /// True once `Quot` type has been initialized.
    pub quot_initialized: bool,
    sealed_watermark: Option<(usize, usize, ExprMark, LevelMark)>,
    pub(crate) sealed_plans: Option<Arc<SealedPlans>>,
    tc_saved: CachedTcHolder,
}

impl Default for Environment {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy, Debug)]
struct WfNode {
    params: u32,
    order: u32,
    dep_sum: u32,
}
#[inline(always)]
fn fold_pm(m: u64) -> u32 {
    (m as u32) | (u32::from((m >> 31) != 0) << 31)
}

/// Reusable O(|E|) causal-order & 64-bit universe-parameter well-formedness summary cache.
#[derive(Clone, Debug, Default)]
pub struct WfCache {
    nodes: Vec<WfNode>,
    visited: Vec<u64>,
    touched: Vec<usize>,
    stack: Vec<(ExprId, bool)>,
}

impl WfCache {
    /// Creates an empty [`WfCache`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Pre-allocates exact capacity for `cap` expression nodes.
    pub fn reserve_exact_nodes(&mut self, cap: usize) {
        if cap > self.nodes.capacity() {
            self.nodes.reserve_exact(cap - self.nodes.len());
        }
    }

    /// Number of expression entries recorded in this cache.
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    pub(crate) fn get_raw(&self, a: ExprId) -> (u32, u32, u32) {
        let n = self.nodes[a as usize];
        (n.order, n.params, n.dep_sum)
    }

    #[inline(always)]
    pub(crate) fn node_one(&self, a: ExprId) -> (u32, u32) {
        let n = self.nodes[a as usize];
        (n.order, n.params)
    }

    #[inline(always)]
    pub(crate) fn node_pair(&self, a: ExprId, b: ExprId) -> (u32, u32) {
        let (na, nb) = (self.nodes[a as usize], self.nodes[b as usize]);
        (na.order.max(nb.order), na.params | nb.params)
    }

    #[inline(always)]
    pub(crate) fn node_triple(&self, a: ExprId, b: ExprId, c: ExprId) -> (u32, u32) {
        let (na, nb, nc) = (
            self.nodes[a as usize],
            self.nodes[b as usize],
            self.nodes[c as usize],
        );
        (
            na.order.max(nb.order).max(nc.order),
            na.params | nb.params | nc.params,
        )
    }

    pub(crate) fn dep_sum(&self, a: ExprId) -> u32 {
        self.nodes.get(a as usize).map_or(0, |n| n.dep_sum)
    }

    #[inline(always)]
    pub(crate) fn put_dep(&mut self, e: ExprId, (order, params): (u32, u32), dep_sum: u32) {
        let idx = e as usize;
        let nd = WfNode {
            params,
            order,
            dep_sum,
        };
        if idx == self.nodes.len() {
            self.nodes.push(nd);
        } else {
            if idx >= self.nodes.len() {
                self.nodes.resize(
                    idx + 1,
                    WfNode {
                        params: 0,
                        order: u32::MAX,
                        dep_sum: 0,
                    },
                );
            }
            self.nodes[idx] = nd;
        }
    }

    #[inline(always)]
    pub(crate) fn put(&mut self, e: ExprId, wf: (u32, u32)) {
        self.put_dep(e, wf, 0);
    }

    fn ensure_cap(&mut self, expr_len: usize) {
        if self.nodes.len() < expr_len {
            self.nodes.resize(
                expr_len,
                WfNode {
                    params: 0,
                    order: u32::MAX,
                    dep_sum: 0,
                },
            );
        }
        let words = expr_len.div_ceil(64);
        if self.visited.len() < words {
            self.visited.resize(words, 0);
        }
    }

    fn clear_visited(&mut self) {
        for idx in self.touched.drain(..) {
            self.visited[idx] = 0;
        }
        self.stack.clear();
    }
}

impl Environment {
    /// Creates an empty [`Environment`].
    pub fn new() -> Self {
        Self::with_expr_capacity(1024)
    }

    /// Creates an empty [`Environment`] pre-sized for `expr_cap` expression nodes.
    pub fn with_expr_capacity(expr_cap: usize) -> Self {
        let mut names = NameBank::with_capacity((expr_cap / 16).max(512));
        let wk = WellKnownNames::new(&mut names);
        let ccap = (expr_cap / 64).max(256);
        Self {
            names,
            levels: LevelBank::new(),
            exprs: ExprBank::with_node_capacity(expr_cap),
            wk,
            const_vec: Vec::with_capacity(ccap),
            const_idx: vec![u32::MAX; (ccap * 4).max(1024)],
            sigs: FlatMap::new(),
            axioms_used: FlatSet::new(),
            nat_verified: false,
            nat_verified_at: u32::MAX,
            bool_verified: false,
            quot_initialized: false,
            sealed_watermark: None,
            sealed_plans: None,
            tc_saved: CachedTcHolder(None),
        }
    }

    pub(crate) fn for_import(syntax: Option<&Self>, expr_cap: usize) -> Self {
        let Some(base) = syntax else {
            return Self::with_expr_capacity(expr_cap);
        };
        let (mut exprs, mut out) = (base.exprs.clone(), Self::with_expr_capacity(256));
        ensure_expr_intern(&mut exprs);
        (out.names, out.levels, out.exprs, out.wk) =
            (base.names.clone(), base.levels.clone(), exprs, base.wk);
        out.const_idx.resize(base.names.len().max(1024), u32::MAX);
        out
    }

    pub(crate) fn declarations(&self) -> impl Iterator<Item = &ConstantInfo> {
        self.const_vec.iter()
    }

    pub(crate) fn axiom_ids(&self) -> impl Iterator<Item = NameId> + '_ {
        self.axioms_used.iter().copied()
    }

    pub(crate) fn ensure_expr_intern_ready(&mut self) {
        ensure_expr_intern(&mut self.exprs);
    }

    pub(crate) fn invalidate_tc_cache(&mut self) {
        self.tc_saved.0 = None;
        self.sealed_plans = None;
    }

    pub(crate) fn remove_constant(&mut self, name: NameId) {
        if let Some(&pos) = self.const_idx.get(name as usize)
            && pos != u32::MAX
        {
            self.const_idx[name as usize] = u32::MAX;
            let _ = self.const_vec.remove(pos as usize);
            for i in (pos as usize)..self.const_vec.len() {
                let nm = self.const_vec[i].name;
                self.const_idx[nm as usize] = i as u32;
            }
            self.tc_saved.0 = None;
            self.sealed_plans = None;
        }
        let _ = self.sigs.remove(&name);
        let _ = self.axioms_used.remove(&name);
    }

    fn build_sealed_plans(&self) -> SealedPlans {
        let n = self.const_vec.len();
        let mut ind_total_arity = vec![u16::MAX; n];
        let mut def_lam_arity = vec![0u8; n];
        let empty_dp = DefProjPlan {
            struct_name: 0,
            fields_start: u32::MAX,
            arity: 0,
            num_fields: 0,
            proj_idx: 0,
        };
        let empty_sp = StructFieldPlan {
            ctor_name: 0,
            num_params: 0,
            num_fields: 0,
            always_nonzero_sort: false,
            fields_start: u32::MAX,
        };
        let (mut def_projs, mut def_proj_fields) = (vec![empty_dp; n], Vec::new());
        let (mut struct_plans, mut struct_fields) = (vec![empty_sp; n], Vec::new());
        let peel = |mut t: ExprId, k: u32| -> Option<ExprId> {
            for _ in 0..k {
                let e = self.exprs.entries[t as usize];
                ((e.w0 & 0xF) as u8 == TAG_PI).then_some(())?;
                t = e.w2;
            }
            Some(t)
        };
        let mut args_buf = Vec::with_capacity(16);

        for (oid, info) in self.const_vec.iter().enumerate() {
            if let DeclKind::Inductive {
                num_params,
                num_indices,
                ref ctors,
                ref all,
                ..
            } = info.kind
            {
                let tot = num_params.saturating_add(num_indices);
                if tot < u32::from(u16::MAX) {
                    ind_total_arity[oid] = tot as u16;
                }
                if num_indices == 0
                    && num_params <= 16
                    && all.len() == 1
                    && ctors.len() == 1
                    && let Some(cinfo) = self.get(ctors[0])
                    && let DeclKind::Constructor {
                        num_params: c_np,
                        num_fields: nf,
                        ..
                    } = cinfo.kind
                    && c_np == num_params
                    && nf > 0
                    && nf <= 48
                    && cinfo.level_params == info.level_params
                {
                    let always_nz = peel(info.ty, num_params).is_some_and(|ity| {
                        let ie = self.exprs.entries[ity as usize];
                        (ie.w0 & 0xF) as u8 == TAG_SORT
                            && level_is_always_nonzero(&self.levels, ie.w1)
                    });
                    if let Some(mut cty) = peel(cinfo.ty, num_params) {
                        let mut ok_c = true;
                        let sf_start = struct_fields.len() as u32;
                        let mut tmp = Vec::with_capacity(nf as usize);
                        for fi in 0..nf {
                            let ce = self.exprs.entries[cty as usize];
                            if (ce.w0 & 0xF) as u8 != TAG_PI {
                                ok_c = false;
                                break;
                            }
                            let fdom = ce.w1;
                            let non_dep = fi == 0
                                || ((num_params + fi) < 63
                                    && loose_bvar_range(&self.exprs, fdom) <= num_params + fi
                                    && bvar_mask63(&self.exprs, fdom)
                                        .is_some_and(|m| (m & ((1u64 << fi) - 1)) == 0));
                            tmp.push((fdom, non_dep));
                            cty = ce.w2;
                        }
                        if ok_c {
                            struct_fields.extend_from_slice(&tmp);
                            struct_plans[oid] = StructFieldPlan {
                                ctor_name: ctors[0],
                                num_params: num_params as u16,
                                num_fields: nf as u16,
                                always_nonzero_sort: always_nz,
                                fields_start: sf_start,
                            };
                        }
                    }
                }
            } else if info.safety == Safety::Safe
                && !self.is_nat_backed(info.name)
                && let DeclKind::Def {
                    value: Some(body), ..
                } = info.kind
            {
                let mut cur = body;
                let mut r = 0u16;
                while r < 64 && (self.exprs.entries[cur as usize].w0 & 0xF) as u8 == TAG_LAM {
                    cur = self.exprs.entries[cur as usize].w2;
                    r += 1;
                }
                def_lam_arity[oid] = r as u8;
                if r <= 32 {
                    let ce = self.exprs.entries[cur as usize];
                    if (ce.w0 & 0xF) as u8 == TAG_PROJ && ce.w2 < u32::from(u16::MAX) {
                        def_projs[oid] = DefProjPlan {
                            struct_name: ce.w1,
                            fields_start: ce.w3,
                            arity: r,
                            num_fields: 0,
                            proj_idx: ce.w2 as u16,
                        };
                    } else {
                        args_buf.clear();
                        let head = unfold_apps(&self.exprs, cur, &mut args_buf);
                        let he = self.exprs.entries[head as usize];
                        if (he.w0 & 0xF) as u8 == TAG_CONST
                            && let Some(cinfo) = self.get(he.w1)
                            && cinfo.order_id < info.order_id
                            && let DeclKind::Constructor {
                                induct,
                                num_params,
                                num_fields,
                                ..
                            } = cinfo.kind
                            && num_fields > 0
                            && args_buf.len() == (num_params + num_fields) as usize
                        {
                            let f_start = def_proj_fields.len() as u32;
                            def_proj_fields.extend_from_slice(&args_buf[num_params as usize..]);
                            def_projs[oid] = DefProjPlan {
                                struct_name: induct,
                                fields_start: f_start,
                                arity: r,
                                num_fields: num_fields as u16,
                                proj_idx: 0,
                            };
                        }
                    }
                }
            }
        }

        SealedPlans {
            pin_ceiling: self.pin_order_ceiling(),
            name_to_order: self.const_idx.clone(),
            ind_total_arity,
            def_lam_arity,
            def_projs,
            def_proj_fields,
            struct_plans,
            struct_fields,
            rel_state: (0..n).map(|_| AtomicU8::new(0)).collect(),
            rel_untyped: (0..n).map(|_| AtomicU64::new(0)).collect(),
            rel_typed: (0..n).map(|_| AtomicU64::new(0)).collect(),
            mono_ground: (0..n).map(|_| AtomicU64::new(0)).collect(),
        }
    }

    /// Finalizes bulk import mode and precomputes shared structural plans for parallel workers.
    pub fn seal_shared(&mut self) {
        self.tc_saved.0 = None;
        set_bulk_import(&mut self.exprs, false);
        self.sealed_plans = Some(Arc::new(self.build_sealed_plans()));
    }

    pub(crate) fn pin_order_ceiling(&self) -> u32 {
        let mut pin = if self.nat_verified_at != u32::MAX {
            self.nat_verified_at
        } else {
            0
        };
        let w = &self.wk;
        let a = [
            w.nat,
            w.nat_zero,
            w.nat_succ,
            w.bool_ty,
            w.bool_false,
            w.bool_true,
            w.string_ty,
        ];
        let b = [
            w.string_mk,
            w.string_of_list,
            w.char_ty,
            w.char_of_nat,
            w.list_ty,
            w.list_nil,
            w.list_cons,
        ];
        for nm in a.into_iter().chain(b) {
            if let Some(i) = self.get(nm) {
                pin = pin.max(i.order_id + 1);
            }
        }
        pin
    }

    /// Captures a single-owner [`EnvMark`] watermark for O(|delta|) rollback.
    pub fn checkpoint(&mut self) -> EnvMark {
        let cur = (
            self.const_vec.len(),
            self.names.len(),
            self.exprs.mark(),
            self.levels.mark(),
        );
        assert!(
            self.sealed_watermark.is_none_or(|w| w == cur),
            "nested checkpoint with dirty state is forbidden"
        );
        self.seal_shared();
        let (em, lm) = (self.exprs.mark(), self.levels.mark());
        self.sealed_watermark = Some((self.const_vec.len(), self.names.len(), em, lm));
        EnvMark {
            names_mark: self.names.mark(),
            const_log_len: self.const_vec.len(),
            expr_mark: em,
            level_mark: lm,
            nat_verified: self.nat_verified,
            bool_verified: self.bool_verified,
            quot_initialized: self.quot_initialized,
        }
    }

    pub(crate) fn commit_checkpoint(&mut self) {
        self.sealed_watermark = None;
    }

    /// Rolls the environment back to `mark`.
    pub fn rollback(&mut self, mark: &EnvMark) {
        self.rollback_with(mark, |_| {});
    }

    /// Rolls the environment back to `mark`, invoking `on_remove` for each delta `NameId`.
    pub fn rollback_with(&mut self, mark: &EnvMark, mut on_remove: impl FnMut(NameId)) {
        if mark.const_log_len < self.const_vec.len() {
            for info in self.const_vec.drain(mark.const_log_len..).rev() {
                let name = info.name;
                if let Some(slot) = self.const_idx.get_mut(name as usize) {
                    *slot = u32::MAX;
                }
                let _ = self.sigs.remove(&name);
                let _ = self.axioms_used.remove(&name);
                on_remove(name);
            }
        }
        rewind_names(&mut self.names, mark.names_mark);
        self.const_idx.truncate(self.names.len());
        rewind_levels(&mut self.levels, mark.level_mark);
        rewind_exprs(&mut self.exprs, mark.expr_mark);
        self.nat_verified = mark.nat_verified;
        if !self.nat_verified {
            self.nat_verified_at = u32::MAX;
        }
        self.bool_verified = mark.bool_verified;
        self.quot_initialized = mark.quot_initialized;
        self.sealed_plans = None;
        let (em, lm) = (self.exprs.mark(), self.levels.mark());
        self.sealed_watermark = Some((self.const_vec.len(), self.names.len(), em, lm));
        if let Some(ref mut s) = self.tc_saved.0 {
            s.reset_all(&self.levels);
            s.expr_scratch.base_epoch = self.exprs.epoch();
        }
    }

    /// Attaches surface binder signature metadata for constant `name`.
    pub fn set_sig_meta(&mut self, name: NameId, meta: DeclSigMeta) {
        if !meta.params.is_empty() || !meta.val_binders.is_empty() {
            self.sigs.insert(name, meta);
        }
    }

    /// Looks up surface binder signature metadata for constant `name`.
    pub fn get_sig_meta(&self, name: NameId) -> Option<&DeclSigMeta> {
        self.sigs.get(&name)
    }

    /// Runs a single-threaded typechecker pass reusing persistent closed-term caches.
    pub fn with_tc<R>(&mut self, f: impl FnOnce(&mut crate::tc::TypeChecker<'_>) -> R) -> R {
        self.with_scoped_tc(|s| f(&mut s.tc))
    }

    /// Runs a persistent local-context [`crate::tc::ScopedTcSession`].
    pub fn with_scoped_tc<R>(
        &mut self,
        f: impl FnOnce(&mut crate::tc::ScopedTcSession<'_>) -> R,
    ) -> R {
        let epoch = self.exprs.epoch();
        let mut saved = self
            .tc_saved
            .0
            .take()
            .map_or_else(|| SavedTcState::new(&self.levels, epoch), |b| *b);
        if saved.expr_scratch.base_epoch != epoch
            || sync_level_scratch_base(&self.levels, &mut saved.level_scratch)
        {
            saved.reset_all(&self.levels);
            saved.expr_scratch.base_epoch = epoch;
        }
        let ceil = self.const_vec.len() as u32;
        let mut sess = crate::tc::ScopedTcSession::from_saved(self, saved, ceil);
        let res = f(&mut sess);
        let mut saved = sess.into_saved();
        merge_level_scratch(&mut self.levels, &mut saved.level_scratch);
        self.tc_saved.0 = Some(Box::new(saved));
        res
    }

    /// Runs a [`crate::tc::ScopedTcSession`] and commits the returned closed `ExprId` into `self.exprs`.
    pub fn with_scoped_expr<E>(
        &mut self,
        f: impl FnOnce(&mut crate::tc::ScopedTcSession<'_>) -> Result<ExprId, E>,
    ) -> Result<ExprId, E> {
        let id = self.with_scoped_tc(f)?;
        let sc = &self.tc_saved.0.as_ref().expect("tc_saved").expr_scratch;
        Ok(sc.commit_closed(&mut self.exprs, &self.levels, id))
    }

    /// Runs a [`crate::tc::ScopedTcSession`] and commits an optional pair of closed `ExprId`s into `self.exprs`.
    pub fn with_scoped_expr_opt_pair(
        &mut self,
        f: impl FnOnce(&mut crate::tc::ScopedTcSession<'_>) -> Option<(ExprId, ExprId)>,
    ) -> Option<(ExprId, ExprId)> {
        let (a, b) = self.with_scoped_tc(f)?;
        let sc = &self.tc_saved.0.as_ref().expect("tc_saved").expr_scratch;
        Some((
            sc.commit_closed(&mut self.exprs, &self.levels, a),
            sc.commit_closed(&mut self.exprs, &self.levels, b),
        ))
    }

    /// Number of admitted constants in the environment.
    pub fn len(&self) -> usize {
        self.const_vec.len()
    }

    /// Returns `true` when no constants have been admitted.
    pub fn is_empty(&self) -> bool {
        self.const_vec.is_empty()
    }

    /// Looks up a constant by [`NameId`].
    #[inline(always)]
    pub fn get(&self, name: NameId) -> Option<&ConstantInfo> {
        let idx = *self.const_idx.get(name as usize)?;
        (idx != u32::MAX).then(|| &self.const_vec[idx as usize])
    }

    /// Looks up a constant visible strictly before `order_ceiling`.
    #[inline(always)]
    pub fn get_visible(&self, name: NameId, order_ceiling: u32) -> Option<&ConstantInfo> {
        self.get(name).filter(|info| info.order_id < order_ceiling)
    }

    /// Returns `true` if `name` is already declared.
    pub fn contains(&self, name: NameId) -> bool {
        self.get(name).is_some()
    }

    /// Sorted list of axiom names present in the environment.
    pub fn axiom_names(&self) -> Vec<String> {
        let mut out: Vec<_> = self
            .axioms_used
            .iter()
            .map(|&n| format_name(&self.names, n))
            .collect();
        out.sort();
        out
    }

    /// Inserts a newly verified [`ConstantInfo`], rejecting duplicate declarations.
    pub fn insert(&mut self, mut info: ConstantInfo) -> Result<(), KernelError> {
        assert_eq!(
            info.ty & OPEN_EXPR_BIT,
            0,
            "open ExprId in ConstantInfo::ty"
        );
        match &info.kind {
            DeclKind::Def { value: Some(v), .. } => assert_eq!(v & OPEN_EXPR_BIT, 0),
            DeclKind::Recursor { rules, .. } => {
                assert!(rules.iter().all(|r| (r.rhs & OPEN_EXPR_BIT) == 0));
            }
            _ => {}
        }
        if self.contains(info.name) {
            let d = format_name(&self.names, info.name);
            return Err(KernelError::new(Some(d), "duplicate declaration name"));
        }
        let idx = self.const_vec.len() as u32;
        info.order_id = idx;
        if matches!(info.kind, DeclKind::Axiom) {
            self.axioms_used.insert(info.name);
        }
        let is_quot = matches!(info.kind, DeclKind::Quot(_));
        let name = info.name;
        if (name as usize) >= self.const_idx.len() {
            self.const_idx
                .resize((name as usize + 1).next_power_of_two(), u32::MAX);
        }
        self.const_idx[name as usize] = idx;
        self.const_vec.push(info);
        let wk = self.wk;
        let str_deps = [
            wk.string_of_list,
            wk.string_mk,
            wk.list_cons,
            wk.list_nil,
            wk.char_ty,
            wk.char_of_nat,
        ];
        if is_quot || str_deps.contains(&name) {
            self.tc_saved.0 = None;
        }
        let prev = (self.nat_verified, self.bool_verified);
        if name == wk.nat_succ || name == wk.nat {
            self.refresh_nat_verified();
        }
        if name == wk.bool_true || name == wk.bool_ty {
            self.refresh_bool_verified();
        }
        if (self.nat_verified, self.bool_verified) != prev {
            self.tc_saved.0 = None;
        }
        Ok(())
    }

    fn is_std_ctor(&self, cid: NameId, idx: u32, nf: u32) -> Option<ExprId> {
        let c = self.get(cid)?;
        matches!(c.kind, DeclKind::Constructor { num_fields, cidx, .. } if num_fields == nf && cidx == idx).then_some(c.ty)
    }

    fn check_2ctor_ind(&self, ty_id: NameId, c0: NameId, c1: NameId, nf1: u32) -> Option<ExprId> {
        let ind = self.get(ty_id)?;
        (ind.safety == Safety::Safe
            && ind.level_params.is_empty()
            && expr_view(&self.exprs, ind.ty) == ExprView::Sort(LEVEL_ONE)
            && matches!(&ind.kind, DeclKind::Inductive { num_params: 0, num_indices: 0, ctors, all, .. }
                if all.as_slice() == [ty_id] && ctors.as_slice() == [c0, c1])
            && self.is_std_ctor(c0, 0, 0).is_some())
        .then(|| self.is_std_ctor(c1, 1, nf1))
        .flatten()
    }

    fn refresh_nat_verified(&mut self) {
        if let Some(sty) = self.check_2ctor_ind(self.wk.nat, self.wk.nat_zero, self.wk.nat_succ, 1)
            && let ExprView::Pi(_, _, dom, cod) = expr_view(&self.exprs, sty)
            && matches!((expr_view(&self.exprs, dom), expr_view(&self.exprs, cod)),
                (ExprView::Const(dn, ds), ExprView::Const(cn, cs))
                if dn == self.wk.nat && cn == self.wk.nat && ds.is_empty() && cs.is_empty())
        {
            (self.nat_verified, self.nat_verified_at) = (true, self.const_vec.len() as u32);
        }
    }

    fn refresh_bool_verified(&mut self) {
        let w = &self.wk;
        self.bool_verified |= self
            .check_2ctor_ind(w.bool_ty, w.bool_false, w.bool_true, 0)
            .is_some();
    }

    pub(crate) fn nat_wf(&self) -> (u32, u32) {
        (self.nat_verified_at, 0)
    }

    pub(crate) fn str_wf(&self) -> (u32, u32) {
        let mo = match (self.nat_verified, self.get(self.wk.string_ty)) {
            (true, Some(si)) => self.nat_verified_at.max(si.order_id.saturating_add(1)),
            _ => u32::MAX,
        };
        (mo, 0)
    }

    pub(crate) fn sort_wf(&self, u: LevelId) -> (u32, u32) {
        (0, fold_pm(level_param_mask(&self.levels, u)))
    }

    pub(crate) fn const_wf(&self, cname: NameId, us: &[LevelId]) -> (u32, u32) {
        match self.get(cname) {
            Some(i) if i.safety == Safety::Safe && us.len() == i.level_params.len() => {
                let pm = us
                    .iter()
                    .fold(0u32, |m, &u| m | fold_pm(level_param_mask(&self.levels, u)));
                (i.order_id.saturating_add(1), pm)
            }
            _ => (u32::MAX, 0),
        }
    }

    /// Propagates O(1) bottom-up `(safe_max_order, param_mask)` summary when `e` is constructed.
    pub fn record_expr_wf(&self, cache: &mut WfCache, e: ExprId) {
        let ent = self.exprs.entries[e as usize];
        let wf = match (ent.w0 & 0xF) as u8 {
            TAG_BVAR => (0, 0),
            TAG_NAT => self.nat_wf(),
            TAG_STR => self.str_wf(),
            TAG_SORT => self.sort_wf(ent.w1),
            TAG_CONST => self.const_wf(
                ent.w1,
                if ent.w3 == 0 {
                    &[]
                } else {
                    expr_level_slice(&self.exprs, BankSlice::from_raw(ent.w2, ent.w3))
                },
            ),
            TAG_APP | TAG_LAM | TAG_PI => cache.node_pair(ent.w1, ent.w2),
            TAG_LET => cache.node_triple(ent.w1, ent.w2, ent.w3),
            TAG_PROJ => cache.node_one(ent.w3),
            _ => unreachable!(),
        };
        cache.put(e, wf);
    }

    /// Synchronizes `cache` with expressions appended directly to `self.exprs`
    /// outside bottom-up `"ie"` ingestion (such as quotient/inductive synthesis
    /// or pre-populated session arenas).
    pub fn sync_wf_cache(&self, cache: &mut WfCache) {
        let target = self.exprs.len();
        let start = cache.len();
        if start < target {
            for raw in (start as u32)..(target as u32) {
                self.record_expr_wf(cache, raw);
            }
        }
    }

    /// Monotonic-ceiling well-formedness check sharing an O(|E|) causal & 64-bit universe [`WfCache`].
    pub fn check_expr_wf_monotonic(
        &self,
        e: ExprId,
        level_params: &[NameId],
        caller_safety: Safety,
        order_ceiling: u32,
        allowed_self: &[NameId],
        cache: &mut WfCache,
    ) -> Result<(), KernelError> {
        if loose_bvar_range(&self.exprs, e) != 0 {
            return Err(kerr("expression contains loose bound variables"));
        }
        let allowed_mask =
            (allowed_level_param_mask(&self.levels, level_params) as u32) & !(1u32 << 31);
        let root_idx = e as usize;
        if let Some(rn) = cache.nodes.get(root_idx)
            && rn.order != u32::MAX
            && rn.order <= order_ceiling
            && (rn.params & !allowed_mask) == 0
        {
            return Ok(());
        }
        cache.ensure_cap(self.exprs.len());
        cache.clear_visited();
        let can_promote = caller_safety == Safety::Safe && allowed_self.is_empty();
        cache.stack.push((e, false));
        let res = (|| -> Result<(), KernelError> {
            while let Some((cur, post)) = cache.stack.pop() {
                let idx = cur as usize;
                if post {
                    if can_promote {
                        self.record_expr_wf(cache, cur);
                    }
                    continue;
                }
                let cn = cache.nodes[idx];
                if cn.order != u32::MAX
                    && cn.order <= order_ceiling
                    && (cn.params & !allowed_mask) == 0
                {
                    continue;
                }
                let (word, bit) = (idx >> 6, 1u64 << (cur & 63));
                if (cache.visited[word] & bit) != 0 {
                    continue;
                }
                if cache.visited[word] == 0 {
                    cache.touched.push(word);
                }
                cache.visited[word] |= bit;
                if can_promote {
                    cache.stack.push((cur, true));
                }
                match expr_view(&self.exprs, cur) {
                    ExprView::BVar(_) => {}
                    ExprView::NatVal(_) if !self.nat_verified => {
                        return Err(kerr("Nat literal used before valid Nat type"));
                    }
                    ExprView::StrVal(_)
                        if !self.nat_verified || !self.contains(self.wk.string_ty) =>
                    {
                        return Err(kerr("String literal used before String/Nat types"));
                    }
                    ExprView::NatVal(_) | ExprView::StrVal(_) => {}
                    ExprView::Sort(u) if !check_level_params(&self.levels, u, level_params) => {
                        return Err(kerr("undeclared universe parameter in Sort"));
                    }
                    ExprView::Sort(_) => {}
                    ExprView::Const(name, sl) => {
                        let Some(info) = self.get(name) else {
                            return Err(kerr(format!(
                                "unknown constant `{}`",
                                format_name(&self.names, name)
                            )));
                        };
                        if info.order_id >= order_ceiling && !allowed_self.contains(&name) {
                            return Err(kerr(format!(
                                "forward reference to constant `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                        if caller_safety == Safety::Safe && info.safety == Safety::Partial {
                            return Err(kerr(format!(
                                "safe declaration references partial constant `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                        if caller_safety != Safety::Unsafe && info.safety == Safety::Unsafe {
                            return Err(kerr(format!(
                                "non-unsafe declaration references unsafe constant `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                        let us = expr_level_slice(&self.exprs, sl);
                        if us.len() != info.level_params.len() {
                            return Err(kerr(format!(
                                "universe level arity mismatch on `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                        if us
                            .iter()
                            .any(|&u| !check_level_params(&self.levels, u, level_params))
                        {
                            return Err(kerr(format!(
                                "undeclared universe parameter in `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                    }
                    ExprView::App(f, a) | ExprView::Lam(_, _, f, a) | ExprView::Pi(_, _, f, a) => {
                        cache.stack.extend([(a, false), (f, false)]);
                    }
                    ExprView::Let(_, t, v, b) => {
                        cache.stack.extend([(b, false), (v, false), (t, false)])
                    }
                    ExprView::Proj(_, _, s) => cache.stack.push((s, false)),
                }
            }
            Ok(())
        })();
        cache.clear_visited();
        res
    }

    /// Checks static well-formedness against all currently admitted constants.
    pub fn check_expr_wf(
        &self,
        e: ExprId,
        level_params: &[NameId],
        caller_safety: Safety,
    ) -> Result<(), KernelError> {
        self.check_expr_wf_monotonic(
            e,
            level_params,
            caller_safety,
            u32::MAX,
            &[],
            &mut WfCache::new(),
        )
    }

    /// Verifies static well-formedness of closed `e` and mints a sealed [`WfExpr`] capability token.
    pub fn mint_wf(
        &self,
        e: ExprId,
        level_params: &[NameId],
        caller_safety: Safety,
    ) -> Result<WfExpr, KernelError> {
        let Some(tok) = mint_wf_expr(&self.exprs, e) else {
            return Err(kerr(
                "expression is out-of-bounds or contains loose bound variables",
            ));
        };
        self.check_expr_wf(e, level_params, caller_safety)?;
        Ok(tok)
    }
}

impl Environment {
    #[inline(always)]
    pub(crate) fn lookup_visible<'a>(
        &'a self,
        local: Option<&'a FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
    ) -> Option<&'a ConstantInfo> {
        if let Some(lc) = local
            && let Some(info) = lc.get(&cname)
        {
            return Some(info);
        }
        self.get_visible(cname, ceil)
    }
    pub(crate) fn nat_binop(&self, c: NameId) -> Option<crate::syntax::NatOp> {
        use crate::syntax::NatOp::*;
        let w = &self.wk;
        let t1 = [
            (w.nat_add, Add),
            (w.nat_sub, Sub),
            (w.nat_mul, Mul),
            (w.nat_pow, Pow),
            (w.nat_div, Div),
        ];
        let t2 = [
            (w.nat_mod, Mod),
            (w.nat_gcd, Gcd),
            (w.nat_beq, Beq),
            (w.nat_ble, Ble),
            (w.nat_land, Land),
        ];
        let t3 = [
            (w.nat_lor, Lor),
            (w.nat_xor, Xor),
            (w.nat_shl, Shl),
            (w.nat_shr, Shr),
        ];
        t1.into_iter()
            .chain(t2)
            .chain(t3)
            .find_map(|(k, op)| (k == c).then_some(op))
    }
    pub(crate) fn is_nat_prim(&self, cname: NameId) -> bool {
        cname == self.wk.nat_succ || self.nat_binop(cname).is_some()
    }
    pub(crate) fn is_nat_backed(&self, cname: NameId) -> bool {
        self.is_nat_prim(cname)
            || matches!(name_view(&self.names, cname), NameView::Str(p, _) | NameView::Num(p, _) if self.is_nat_prim(p))
    }

    pub(crate) fn single_ctor_struct<'a>(
        &'a self,
        local: Option<&'a FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        ind_name: NameId,
        allow_rec: bool,
    ) -> Option<(&'a ConstantInfo, NameId, u32, u32)> {
        let ind_info = self.lookup_visible(local, ceil, ind_name)?;
        let DeclKind::Inductive {
            num_params,
            num_indices: 0,
            ref ctors,
            is_rec,
            ..
        } = ind_info.kind
        else {
            return None;
        };
        if !allow_rec && is_rec {
            return None;
        }
        let &[ctor_name] = ctors.as_slice() else {
            return None;
        };
        let DeclKind::Constructor {
            num_params: cp,
            num_fields,
            ..
        } = self.lookup_visible(local, ceil, ctor_name)?.kind
        else {
            return None;
        };
        (cp == num_params).then_some((ind_info, ctor_name, num_params, num_fields))
    }

    pub(crate) fn is_partial_eta_cand(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
        len: u32,
    ) -> bool {
        let Some(info) = self.lookup_visible(local, ceil, cname) else {
            return false;
        };
        match &info.kind {
            DeclKind::Constructor {
                induct,
                num_params,
                num_fields,
                ..
            } => {
                len < num_params + num_fields
                    && self
                        .single_ctor_struct(local, ceil, *induct, false)
                        .is_some()
            }
            DeclKind::Recursor {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                k,
                ..
            } => {
                len <= num_params + num_motives + num_minors + num_indices
                    && (*k
                        || (all.len() == 1
                            && self
                                .single_ctor_struct(local, ceil, all[0], false)
                                .is_some()))
            }
            _ => false,
        }
    }

    fn strip_pis(exprs: &TcExprs<'_>, mut ty: ExprId, n: usize) -> Option<ExprId> {
        for _ in 0..n {
            let ce = exprs.entry(ty);
            ((ce.w0 & 0xF) as u8 == TAG_PI).then_some(())?;
            ty = ce.w2;
        }
        Some(ty)
    }

    pub(crate) fn const_pos_sort(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &TcExprs<'_>,
        scratch: &LevelScratch,
        cname: NameId,
        len: usize,
    ) -> bool {
        self.lookup_visible(local, ceil, cname)
            .and_then(|i| Self::strip_pis(exprs, i.ty, len))
            .is_some_and(|s| {
                let se = exprs.entry(s);
                (se.w0 & 0xF) as u8 == TAG_SORT
                    && level_is_always_nonzero(&(&self.levels, scratch), se.w1)
            })
    }

    pub(crate) fn const_not_proof(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &TcExprs<'_>,
        scratch: &LevelScratch,
        cname: NameId,
        len: u32,
    ) -> bool {
        let Some(cod) = self
            .lookup_visible(local, ceil, cname)
            .and_then(|i| Self::strip_pis(exprs, i.ty, len as usize))
        else {
            return false;
        };
        if (exprs.entry(cod).w0 & 0xF) as u8 == TAG_SORT {
            return true;
        }
        let (h, arity) = exprs.app_head_and_arity(cod);
        let he = exprs.entry(h);
        (he.w0 & 0xF) as u8 == TAG_CONST
            && self.const_pos_sort(local, ceil, exprs, scratch, he.w1, arity)
    }

    fn codomain_is_prop(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &TcExprs<'_>,
        mut cur: ExprId,
        mut rem: usize,
        mut depth: u8,
    ) -> bool {
        loop {
            while rem > 0 && (exprs.entry(cur).w0 & 0xF) as u8 == TAG_PI {
                cur = exprs.entry(cur).w2;
                rem -= 1;
            }
            let ce = exprs.entry(cur);
            let tag = (ce.w0 & 0xF) as u8;
            if rem == 0 && tag == TAG_SORT {
                return ce.w1 == LEVEL_ZERO;
            }
            if tag == TAG_LET {
                cur = ce.w3;
                continue;
            }
            if depth >= 4 {
                return false;
            }
            let (h, app_arity) = exprs.app_head_and_arity(cur);
            let he = exprs.entry(h);
            if (he.w0 & 0xF) as u8 != TAG_CONST {
                return false;
            }
            let Some(&DeclKind::Def {
                value: Some(mut body),
                ..
            }) = self.lookup_visible(local, ceil, he.w1).map(|i| &i.kind)
            else {
                return false;
            };
            for _ in 0..app_arity {
                let be = exprs.entry(body);
                if (be.w0 & 0xF) as u8 != TAG_LAM {
                    return false;
                }
                body = be.w2;
            }
            cur = body;
            depth += 1;
        }
    }

    fn is_syn_prop(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &TcExprs<'_>,
        e: ExprId,
        doms: &mut Vec<ExprId>,
    ) -> bool {
        let ent = exprs.entry(e);
        let etag = (ent.w0 & 0xF) as u8;
        if etag == TAG_PI || etag == TAG_LET {
            doms.push(ent.w1);
            let next = if etag == TAG_PI { ent.w2 } else { ent.w3 };
            let r = self.is_syn_prop(local, ceil, exprs, next, doms);
            doms.pop();
            return r;
        }
        let (e, arity) = exprs.app_head_and_arity(e);
        let he = exprs.entry(e);
        let head_ty = match (he.w0 & 0xF) as u8 {
            TAG_CONST => match self.lookup_visible(local, ceil, he.w1) {
                Some(info) => info.ty,
                None => return false,
            },
            TAG_BVAR => match doms.len().checked_sub(he.w1 as usize + 1) {
                Some(i) => doms[i],
                None => return false,
            },
            _ => return false,
        };
        self.codomain_is_prop(local, ceil, exprs, head_ty, arity, 0)
    }

    pub(crate) fn valid_nat_def(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
    ) -> bool {
        self.lookup_visible(local, ceil, cname).is_some_and(|i| {
            i.safety == Safety::Safe
                && i.level_params.is_empty()
                && matches!(i.kind, DeclKind::Def { value: Some(_), .. })
        })
    }

    pub(crate) fn val_not_proof(
        &self,
        bank: &ValBank,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &TcExprs<'_>,
        scratch: &LevelScratch,
        v: ValId,
    ) -> bool {
        let m_ty = val_memo(bank, v).ty;
        if m_ty != NONE {
            let ty_v = m_ty & !CHECKED_BIT;
            if matches!(decode_val(bank, ty_v), ValView::Sort(_)) {
                return true;
            }
            let s_ty = val_memo(bank, ty_v).ty;
            if s_ty != NONE
                && let ValView::Sort(l) = decode_val(bank, s_ty & !CHECKED_BIT)
            {
                return level_is_always_nonzero(&(&self.levels, scratch), l);
            }
        }
        match decode_val(bank, v) {
            ValView::Sort(_)
            | ValView::Pi(..)
            | ValView::NatSmall(_)
            | ValView::NatBig(_)
            | ValView::Str(_) => true,
            ValView::Neu(Head::Const(cname, _), _, len) => {
                self.const_not_proof(local, ceil, exprs, scratch, cname, len)
            }
            ValView::Neu(Head::Local(lidx), _, 0) => {
                match decode_val(bank, bank.locals[lidx as usize].1) {
                    ValView::Sort(_) => true,
                    ValView::Neu(Head::Const(tc_name, _), _, len) => {
                        self.const_pos_sort(local, ceil, exprs, scratch, tc_name, len as usize)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub(crate) fn const_relevant_mask64(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &TcExprs<'_>,
        cname: NameId,
        count: usize,
        typed: bool,
    ) -> u64 {
        let capped = count.min(64);
        let mut mask = if capped == 64 {
            u64::MAX
        } else {
            (1u64 << capped) - 1
        };
        if self.is_nat_prim(cname) {
            return mask;
        }
        let Some(info) = self.lookup_visible(local, ceil, cname) else {
            return mask;
        };
        if let DeclKind::Def {
            value: Some(mut body),
            ..
        } = info.kind
        {
            let mut consumed = 0usize;
            while consumed < capped && (exprs.entry(body).w0 & 0xF) as u8 == TAG_LAM {
                (body, consumed) = (exprs.entry(body).w2, consumed + 1);
            }
            if consumed > 0
                && let Some(mut rem) = exprs.bvar_mask63(body)
            {
                mask &= !if consumed == 64 {
                    u64::MAX
                } else {
                    (1u64 << consumed) - 1
                };
                while rem != 0 {
                    let j = rem.trailing_zeros() as usize;
                    rem &= rem - 1;
                    if let Some(arg_i) = consumed.checked_sub(j + 1) {
                        mask |= 1u64 << arg_i;
                    }
                }
            }
        }
        if typed {
            let (mut ty, mut doms) = (info.ty, Vec::new());
            for i in 0..capped {
                let te = exprs.entry(ty);
                if (te.w0 & 0xF) as u8 != TAG_PI {
                    break;
                }
                if ((mask >> i) & 1) != 0 && self.is_syn_prop(local, ceil, exprs, te.w1, &mut doms)
                {
                    mask &= !(1u64 << i);
                }
                doms.push(te.w1);
                ty = te.w2;
            }
        }
        mask
    }
}

/// Persistent local-context [`crate::tc::TypeChecker`] session preserving caches across binder scopes.
pub struct ScopedTcSession<'env> {
    /// Underlying persistent kernel [`crate::tc::TypeChecker`].
    pub tc: crate::tc::TypeChecker<'env>,
    scope_fvars: Vec<FVarId>,
    scope_fvar_exprs: Vec<ExprId>,
}

impl<'env> ScopedTcSession<'env> {
    /// Creates a new [`ScopedTcSession`] over `env`.
    pub fn new(env: &'env Environment) -> Self {
        Self::from_saved(
            env,
            SavedTcState::new(&env.levels, env.exprs.epoch()),
            env.len() as u32,
        )
    }

    pub(crate) fn from_saved(
        env: &'env Environment,
        saved: SavedTcState,
        persist_ceiling: u32,
    ) -> Self {
        Self {
            tc: crate::tc::TypeChecker::from_saved(env, saved, persist_ceiling),
            scope_fvars: Vec::new(),
            scope_fvar_exprs: Vec::new(),
        }
    }

    pub(crate) fn into_saved(self) -> SavedTcState {
        self.tc.into_saved()
    }

    /// Current active binder depth `D`.
    pub fn depth(&self) -> usize {
        self.scope_fvars.len()
    }

    /// Active `FVarId`s ordered outermost-to-innermost.
    pub fn fvars(&self) -> &[FVarId] {
        &self.scope_fvars
    }

    /// Replaces loose `BVar(0..D)` in `bvar_expr` with active `FVar`s.
    pub fn open_bvars(&mut self, bvar_expr: ExprId) -> ExprId {
        self.tc
            .exprs
            .instantiate_rev(bvar_expr, &self.scope_fvar_exprs)
    }

    /// Abstracts active `FVar`s `[0..D]` back into `BVar(D-1)..BVar(0)`.
    pub fn close_to_bvars(&mut self, open_expr: ExprId) -> ExprId {
        self.tc.exprs.abstract_fvars(open_expr, &self.scope_fvars)
    }

    /// Pushes a binder whose domain and optional value are already `FVar`-opened.
    pub fn push_binder_open(
        &mut self,
        dom_open: ExprId,
        val_open: Option<ExprId>,
    ) -> (FVarId, ExprId) {
        let (fv, fv_e) = self.tc.push_local_with_id(dom_open, val_open);
        self.scope_fvars.push(fv);
        self.scope_fvar_exprs.push(fv_e);
        (fv, fv_e)
    }

    /// Pops the innermost binder.
    pub fn pop_binder(&mut self) {
        self.scope_fvars.pop();
        self.scope_fvar_exprs.pop();
    }

    /// Infers the `FVar`-opened type of `open_expr`.
    pub fn infer_open(&mut self, open_expr: ExprId) -> Result<ExprId, KernelError> {
        self.tc.infer_type(open_expr)
    }

    /// Weak-head normalizes `open_expr`.
    pub fn whnf_open(&mut self, open_expr: ExprId) -> Result<ExprId, KernelError> {
        self.tc.whnf(open_expr)
    }

    /// Checks typed definitional equality on two `FVar`-opened expressions.
    pub fn is_def_eq_open(&mut self, a_open: ExprId, b_open: ExprId) -> Result<bool, KernelError> {
        self.tc.is_def_eq(a_open, b_open)
    }

    /// Ensures `ty_open` is a `Sort(u)` and returns `u`.
    pub fn ensure_sort_open(&mut self, ty_open: ExprId) -> Result<LevelId, KernelError> {
        self.tc.ensure_type_sort(ty_open)
    }
}

pub(crate) const WORKER_QUOTA_BYTES: usize = 32 * 1024 * 1024;
pub(crate) const OPEN_QUOTA_BYTES: usize = 4 * 1024 * 1024;
pub(crate) const EXTENDED_STACK_BUDGET: usize = 10 * 1024 * 1024;
const GLOBAL_HARD_CAP_BYTES: usize = 4 * 1024 * 1024 * 1024;
static ACTIVE_OVERLAY_BYTES: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[inline(never)]
pub(crate) fn stack_addr() -> usize {
    let x = 0usize;
    core::ptr::from_ref(core::hint::black_box(&x)).addr()
}

pub(crate) struct MemQuotaGuard(pub(crate) usize);

impl MemQuotaGuard {
    pub(crate) fn reset(&mut self) {
        if self.0 != 0 {
            ACTIVE_OVERLAY_BYTES.fetch_sub(self.0, std::sync::atomic::Ordering::Relaxed);
            self.0 = 0;
        }
    }
    pub(crate) fn update(&mut self, cur: usize) -> bool {
        let prev = core::mem::replace(&mut self.0, cur);
        let tot = if cur >= prev {
            ACTIVE_OVERLAY_BYTES.fetch_add(cur - prev, std::sync::atomic::Ordering::Relaxed)
                + (cur - prev)
        } else {
            ACTIVE_OVERLAY_BYTES
                .fetch_sub(prev - cur, std::sync::atomic::Ordering::Relaxed)
                .saturating_sub(prev - cur)
        };
        tot <= GLOBAL_HARD_CAP_BYTES
    }
}

impl Drop for MemQuotaGuard {
    fn drop(&mut self) {
        self.reset();
    }
}

#[cold]
#[inline(never)]
pub(crate) fn run_on_extended_stack<T: Send>(
    f: impl FnOnce(usize) -> T + Send,
) -> Result<T, Option<String>> {
    std::thread::scope(|sc| {
        let b = std::thread::Builder::new().stack_size(16 * 1024 * 1024);
        let h = b
            .spawn_scoped(sc, || f(stack_addr()))
            .map_err(|e| Some(format!("stack extension failed: {e}")))?;
        h.join().map_err(|_| None)
    })
}

/// Lifetime-free parallel worker state owning open expression scratch and NbE value caches.
pub struct WorkerTcSession {
    saved: Option<SavedTcState>,
    stack_top: usize,
    ext_stack: bool,
}

impl WorkerTcSession {
    /// Creates a worker session from an [`Environment`].
    pub fn new(env: &Environment) -> Self {
        Self {
            saved: Some(SavedTcState::new(&env.levels, env.exprs.epoch())),
            stack_top: 0,
            ext_stack: false,
        }
    }

    /// Enables 12 MiB stack budget on dedicated 16 MiB worker threads.
    pub fn set_extended_stack(&mut self) {
        self.ext_stack = true;
    }

    /// Snapshots current accumulated [`crate::perf::TcCounters`].
    pub fn counters(&self) -> crate::perf::TcCounters {
        let s = self.saved.as_ref().expect("saved");
        #[cfg(not(feature = "tc-stats"))]
        {
            s.counters
        }
        #[cfg(feature = "tc-stats")]
        {
            let mut c = s.counters;
            c.sync_bank(&s.bank_stats);
            c
        }
    }

    /// Executes `f` against `env` at `order_ceiling` with an optional worker-local constant overlay.
    pub fn with_tc<'a, T>(
        &mut self,
        env: &'a Environment,
        order_ceiling: u32,
        local_consts: Option<&'a FlatMap<NameId, ConstantInfo>>,
        allow_quota_reset: bool,
        f: impl FnOnce(&mut crate::tc::TypeChecker<'a>) -> T,
    ) -> T {
        if self.stack_top == 0 {
            self.stack_top = stack_addr();
        }
        let mut tc = crate::tc::TypeChecker::enter_worker(
            env,
            self.saved.take().expect("saved"),
            (self.stack_top, self.ext_stack),
            (order_ceiling, local_consts, allow_quota_reset),
        );
        let res = f(&mut tc);
        self.saved = Some(tc.into_saved());
        res
    }

    pub(crate) fn commit_recs_and_levels(
        &mut self,
        dst_exprs: &mut ExprBank,
        dst_levels: &mut LevelBank,
        recs: &mut [crate::induct::RawRec],
    ) {
        if let Some(ref mut s) = self.saved {
            merge_level_scratch(dst_levels, &mut s.level_scratch);
            for r in recs {
                r.ty = s.expr_scratch.commit_closed(dst_exprs, dst_levels, r.ty);
                for rule in &mut r.rules {
                    rule.rhs = s
                        .expr_scratch
                        .commit_closed(dst_exprs, dst_levels, rule.rhs);
                }
            }
        }
    }

    pub(crate) fn finish_inductive_block(&mut self) {
        if let Some(s) = &mut self.saved {
            s.finish_local_consts();
        }
    }
}

pub(crate) const HOT_NEVER: u32 = 1 << 30;
pub(crate) const HOT_RULE: u32 = 1 << 31;
pub(crate) const V_PFAIL: u8 = 16;

#[derive(Clone, Copy)]
pub(crate) enum DNode {
    Fail,
    Leaf(ValId),
    Split(u16, u32, u16),
}

pub(crate) struct SavedTcState {
    pub(crate) bank: ValBank,
    pub(crate) expr_scratch: OpenExprScratch,
    pub(crate) level_scratch: LevelScratch,
    pub(crate) subs: LevelSubTable,
    pub(crate) it: [[IdTable; 3]; 2],
    pub(crate) wm: [WordMap<u32>; 3],
    pub(crate) wm64: [WordMap<u64>; 3],
    pub(crate) wm64_1_keys: Vec<u64>,
    pub(crate) verdicts: [WordMap<u8>; 2],
    pub(crate) rec_rules: FlatMap<(NameId, u32, LevelSliceId), ValId>,
    pub(crate) ec2: [EpochCache<[u32; 2], u32>; 4],
    pub(crate) ec_open: [EpochCache<u64, u32>; 2],
    pub(crate) app_memo: Vec<OpenAppSlot>,
    pub(crate) mono_consts: Vec<MonoConstSlot>,
    pub(crate) seen_pi: [u64; SEEN_PI_WORDS],
    pub(crate) prunes: EpochCache<(FrameId, u64), FrameId>,
    pub(crate) checked_lam: EpochCache<[u32; 4], bool>,
    pub(crate) drules: Vec<(u16, u32)>,
    pub(crate) dnodes: Vec<DNode>,
    pub(crate) dbranches: Vec<(NameId, LevelSliceId, u16, u16, u32)>,
    pub(crate) dnodes_pinned: usize,
    pub(crate) open_pin: OpenPinMark,
    pub(crate) zeta_memo: [WordMap<u32>; 2],
    pub(crate) fvar_decls: Vec<(ExprId, Option<ExprId>, ValId)>,
    pub(crate) fvar_base: u32,
    pub(crate) next_local_uid: u32,
    pub(crate) derivations: u32,
    pub(crate) last_ceiling: u32,
    pub(crate) last_prims: (bool, bool),
    pub(crate) had_local_consts: bool,
    pub(crate) tainted: bool,
    pub(crate) sealed_plans: Option<Arc<SealedPlans>>,
    pub(crate) counters: TcCounters,
    #[cfg(feature = "tc-stats")]
    pub(crate) bank_stats: crate::perf::BankStats,
}

impl SavedTcState {
    pub(crate) fn new(base_levels: &LevelBank, base_epoch: u64) -> Self {
        let mut s = Self {
            bank: ValBank::new(),
            expr_scratch: OpenExprScratch::new(base_epoch),
            level_scratch: LevelScratch::new(base_levels),
            subs: LevelSubTable::new(),
            it: [
                [512, 1_024, 128].map(IdTable::with_capacity),
                [512, 1_024, 128].map(IdTable::with_capacity),
            ],
            wm: [1_024, 1_024, 128].map(WordMap::with_capacity),
            wm64: [512, 256, 128].map(WordMap::with_capacity),
            wm64_1_keys: Vec::with_capacity(128),
            verdicts: [WordMap::with_capacity(512), WordMap::with_capacity(512)],
            rec_rules: FlatMap::with_capacity(128),
            ec2: [4_096, 2_048, 4_096, 2_048].map(EpochCache::with_capacity),
            ec_open: core::array::from_fn(|_| EpochCache::with_capacity(512)),
            app_memo: vec![OpenAppSlot::EMPTY; APP_MEMO_CAP],
            mono_consts: vec![MonoConstSlot::EMPTY; MONO_CONST_CAP],
            seen_pi: [0u64; SEEN_PI_WORDS],
            prunes: EpochCache::with_capacity(1_024),
            checked_lam: EpochCache::with_capacity(2_048),
            drules: Vec::new(),
            dnodes: Vec::new(),
            dbranches: Vec::new(),
            dnodes_pinned: 0,
            open_pin: OpenPinMark::default(),
            zeta_memo: [WordMap::new(), WordMap::new()],
            fvar_decls: Vec::new(),
            fvar_base: 0,
            next_local_uid: 1,
            derivations: 0,
            last_ceiling: 0,
            last_prims: (false, false),
            had_local_consts: false,
            tainted: false,
            sealed_plans: None,
            counters: TcCounters::default(),
            #[cfg(feature = "tc-stats")]
            bank_stats: crate::perf::BankStats::default(),
        };
        s.seed();
        s
    }

    fn seed(&mut self) {
        for (l, id) in [(LEVEL_ZERO, DUMMY_VAL), (LEVEL_ONE, SORT1_VAL)] {
            self.it[0][0].insert_unique(hash_u64_pair((l as u64) << 32, 0), id);
        }
    }

    #[cold]
    #[inline(never)]
    fn compact_dnodes_open(&mut self) {
        let mut dst_tier = ValTier::default();
        let mut dst_locals = Vec::new();
        let mut vmap = vec![NONE; self.bank.tiers[1].raws.len()];
        let mut fmap = vec![NONE; self.bank.tiers[1].frames.len()];
        let mut lmap = vec![NONE; self.bank.locals.len()];
        for nd in &mut self.dnodes {
            if let DNode::Leaf(r) = *nd {
                *nd = DNode::Leaf(remap_open_template(
                    &self.bank,
                    &mut dst_tier,
                    &mut dst_locals,
                    (&mut vmap, &mut fmap, &mut lmap),
                    r,
                ));
            }
        }
        self.bank.tiers[1] = dst_tier;
        self.bank.locals = dst_locals;
        self.open_pin = open_mark(&self.bank);
        self.dnodes_pinned = self.dnodes.len();
    }

    pub(crate) fn reset_open(&mut self) {
        (self.fvar_base, self.next_local_uid, self.derivations) = (0, 1, 0);
        self.had_local_consts = false;
        self.fvar_decls.clear();
        self.expr_scratch.clear();
        if self.dnodes.is_empty() {
            reset_open(&mut self.bank);
            self.open_pin = OpenPinMark::default();
            self.dnodes_pinned = 0;
        } else if self.dnodes.len() == self.dnodes_pinned {
            truncate_open(&mut self.bank, self.open_pin);
        } else {
            self.compact_dnodes_open();
        }
        clear_const_level_slices(&mut self.subs);
        for (t, k) in self.it[1].iter_mut().zip([16_384, 65_536, 4_096]) {
            t.clear_shrinking(k);
        }
        self.wm[2].clear_shrinking(2_048);
        self.verdicts[1].clear_shrinking(16_384);
        self.ec2[1].clear_shrinking(2_048);
        self.ec2[2].clear_shrinking(4_096);
        self.ec_open.iter_mut().for_each(|c| c.clear_shrinking(512));
        self.app_memo.fill(OpenAppSlot::EMPTY);
        self.prunes.clear_shrinking(1_024);
        self.checked_lam.clear_shrinking(2_048);
        self.zeta_memo.iter_mut().for_each(WordMap::clear);
    }

    pub(crate) fn reset_all(&mut self, base_levels: &LevelBank) {
        self.tainted = false;
        self.drules.clear();
        self.dnodes.clear();
        self.dbranches.clear();
        self.dnodes_pinned = 0;
        self.open_pin = OpenPinMark::default();
        self.wm64_1_keys.clear();
        self.wm64_1_keys.shrink_to(2_048);
        self.reset_open();
        reset_val_bank(&mut self.bank);
        reset_level_scratch(&mut self.level_scratch, base_levels);
        reset_level_subs(&mut self.subs);
        for (t, k) in self.it[0].iter_mut().zip([32_768, 131_072, 8_192]) {
            t.clear_shrinking(k);
        }
        for (m, k) in self.wm[..2].iter_mut().zip([65_536, 65_536]) {
            m.clear_shrinking(k);
        }
        for (m, k) in self.wm64.iter_mut().zip([8_192, 4_096, 1_024]) {
            m.clear_shrinking(k);
        }
        self.verdicts[0].clear_shrinking(16_384);
        self.rec_rules.clear();
        self.ec2[0].clear_shrinking(4_096);
        self.ec2[3].clear_shrinking(2_048);
        self.mono_consts.fill(MonoConstSlot::EMPTY);
        self.seen_pi.fill(0);
        self.seed();
    }

    pub(crate) fn finish_local_consts(&mut self) {
        if self.had_local_consts {
            #[cfg(feature = "tc-stats")]
            {
                self.bank_stats.verdict_clears += 1;
            }
            self.verdicts.iter_mut().for_each(WordMap::clear);
            self.ec_open.iter_mut().for_each(EpochCache::clear);
            self.app_memo.fill(OpenAppSlot::EMPTY);
            self.had_local_consts = false;
        }
    }

    pub(crate) fn open_used_bytes(&self) -> usize {
        let it1: usize = self.it[1].iter().map(IdTable::allocated_bytes).sum();
        let eco: usize = self.ec_open.iter().map(EpochCache::allocated_bytes).sum();
        let ecs = self.ec2[1].allocated_bytes() + self.ec2[2].allocated_bytes();
        let aux = self.wm[2].allocated_bytes() + self.verdicts[1].allocated_bytes();
        open_used_bytes(&self.bank)
            + self.expr_scratch.allocated_bytes()
            + it1
            + eco
            + ecs
            + aux
            + self.prunes.allocated_bytes()
            + self.checked_lam.allocated_bytes()
    }

    pub(crate) fn closed_used_bytes(&self) -> usize {
        let vb = val_used_bytes(&self.bank).saturating_sub(open_used_bytes(&self.bank));
        let it0: usize = self.it[0].iter().map(IdTable::allocated_bytes).sum();
        let wm64: usize = self.wm64.iter().map(WordMap::allocated_bytes).sum();
        let wms = self.wm[0].allocated_bytes()
            + self.wm[1].allocated_bytes()
            + self.verdicts[0].allocated_bytes();
        let ecs = self.ec2[0].allocated_bytes()
            + self.ec2[3].allocated_bytes()
            + self.rec_rules.allocated_bytes();
        let slots = self.app_memo.capacity() * core::mem::size_of::<OpenAppSlot>()
            + self.mono_consts.capacity() * core::mem::size_of::<MonoConstSlot>()
            + core::mem::size_of::<[u64; SEEN_PI_WORDS]>();
        let dt = self.drules.capacity() * 8
            + self.dnodes.capacity() * 12
            + self.dbranches.capacity() * 20;
        vb + self.level_scratch.allocated_bytes()
            + self.subs.allocated_bytes()
            + it0
            + wm64
            + wms
            + ecs
            + slots
            + dt
            + self.wm64_1_keys.capacity() * 8
    }

    pub(crate) fn approx_used_bytes(&self) -> usize {
        self.closed_used_bytes() + self.open_used_bytes()
    }
    #[inline(always)]
    pub(crate) fn hc_intern(&mut self, v: ValRaw, open: bool) -> ValId {
        hc_val(&mut self.bank, &mut self.it, v, open)
    }

    #[inline(always)]
    pub(crate) fn mk_sort(&mut self, l: LevelId) -> ValId {
        match l {
            LEVEL_ZERO => DUMMY_VAL,
            LEVEL_ONE => SORT1_VAL,
            _ => self.hc_intern(ValRaw([(l as u64) << 32, 0]), false),
        }
    }

    #[inline(always)]
    pub(crate) fn mk_nat_u64(&mut self, n: u64) -> ValId {
        if n < SMALL_NAT_CAP {
            NAT0_VAL + n as u32
        } else {
            self.hc_intern(ValRaw([VT_NATS, n]), false)
        }
    }
    pub(crate) fn mk_nat(&mut self, n: NatLit) -> ValId {
        match n.as_u64() {
            Some(v) => self.mk_nat_u64(v),
            None => {
                let ni = self.bank.nats.len() as u32;
                self.bank.nats.push(n);
                push_val(
                    &mut self.bank,
                    ValRaw([((ni as u64) << 32) | VT_NATB, 0]),
                    false,
                )
            }
        }
    }
    pub(crate) fn mk_local_raw(&mut self, uid: u32, ty: ValId, let_val: ValId) -> ValId {
        let li = self.bank.locals.len() as u32;
        self.bank.locals.push((uid, ty, let_val));
        let v = push_val(
            &mut self.bank,
            ValRaw([((li as u64) << 32) | VT_NEU, 0]),
            true,
        );
        if let_val == NONE && (val_raw(&self.bank, ty).0[0] & 7) == VT_SORT {
            let fp = (mix64(0xD1B5_4A32_D192_ED03 ^ (uid as u64)) as u32) | 1;
            set_rigid_fp(&mut self.bank, v, fp);
        }
        v
    }
    pub(crate) fn conv_local(&mut self, depth: u32, dom: ValId) -> ValId {
        let key = pack_u64(depth, dom);
        let h = mix64(key);
        if let Some(&v) = self.wm[2].get_with_hash(h, key) {
            return v;
        }
        let uid = self.next_local_uid;
        self.next_local_uid += 1;
        let v = self.mk_local_raw(uid, dom, NONE);
        self.wm[2].insert_with_hash(h, key, v);
        v
    }

    #[inline(always)]
    pub(crate) fn const_lslice(
        &mut self,
        exprs: &TcExprs<'_>,
        base_levels: &LevelBank,
        sub: LevelSubId,
        cur: ExprId,
        ce: ExprEntry,
    ) -> LevelSliceId {
        if ce.w3 == 0 {
            return EMPTY_LEVELS;
        }
        let eff = if (ce.w0 & ((FLAG_HAS_LEVEL_PARAM as u32) << 4)) != 0 {
            sub
        } else {
            ID_LEVEL_SUB
        };
        if ce.w3 == 1 {
            let (lb, li) = exprs.bank(ce.w2);
            let u = lb.llists[li as usize];
            let l = if eff == ID_LEVEL_SUB {
                u
            } else {
                apply_level_sub(
                    &mut self.subs,
                    &mut (base_levels, &mut self.level_scratch),
                    eff,
                    u,
                )
            };
            return intern_level_1(&mut self.subs, l);
        }
        let h = hash_u32x2(cur, eff);
        if let Some(ls) = probe_const_level_slice(&self.subs, h, cur, eff) {
            return ls;
        }
        self.const_lslice_many(exprs, base_levels, (h, eff, cur), ce.w2, ce.w3)
    }

    #[inline(never)]
    fn const_lslice_many(
        &mut self,
        exprs: &TcExprs<'_>,
        base_levels: &LevelBank,
        (h, eff, cur): (u64, LevelSubId, ExprId),
        w2: u32,
        w3: u32,
    ) -> LevelSliceId {
        let raw = exprs.level_slice(BankSlice::from_raw(w2, w3));
        subst_const_level_slice(
            &mut self.subs,
            &mut (base_levels, &mut self.level_scratch),
            (h, eff, cur),
            raw,
        )
    }

    pub(crate) fn mk_neu_core(
        &mut self,
        head: Head,
        open_base: bool,
        st1: u32,
        len1: u32,
        sp2: &[ValId],
    ) -> ValId {
        let ind_arity = match head {
            Head::Const(cname, _) if !self.had_local_consts => self
                .sealed_plans
                .as_ref()
                .and_then(|p| {
                    p.name_to_order
                        .get(cname as usize)
                        .copied()
                        .map(|oid| (p, oid))
                })
                .filter(|(_, oid)| *oid < self.last_ceiling)
                .and_then(|(p, oid)| p.ind_total_arity.get(oid as usize).copied())
                .map(usize::from),
            _ => None,
        };
        let (vid, _open, _hit) = mk_neu_in(
            &mut self.bank,
            &mut self.it,
            (head, open_base),
            (st1, len1),
            sp2,
            ind_arity,
        );
        #[cfg(feature = "tc-stats")]
        {
            let t = usize::from(_open);
            self.bank_stats.neu_probes[t] += 1;
            if _hit {
                self.bank_stats.neu_hits[t] += 1;
            } else {
                self.bank_stats.spine_words_copied += len1 as u64 + sp2.len() as u64;
            }
        }
        vid
    }

    pub(crate) fn mk_neu(&mut self, head: Head, args: &[ValId]) -> ValId {
        let ob = match head {
            Head::Local(_) => true,
            Head::Const(_, _) => false,
            Head::Proj(_, _, x) => is_open_id(x),
        };
        self.mk_neu_core(head, ob, 0, 0, args)
    }

    #[inline(always)]
    pub(crate) fn try_mono_const_ty(&self, cname: NameId) -> Option<ValId> {
        let slot = self.mono_consts[(cname as usize) & MONO_CONST_MASK];
        (slot.cname == cname && slot.ty_val != NONE).then_some(slot.ty_val)
    }

    #[inline(always)]
    pub(crate) fn put_mono_const_pair(&mut self, cname: NameId, hd: u32, ty: u32) {
        let slot = &mut self.mono_consts[(cname as usize) & MONO_CONST_MASK];
        if slot.cname == cname {
            if hd != NONE {
                slot.head_val = hd;
            }
            if ty != NONE {
                slot.ty_val = ty;
            }
        } else {
            *slot = MonoConstSlot {
                cname,
                head_val: hd,
                ty_val: ty,
            };
        }
    }

    #[inline(always)]
    pub(crate) fn mono_const_head(&mut self, cname: NameId) -> ValId {
        let idx = (cname as usize) & MONO_CONST_MASK;
        let slot = self.mono_consts[idx];
        if slot.cname == cname && slot.head_val != NONE {
            return slot.head_val;
        }
        self.mono_const_head_miss(cname, idx)
    }

    #[inline(never)]
    fn mono_const_head_miss(&mut self, cname: NameId, idx: usize) -> ValId {
        let key = pack_u64(cname, EMPTY_LEVELS);
        let h = mix64(key);
        if let Some(&w) = self.wm64[0].get_with_hash(h, key) {
            let (hd, ty) = ((w >> 32) as u32, w as u32);
            if hd != NONE {
                self.mono_consts[idx] = MonoConstSlot {
                    cname,
                    head_val: hd,
                    ty_val: ty,
                };
                return hd;
            }
        }
        let v = self.mk_neu(Head::Const(cname, EMPTY_LEVELS), &[]);
        let e = self.wm64[0].get_or_insert_with_hash(h, key, || u64::MAX);
        let ty = *e as u32;
        *e = pack_u64(v, ty);
        self.mono_consts[idx] = MonoConstSlot {
            cname,
            head_val: v,
            ty_val: ty,
        };
        v
    }

    #[inline(always)]
    pub(crate) fn mk_const_head(&mut self, cname: NameId, ls: LevelSliceId) -> ValId {
        if ls == EMPTY_LEVELS {
            return self.mono_const_head(cname);
        }
        self.poly_const_head(cname, ls)
    }

    #[inline(never)]
    fn poly_const_head(&mut self, cname: NameId, ls: LevelSliceId) -> ValId {
        let key = pack_u64(cname, ls);
        let h = mix64(key);
        if let Some(&w) = self.wm64[0].get_with_hash(h, key)
            && (w >> 32) as u32 != NONE
        {
            return (w >> 32) as u32;
        }
        let v = self.mk_neu(Head::Const(cname, ls), &[]);
        let e = self.wm64[0].get_or_insert_with_hash(h, key, || u64::MAX);
        *e = pack_u64(v, *e as u32);
        v
    }

    #[inline(always)]
    pub(crate) fn push_frame(&mut self, f: FrameId, v: ValId) -> FrameId {
        push_frame(&mut self.bank, &mut self.ec2, &mut self.it, f, v)
    }

    pub(crate) fn push_dleaf(&mut self, r: ValId) -> u32 {
        let mut cnt = 0usize;
        let nd = if template_size(&self.bank, r, &mut cnt) > 256 {
            DNode::Fail
        } else {
            DNode::Leaf(r)
        };
        let id = self.dnodes.len() as u32;
        self.dnodes.push(nd);
        id
    }

    pub(crate) fn flush_fvars(&mut self, env: &Environment) {
        let mut dummy = core::mem::take(&mut self.expr_scratch);
        self.flush_fvars_in(env, &mut dummy);
        self.expr_scratch = dummy;
    }

    fn flush_fvars_in(&mut self, env: &Environment, sc: &mut OpenExprScratch) {
        if !self.fvar_decls.is_empty() {
            self.fvar_base = self.fvar_base.saturating_add(self.fvar_decls.len() as u32);
            self.fvar_decls.clear();
            self.app_memo.fill(OpenAppSlot::EMPTY);
        }
        let (prims, epoch) = ((env.nat_verified, env.bool_verified), env.exprs.epoch());
        if self.tainted
            || self.last_prims != prims
            || self.fvar_base >= (1 << 29)
            || sc.base_epoch != epoch
        {
            sc.clear();
            sc.base_epoch = epoch;
            self.reset_all(&env.levels);
            self.last_prims = prims;
        }
    }

    pub(crate) fn sync_session(
        &mut self,
        env: &Environment,
        sc: &mut OpenExprScratch,
        ceil: u32,
    ) -> bool {
        self.derivations = 0;
        self.flush_fvars_in(env, sc);
        let (prims, epoch) = ((env.nat_verified, env.bool_verified), env.exprs.epoch());
        let lvl_div = sync_level_scratch_base(&env.levels, &mut self.level_scratch);
        let ovl_b = sc.allocated_bytes();
        let (closed_b, open_b) = (self.closed_used_bytes(), self.open_used_bytes() + ovl_b);
        let t1_big = self.bank.tiers[1].raws.len() > 8_192;
        let over_open = ovl_b >= OPEN_QUOTA_BYTES
            || self.next_local_uid >= (1 << 29)
            || (t1_big && (open_b >= OPEN_QUOTA_BYTES || closed_b + open_b >= WORKER_QUOTA_BYTES));
        let non_mono = lvl_div
            || (ceil < self.last_ceiling
                && env
                    .sealed_plans
                    .as_deref()
                    .is_none_or(|p| ceil < p.pin_ceiling || self.last_ceiling < p.pin_ceiling));
        let over_closed = self.bank.tiers[0].raws.len() > SENTINEL_VALS + 32_768
            && closed_b >= WORKER_QUOTA_BYTES - 4 * 1024 * 1024;
        if non_mono || over_closed {
            sc.clear();
            sc.base_epoch = epoch;
            self.reset_all(&env.levels);
            self.last_prims = prims;
        } else if over_open {
            sc.clear();
            self.reset_open();
            self.last_prims = prims;
        }
        (self.sealed_plans, self.last_ceiling) = (env.sealed_plans.clone(), ceil);
        over_open || over_closed
    }

    pub(crate) fn relevant_mask64(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &TcExprs<'_>,
        (cname, count, typed): (NameId, usize, bool),
    ) -> u64 {
        let capped = count.min(64);
        if local.is_some() {
            return env.const_relevant_mask64(local, ceil, exprs, cname, capped, typed);
        }
        if let Some(ref plans) = env.sealed_plans
            && let Some(&oid) = plans.name_to_order.get(cname as usize)
            && oid < ceil
            && (oid as usize) < plans.def_lam_arity.len()
            && capped >= plans.def_lam_arity[oid as usize] as usize
        {
            let bit = if typed { 2u8 } else { 1u8 };
            let slot = if typed {
                &plans.rel_typed[oid as usize]
            } else {
                &plans.rel_untyped[oid as usize]
            };
            let mask_cap = if capped == 64 {
                u64::MAX
            } else {
                (1u64 << capped) - 1
            };
            if (plans.rel_state[oid as usize].load(Ordering::Acquire) & bit) != 0 {
                return slot.load(Ordering::Relaxed) & mask_cap;
            }
            let full = env.const_relevant_mask64(None, ceil, exprs, cname, 64, typed);
            slot.store(full, Ordering::Relaxed);
            plans.rel_state[oid as usize].fetch_or(bit, Ordering::Release);
            return full & mask_cap;
        }
        let key = pack_u64(cname, (capped as u32) | (u32::from(typed) << 16));
        let h = mix64(key);
        if let Some(&m) = self.wm64[2].get_with_hash(h, key) {
            return m;
        }
        let m = env.const_relevant_mask64(None, ceil, exprs, cname, capped, typed);
        self.wm64[2].insert_with_hash(h, key, m);
        m
    }

    pub(crate) fn mk_proj_val(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        (sname, idx, sv): (NameId, u32, ValId),
        proj_steps: &mut u64,
    ) -> ValId {
        let m = val_memo(&self.bank, sv);
        let t = if m.whnf != NONE {
            m.whnf
        } else if m.whnf_core != NONE {
            m.whnf_core
        } else {
            sv
        };
        if let ValView::Neu(Head::Const(c, _), st, len) = decode_val(&self.bank, t)
            && let Some(DeclKind::Constructor { num_params, .. }) =
                env.lookup_visible(local, ceil, c).map(|i| &i.kind)
        {
            let pos = num_params.saturating_add(idx);
            if pos < len {
                *proj_steps += 1;
                return val_spine_at(&self.bank, (st + pos) as usize);
            }
        }
        self.mk_neu(Head::Proj(sname, idx, sv), &[])
    }

    pub(crate) fn nat_pred_val(&mut self, env: &Environment, v: ValId) -> Option<ValId> {
        match decode_val(&self.bank, v) {
            ValView::NatSmall(n) if n > 0 => Some(self.mk_nat_u64(n - 1)),
            ValView::NatBig(ni) => {
                let p = nat_pred(&self.bank.nats[ni as usize])?;
                Some(self.mk_nat(p))
            }
            ValView::Neu(Head::Const(c, EMPTY_LEVELS), st, 1)
                if env.nat_verified && c == env.wk.nat_succ =>
            {
                Some(val_spine_at(&self.bank, st as usize))
            }
            _ => None,
        }
    }

    pub(crate) fn nat_to_ctor(&mut self, env: &Environment, v: ValId) -> ValId {
        match self.nat_pred_val(env, v) {
            Some(p) => self.mk_neu(Head::Const(env.wk.nat_succ, EMPTY_LEVELS), &[p]),
            None => self.mk_const_head(env.wk.nat_zero, EMPTY_LEVELS),
        }
    }

    pub(crate) fn str_to_ctor(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &TcExprs<'_>,
        sid: u32,
    ) -> Option<ValId> {
        let wk = &env.wk;
        if !env.nat_verified
            || [wk.list_cons, wk.list_nil, wk.char_ty]
                .iter()
                .any(|&c| env.lookup_visible(local, ceil, c).is_none())
        {
            return None;
        }
        let s = exprs.string(sid);
        if !s.is_empty() && env.lookup_visible(local, ceil, wk.char_of_nat).is_none() {
            return None;
        }
        let wrap_c = if env.lookup_visible(local, ceil, wk.string_of_list).is_some() {
            wk.string_of_list
        } else if matches!(
            env.lookup_visible(local, ceil, wk.string_mk)
                .map(|i| &i.kind),
            Some(DeclKind::Constructor { num_fields: 1, .. })
        ) {
            wk.string_mk
        } else {
            return None;
        };
        let l0 = intern_level_1(&mut self.subs, LEVEL_ZERO);
        let ch_ty = self.mk_const_head(wk.char_ty, EMPTY_LEVELS);
        let mut out = self.mk_neu(Head::Const(wk.list_nil, l0), &[ch_ty]);
        for ch in s.chars().rev() {
            let code = self.mk_nat_u64(ch as u64);
            let cv = self.mk_neu(Head::Const(wk.char_of_nat, EMPTY_LEVELS), &[code]);
            out = self.mk_neu(Head::Const(wk.list_cons, l0), &[ch_ty, cv, out]);
        }
        Some(self.mk_neu(Head::Const(wrap_c, EMPTY_LEVELS), &[out]))
    }

    pub(crate) fn check_nat_bin(
        &self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
        st: u32,
    ) -> Option<(NatOp, ValId, ValId)> {
        let op = env.nat_binop(cname)?;
        if (matches!(op, NatOp::Beq | NatOp::Ble) && !env.bool_verified)
            || !env.valid_nat_def(local, ceil, cname)
        {
            return None;
        }
        let [a0, a1] = [
            val_spine_at(&self.bank, st as usize),
            val_spine_at(&self.bank, st as usize + 1),
        ];
        for x in [a0, a1] {
            if matches!(decode_val(&self.bank, x), ValView::Neu(Head::Local(li), _, _) if self.bank.locals[li as usize].2 == NONE)
            {
                return None;
            }
        }
        Some((op, a0, a1))
    }

    pub(crate) fn prep_derive_ctors(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        (ind_name, rec_ls, slots_len): (NameId, LevelSliceId, usize),
        out: &mut [(NameId, usize); 8],
    ) -> Option<(LevelSliceId, usize)> {
        let ind_info = env.lookup_visible(local, ceil, ind_name)?;
        let DeclKind::Inductive { ref ctors, .. } = ind_info.kind else {
            return None;
        };
        if ctors.len() > 8 {
            return None;
        }
        let cls = strip_motive_level(&mut self.subs, rec_ls, ind_info.level_params.len())?;
        for (dst, &c) in out.iter_mut().zip(ctors) {
            let DeclKind::Constructor {
                num_params,
                num_fields,
                ..
            } = &env.lookup_visible(local, ceil, c)?.kind
            else {
                return None;
            };
            let n = (*num_params + *num_fields) as usize;
            if slots_len + n > 64 {
                return None;
            }
            *dst = (c, n);
        }
        Some((cls, ctors.len()))
    }

    pub(crate) fn step_dbranch(
        &mut self,
        env: &Environment,
        (start, blen): (u32, u16),
        w: ValId,
        slot_vals: &mut [ValId; 64],
    ) -> Option<u32> {
        let (wc, wls, wlen, pred_or_st) = match decode_val(&self.bank, w) {
            ValView::NatSmall(_) | ValView::NatBig(_) if env.nat_verified => {
                match self.nat_pred_val(env, w) {
                    Some(pv) => (env.wk.nat_succ, EMPTY_LEVELS, 1u32, Ok(pv)),
                    None => (env.wk.nat_zero, EMPTY_LEVELS, 0, Ok(NONE)),
                }
            }
            ValView::Neu(Head::Const(c, ls), bst, bl) => (c, ls, bl, Err(bst)),
            _ => return None,
        };
        let &(_, bls, nargs, slot0, next) = self.dbranches
            [start as usize..start as usize + blen as usize]
            .iter()
            .find(|b| b.0 == wc)?;
        if bls != wls || wlen != nargs as u32 {
            return None;
        }
        match pred_or_st {
            Ok(pv) if pv != NONE => slot_vals[slot0 as usize] = pv,
            Ok(_) => {}
            Err(bst) => slot_vals[slot0 as usize..slot0 as usize + wlen as usize]
                .copy_from_slice(val_spine(&self.bank, bst, wlen)),
        }
        Some(next)
    }
}
