// SPDX-License-Identifier: BSD-2-Clause

//! Minimal 16-byte Semantic Value NbE Kernel (`eval`, `whnf`, `infer`, `def_eq`, `derive`).

pub(crate) use crate::env::SavedTcState;
pub use crate::env::{ScopedTcSession, WorkerTcSession};
use core::cmp::Ordering;
use std::sync::atomic::Ordering as AtomicOrd;
use stria::{FlatMap, WordMap, hash_u32x2, hash_u64_pair, mix64};

use crate::env::{
    ConstantInfo, DNode, DeclKind, EXTENDED_STACK_BUDGET, Environment, FLAG_HAS_FVAR, FVarId,
    HOT_NEVER, HOT_RULE, KernelError, MemQuotaGuard, QuotKind, Reducibility, TAG_FVAR, TcExprs,
    V_PFAIL, run_on_extended_stack, stack_addr,
};
use crate::nbe::{
    CHECKED_BIT, Clos, DERIVE_UID_BIT, DUMMY_VAL, EMPTY_FRAME, EMPTY_LEVELS, FRAME_SLICE_BIT,
    FVAR_UID_BIT, FrameId, FrameNode, Head, ID_LEVEL_SUB, LevelSliceId, LevelSubId, NAT0_VAL, NONE,
    SORT1_VAL, VT_LAM, VT_PI, VT_SORT, VT_STR, ValId, ValRaw, ValView, any_open_id,
    apply_level_sub, bare_local_ty, collect_app_slice, collect_apps_wide, decode_val, frame_at,
    frame_get, frame_node, frame_projects, get_inst_pi_in, is_irred, is_open_id, level_slice,
    level_slices_eq, lookup_verdict_in, mk_clos, mk_frame_slice, mk_level_sub, pack_open, pack_sym,
    pack_u64, probe_open_infer_in, put_inst_pi_in, record_verdict_in, rigid_fp, same_val,
    set_ty_checked, set_ty_if_none, set_unfold, set_whnf, set_whnf_core, should_fuse_pi_in,
    store_eval_in, store_infer_in, strip_motive_level, trim_frame, val_memo, val_raw, val_spine,
    val_spine_at,
};
use crate::perf::TcCounters;
use crate::syntax::expr::{
    ExprEntry, TAG_APP, TAG_BVAR, TAG_CONST, TAG_LAM, TAG_LET, TAG_NAT, TAG_PI, TAG_PROJ, TAG_SORT,
    TAG_STR,
};
use crate::syntax::{
    BinderInfo, ExprId, LEVEL_ONE, LevelBank, LevelId, LevelScratch, NameId, NatLit, NatOp,
    eval_nat_pool_bin, eval_nat_pool_shr_land, eval_nat_pool_succ, format_name, intern_level_imax,
    intern_level_succ, level_eq, level_is_always_nonzero, level_is_zero,
};

macro_rules! flow_inc {
    ($tc:expr, $k:ident) => {
        #[cfg(feature = "tc-stats")]
        {
            $tc.counters.flow.0[crate::perf::flow_idx::$k] += 1;
        }
    };
    ($tc:expr, $cond:expr, $kt:ident, $kf:ident) => {
        #[cfg(feature = "tc-stats")]
        {
            let k = if $cond {
                crate::perf::flow_idx::$kt
            } else {
                crate::perf::flow_idx::$kf
            };
            $tc.counters.flow.0[k] += 1;
        }
    };
}

type DeriveSlot = (u32, ValId, Option<(ValId, usize, usize)>);
type StructEta = (NameId, LevelSliceId, u32, ValId, Vec<ValId>);
type R<T> = Result<T, Stop>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Stop {
    Fuel,
    Err,
}

#[derive(Clone, Copy)]
enum Subst<'a> {
    One(u32, ValId),
    Slots(&'a [ValId; 64]),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Check,
    Only,
}

macro_rules! vtry {
    ($e:expr) => {{
        let v = $e;
        if v == NONE {
            return NONE;
        }
        v
    }};
}
macro_rules! step_val {
    ($s:ident, $hop:expr) => {
        match $s.step_entry() {
            0 => {}
            1 => return $s.hop_val($hop),
            _ => return NONE,
        }
    };
}
macro_rules! guard_stack {
    ($s:ident, $hop:expr) => {
        if $s.stack_low() {
            return $s.hop_stack($hop);
        }
    };
}
type WorkerLevels<'a> = (&'a LevelBank, &'a mut LevelScratch);

/// Per-worker typechecking session backed by 16-byte `ValRaw` NbE values.
pub struct TypeChecker<'env> {
    /// Read-only global environment.
    pub env: &'env Environment,
    base_entries: &'env [ExprEntry],
    base_masks: &'env [u64],
    local_consts: Option<&'env FlatMap<NameId, ConstantInfo>>,
    /// Worker-local expression overlay over `&'env ExprBank`.
    pub exprs: TcExprs<'env>,
    s: SavedTcState,
    durable_lim: u32,
    order_ceiling: u32,
    /// Per-worker reduction and cache hit telemetry counters.
    pub counters: TcCounters,
    binder_depth: u32,
    deriving: bool,
    last_stop: Stop,
    fuel_rem: u32,
    fail_msg: Option<KernelError>,
    stack_top: usize,
    stack_budget: usize,
    stack_hops: u32,
    step_rem: u32,
    step_chunk: u32,
    mem_rem: u32,
    reported_bytes: MemQuotaGuard,
}

impl<'env> TypeChecker<'env> {
    /// Creates a new [`TypeChecker`] session over `env`.
    pub fn new(env: &'env Environment) -> Self {
        let s = SavedTcState::new(&env.levels, env.exprs.epoch());
        Self::from_saved(env, s, env.len() as u32)
    }

    pub(crate) fn from_saved(env: &'env Environment, mut saved: SavedTcState, _ceil: u32) -> Self {
        saved.flush_fvars(env);
        let counters = saved.counters;
        let durable_lim = env.exprs.len() as u32;
        let (base_entries, base_masks) = (&env.exprs.entries[..], &env.exprs.masks[..]);
        let scratch = core::mem::take(&mut saved.expr_scratch);
        let exprs = TcExprs {
            base: &env.exprs,
            scratch,
        };
        Self {
            env,
            base_entries,
            base_masks,
            local_consts: None,
            exprs,
            s: saved,
            durable_lim,
            order_ceiling: u32::MAX,
            counters,
            binder_depth: 0,
            deriving: false,
            last_stop: Stop::Err,
            fuel_rem: u32::MAX,
            fail_msg: None,
            stack_top: stack_addr(),
            stack_budget: 200 * 1024,
            stack_hops: 0,
            step_rem: 64,
            step_chunk: 64,
            mem_rem: 4096,
            reported_bytes: MemQuotaGuard(0),
        }
    }

    pub(crate) fn enter_worker(
        env: &'env Environment,
        saved: SavedTcState,
        (stack_top, ext_stack): (usize, bool),
        (ceil, local_consts, allow_reset): (u32, Option<&'env FlatMap<NameId, ConstantInfo>>, bool),
    ) -> Self {
        let mut tc = Self::from_saved(env, saved, ceil);
        tc.stack_top = stack_top;
        if ext_stack {
            tc.stack_budget = EXTENDED_STACK_BUDGET;
            (tc.step_rem, tc.step_chunk) = (1024, 1024);
        }
        if allow_reset && local_consts.is_none() {
            tc.prepare_for_decl(ceil);
        } else {
            let pinned = env
                .sealed_plans
                .as_deref()
                .is_some_and(|p| ceil >= p.pin_ceiling && tc.s.last_ceiling >= p.pin_ceiling);
            if ceil < tc.s.last_ceiling && !pinned {
                tc.exprs.scratch.clear();
                tc.exprs.scratch.base_epoch = env.exprs.epoch();
                tc.s.reset_all(&env.levels);
            }
            (tc.order_ceiling, tc.s.last_ceiling) = (ceil, ceil);
        }
        if local_consts.is_none() {
            tc.s.finish_local_consts();
        } else {
            tc.s.had_local_consts = true;
        }
        tc.local_consts = local_consts;
        tc
    }

    pub(crate) fn into_saved(mut self) -> SavedTcState {
        #[cfg(feature = "tc-stats")]
        self.counters.sync_bank(&self.s.bank_stats);
        self.s.counters = self.counters;
        self.s.expr_scratch = self.exprs.scratch;
        self.s
    }

    /// Read-only universe store `(base_levels, level_scratch)`.
    pub fn levels(&self) -> (&LevelBank, &LevelScratch) {
        (&self.env.levels, &self.s.level_scratch)
    }
    /// Mutable universe store `(base_levels, level_scratch)`.
    pub fn levels_mut(&mut self) -> WorkerLevels<'_> {
        (&self.env.levels, &mut self.s.level_scratch)
    }
    /// Disjoint mutable expression arena and universe store.
    pub fn arenas_mut(&mut self) -> (&mut TcExprs<'env>, WorkerLevels<'_>) {
        let lv = (&self.env.levels, &mut self.s.level_scratch);
        (&mut self.exprs, lv)
    }
    /// Constructs `Sort(u)`.
    pub fn mk_sort(&mut self, u: LevelId) -> ExprId {
        let lv = (&self.env.levels, &self.s.level_scratch);
        self.exprs.mk_sort(&lv, u)
    }
    /// Constructs `Const(name, us)`.
    pub fn mk_const(&mut self, name: NameId, us: &[LevelId]) -> ExprId {
        let lv = (&self.env.levels, &self.s.level_scratch);
        self.exprs.mk_const(&lv, name, us)
    }
    /// Substitutes `params := args` across `e`.
    pub fn subst_expr_levels(&mut self, e: ExprId, p: &[NameId], a: &[LevelId]) -> ExprId {
        let mut lv = (&self.env.levels, &mut self.s.level_scratch);
        self.exprs.subst_levels(&mut lv, e, p, a)
    }
    fn mk_sub(&mut self, p: &[NameId], ls: LevelSliceId) -> LevelSubId {
        let lv = (&self.env.levels, &self.s.level_scratch);
        mk_level_sub(&mut self.s.subs, &lv, p, ls)
    }
    fn apply_sub(&mut self, sub: LevelSubId, u: LevelId) -> LevelId {
        let mut lv = (&self.env.levels, &mut self.s.level_scratch);
        apply_level_sub(&mut self.s.subs, &mut lv, sub, u)
    }
    fn levels_eq(&mut self, a: LevelSliceId, b: LevelSliceId) -> bool {
        let (b0, sc) = (&self.env.levels, &mut self.s.level_scratch);
        level_slices_eq(&self.s.subs, b0, sc, a, b)
    }

    #[cold]
    #[inline(never)]
    fn fail<T>(&mut self, msg: impl Into<String>) -> R<T> {
        self.fail_msg = Some(KernelError::new(None, msg));
        self.last_stop = Stop::Err;
        Err(Stop::Err)
    }

    #[cold]
    #[inline(never)]
    fn fail_val(&mut self, msg: &'static str) -> ValId {
        self.fail_msg = Some(KernelError::new(None, msg));
        self.last_stop = Stop::Err;
        NONE
    }

    #[inline(always)]
    fn req(&mut self, cond: bool, msg: &'static str) -> R<()> {
        if cond { Ok(()) } else { self.fail(msg) }
    }
    #[inline(always)]
    fn ok_val(&self, v: ValId) -> R<ValId> {
        (v != NONE).then_some(v).ok_or(self.last_stop)
    }
    #[inline(always)]
    fn decode(&self, v: ValId) -> ValView {
        decode_val(&self.s.bank, v)
    }
    #[inline(always)]
    fn memo(&self, v: ValId) -> crate::nbe::val::ValMemo {
        val_memo(&self.s.bank, v)
    }
    #[inline(always)]
    fn raw(&self, v: ValId) -> ValRaw {
        val_raw(&self.s.bank, v)
    }
    fn trim_env(&mut self, env: FrameId, w0: u32, e: ExprId) -> Option<FrameId> {
        let m = self.mask(e);
        trim_frame(
            &mut self.s.bank,
            &mut self.s.ec2,
            &mut self.s.it,
            &mut self.s.prunes,
            env,
            w0,
            m,
        )
    }
    fn save_verdict(&mut self, t: ValId, s: ValId, typed: bool, eq: bool) {
        record_verdict_in(
            &mut self.s.verdicts,
            &self.s.bank,
            self.deriving,
            (t, s),
            (typed, eq),
        );
    }
    fn not_proof(&self, x: ValId) -> bool {
        let (lc, ceil) = (self.local_consts, self.order_ceiling);
        self.env.val_not_proof(
            &self.s.bank,
            lc,
            ceil,
            &self.exprs,
            &self.s.level_scratch,
            x,
        )
    }
    #[inline(always)]
    fn spine(&self, st: u32, len: u32) -> &[ValId] {
        val_spine(&self.s.bank, st, len)
    }
    #[inline(always)]
    fn spine_at(&self, pos: usize) -> ValId {
        val_spine_at(&self.s.bank, pos)
    }

    fn export<T>(&mut self, r: R<T>) -> Result<T, KernelError> {
        if r.is_err() {
            self.s.tainted = true;
        }
        r.map_err(|_| {
            self.fail_msg
                .take()
                .unwrap_or_else(|| KernelError::new(None, "kernel limit exceeded"))
        })
    }

    pub(crate) fn push_local_with_id(
        &mut self,
        ty: ExprId,
        let_val: Option<ExprId>,
    ) -> (FVarId, ExprId) {
        let fv = self.s.fvar_base + self.s.fvar_decls.len() as u32;
        self.s.fvar_decls.push((ty, let_val, NONE));
        (fv, self.exprs.mk_fvar(fv))
    }

    #[inline(always)]
    pub(crate) fn lookup_const(&self, cname: NameId) -> Option<&'env ConstantInfo> {
        self.env
            .lookup_visible(self.local_consts, self.order_ceiling, cname)
    }

    fn rearm_step(&mut self) {
        let st = if self.stack_budget >= EXTENDED_STACK_BUDGET {
            1024
        } else {
            64
        };
        let next = st
            .min(self.mem_rem.max(1))
            .min(self.fuel_rem.saturating_add(1));
        (self.step_rem, self.step_chunk) = (next, next);
    }

    /// Resets per-declaration state and enforces worker overlay recycling.
    pub fn prepare_for_decl(&mut self, order_ceiling: u32) {
        (self.order_ceiling, self.local_consts, self.binder_depth) = (order_ceiling, None, 0);
        (self.deriving, self.fuel_rem, self.fail_msg, self.mem_rem) = (false, u32::MAX, None, 4096);
        self.rearm_step();
        self.reported_bytes.reset();
        let sc = &mut self.exprs.scratch;
        let over_q = self.s.sync_session(self.env, sc, order_ceiling);
        self.counters.overlay_quota_resets += u64::from(over_q);
    }

    fn sync_fuel(&mut self) {
        let used = self.step_chunk.saturating_sub(self.step_rem);
        if self.fuel_rem != u32::MAX {
            self.fuel_rem = self.fuel_rem.saturating_sub(used);
        }
        self.mem_rem = self.mem_rem.saturating_sub(used);
        self.rearm_step();
    }

    fn set_fuel(&mut self, f: Option<u32>) {
        self.sync_fuel();
        self.fuel_rem = f.unwrap_or(u32::MAX);
        self.rearm_step();
    }

    fn get_fuel(&mut self) -> Option<u32> {
        self.sync_fuel();
        (self.fuel_rem != u32::MAX).then_some(self.fuel_rem)
    }

    #[cold]
    #[inline(never)]
    fn step_slow(&mut self, check_stack: bool) -> u8 {
        let used = self.step_chunk;
        if self.fuel_rem != u32::MAX {
            if self.fuel_rem < used {
                (self.fuel_rem, self.step_rem, self.step_chunk) = (0, 1, 1);
                self.last_stop = Stop::Fuel;
                return 2;
            }
            self.fuel_rem -= used;
        }
        if self.mem_rem <= used {
            self.mem_rem = 4096;
            let cur = self.s.approx_used_bytes() + self.exprs.overlay_bytes();
            if !self.reported_bytes.update(cur) {
                let _: R<()> = self.fail("kernel global 4 GiB memory ceiling exceeded");
                return 2;
            }
        } else {
            self.mem_rem -= used;
        }
        self.rearm_step();
        if check_stack && self.stack_top.saturating_sub(stack_addr()) >= self.stack_budget {
            return 1;
        }
        0
    }

    #[inline(always)]
    fn step_entry(&mut self) -> u8 {
        if self.step_rem > 1 {
            self.step_rem -= 1;
            0
        } else {
            self.step_slow(true)
        }
    }

    #[inline(always)]
    fn tick(&mut self) -> R<()> {
        if self.step_rem > 1 {
            self.step_rem -= 1;
            Ok(())
        } else if self.step_slow(false) == 0 {
            Ok(())
        } else {
            Err(self.last_stop)
        }
    }

    fn stack_low(&mut self) -> bool {
        self.stack_top.saturating_sub(stack_addr()) >= self.stack_budget
    }

    #[cold]
    #[inline(never)]
    fn hop_stack<T: Send>(&mut self, f: impl FnOnce(&mut Self) -> R<T> + Send) -> R<T> {
        let max_hops = if cfg!(debug_assertions) { 256 } else { 48 };
        self.req(
            self.stack_hops < max_hops,
            "maximum kernel recursion depth exceeded",
        )?;
        let (pt, pb) = (self.stack_top, self.stack_budget);
        self.stack_hops += 1;
        let res = run_on_extended_stack(|top| {
            (self.stack_top, self.stack_budget) = (top, EXTENDED_STACK_BUDGET);
            self.sync_fuel();
            f(self)
        });
        (self.stack_hops, self.stack_top, self.stack_budget) = (self.stack_hops - 1, pt, pb);
        self.sync_fuel();
        match res {
            Ok(v) => v,
            Err(Some(m)) => self.fail(m),
            Err(None) => self.fail("worker panic in stack hop"),
        }
    }

    #[cold]
    #[inline(never)]
    fn hop_val(&mut self, f: impl FnOnce(&mut Self) -> ValId + Send) -> ValId {
        self.hop_stack(|tc| {
            let v = f(tc);
            if v != NONE { Ok(v) } else { Err(tc.last_stop) }
        })
        .unwrap_or(NONE)
    }

    fn with_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.binder_depth;
        let r = f(self);
        self.binder_depth = saved;
        r
    }

    #[cold]
    #[inline(never)]
    fn entry_slow(&self, id: ExprId) -> ExprEntry {
        self.exprs.entry(id)
    }

    #[cold]
    #[inline(never)]
    fn mask_slow(&self, id: ExprId) -> u64 {
        self.exprs.mask(id)
    }

    #[inline(always)]
    fn entry(&self, id: ExprId) -> ExprEntry {
        match self.base_entries.get(id as usize) {
            Some(&e) => e,
            None => self.entry_slow(id),
        }
    }

    #[inline(always)]
    fn mask(&self, id: ExprId) -> u64 {
        match self.base_masks.get(id as usize) {
            Some(&m) => m,
            None => self.mask_slow(id),
        }
    }
    fn binder_local(&mut self, dom: ValId) -> ValId {
        let x = self.s.conv_local(self.binder_depth, dom);
        self.binder_depth += 1;
        x
    }

    fn fvar_val(&mut self, fv: FVarId) -> R<ValId> {
        let Some(idx) = fv.checked_sub(self.s.fvar_base) else {
            return self.fail("undeclared FVar");
        };
        let Some(&(ty_e, let_e, cached)) = self.s.fvar_decls.get(idx as usize) else {
            return self.fail("undeclared FVar");
        };
        if cached != NONE {
            return Ok(cached);
        }
        let ty_v = self.eval(EMPTY_FRAME, ID_LEVEL_SUB, ty_e)?;
        let let_v = match let_e {
            Some(le) => self.eval(EMPTY_FRAME, ID_LEVEL_SUB, le)?,
            None => NONE,
        };
        let v = self.s.mk_local_raw(FVAR_UID_BIT | fv, ty_v, let_v);
        self.s.fvar_decls[idx as usize].2 = v;
        Ok(v)
    }

    #[inline(always)]
    fn eval(&mut self, env: FrameId, sub: LevelSubId, e: ExprId) -> R<ValId> {
        let v = self.eval_raw(env, sub, e);
        self.ok_val(v)
    }

    #[inline(always)]
    fn eval_raw(&mut self, env: FrameId, sub: LevelSubId, e: ExprId) -> ValId {
        flow_inc!(self, EVAL_CALLS);
        let ent = self.entry(e);
        if (ent.w0 & 0xF) as u8 == TAG_BVAR {
            flow_inc!(self, EVAL_ATOM);
            return match frame_get(&self.s.bank, env, ent.w1) {
                Some(v) => v,
                None => self.fail_val("loose bound variable in eval"),
            };
        }
        let tag = (ent.w0 & 0xF) as u8;
        if tag == TAG_SORT && (ent.w0 & 0x20) == 0 && ent.w1 <= 1 {
            flow_inc!(self, EVAL_ATOM);
            return if ent.w1 == 0 { DUMMY_VAL } else { SORT1_VAL };
        }
        if tag == TAG_CONST && ent.w3 == 0 {
            flow_inc!(self, EVAL_ATOM);
            return self.s.mono_const_head(ent.w1);
        }
        self.eval_cached(env, sub, e, ent)
    }

    fn app_env_matches(&mut self, saved: FrameId, env: FrameId, e: ExprId) -> bool {
        if saved == env {
            return true;
        }
        let mask = self.mask(e);
        let ok = frame_projects(&self.s.bank, saved, env, mask) == Some(true);
        #[cfg(feature = "tc-stats")]
        {
            use crate::perf::flow_idx::*;
            let f = &mut self.counters.flow.0;
            f[ENV_AGREE_PROBES] += 1;
            if mask != 0 && mask != u64::MAX {
                f[ENV_WALK_BITS] += u64::from(mask.count_ones());
            }
            f[if ok { ENV_AGREE_OK } else { ENV_AGREE_FAIL }] += 1;
        }
        ok
    }

    fn eval_cached(
        &mut self,
        env: FrameId,
        mut sub: LevelSubId,
        e: ExprId,
        en: ExprEntry,
    ) -> ValId {
        let w0 = en.w0;
        if (w0 & 0x20) == 0 {
            sub = ID_LEVEL_SUB;
        }
        if (w0 & 0xFFFF_FF10) == 0 && e < self.durable_lim {
            let kc = pack_u64(e, sub);
            let hc = mix64(kc);
            if let Some(&v) = self.s.wm[1].get_with_hash(hc, kc) {
                flow_inc!(self, EVAL_CLOSED_HIT);
                return v;
            }
            flow_inc!(self, EVAL_CLOSED_MISS);
            return self.eval_miss(EMPTY_FRAME, sub, e, hc, u64::MAX);
        }
        let tag = (w0 & 0xF) as u8;
        if en.w3 != 0 && ExprEntry::has_open_slot_tag(tag) && self.local_consts.is_none() {
            let idx = (en.w3 as usize) & crate::env::APP_MEMO_MASK;
            let slot = self.s.app_memo[idx];
            if slot.expr_id == e
                && slot.sub == sub
                && slot.val != NONE
                && self.app_env_matches(slot.val_env, env, e)
            {
                flow_inc!(
                    self,
                    slot.val_env == env,
                    EVAL_OPEN_EXACT_HIT,
                    EVAL_OPEN_PROJ_HIT
                );
                self.s.app_memo[idx].val_env = env;
                return slot.val;
            }
            #[cfg(feature = "tc-stats")]
            {
                use crate::perf::flow_idx::*;
                let k = if slot.expr_id == e && slot.sub == sub && slot.val != NONE {
                    EVAL_OPEN_MISS_ENV
                } else if slot.expr_id == 0 || (slot.expr_id == e && slot.sub == sub) {
                    EVAL_OPEN_MISS_EMPTY
                } else {
                    EVAL_OPEN_MISS_CONFLICT
                };
                self.counters.flow.0[k] += 1;
            }
            if tag == TAG_APP {
                return self.eval_open_app_miss(env, sub, e, en, idx);
            }
            return self.eval_open_binder_miss(env, sub, e, en, idx);
        }
        let ko = pack_open(e, sub, env);
        let ho = if ko != u64::MAX { mix64(ko) } else { 0 };
        if ko != u64::MAX
            && let Some(v) = self.s.ec_open[1].get_with_hash(ho, ko)
        {
            flow_inc!(self, EVAL_OTHER_OPEN_HIT);
            return v;
        }
        flow_inc!(self, EVAL_OTHER_OPEN_MISS);
        self.eval_miss(env, sub, e, ho, ko)
    }

    fn save_open_val(&mut self, idx: usize, e: ExprId, sub: LevelSubId, env: FrameId, v: ValId) {
        let slot = &mut self.s.app_memo[idx];
        if slot.expr_id == e && slot.sub == sub {
            (slot.val_env, slot.val) = (env, v);
        } else {
            *slot = crate::env::OpenAppSlot {
                expr_id: e,
                sub,
                val_env: env,
                val: v,
                ..crate::env::OpenAppSlot::EMPTY
            };
        }
    }

    fn eval_app_core(&mut self, env: FrameId, sub: LevelSubId, e: ExprId, ent: ExprEntry) -> ValId {
        let fe = self.entry(ent.w1);
        if (fe.w0 & 0xF) as u8 != TAG_APP {
            let a0 = vtry!(self.eval_raw(env, sub, ent.w2));
            return self.eval_app_head_raw(env, sub, ent.w1, fe, &[a0]);
        }
        let ffe = self.entry(fe.w1);
        if (ffe.w0 & 0xF) as u8 != TAG_APP {
            let a0 = vtry!(self.eval_raw(env, sub, fe.w2));
            let a1 = vtry!(self.eval_raw(env, sub, ent.w2));
            return self.eval_app_head_raw(env, sub, fe.w1, ffe, &[a0, a1]);
        }
        let mut raw16 = [0u32; 16];
        let (cur, n, more) =
            collect_app_slice(self.base_entries, e, &mut raw16, |id| self.exprs.entry(id));
        if !more {
            let mut vs = [0u32; 16];
            for (dst, &a) in vs[..n].iter_mut().zip(raw16[..n].iter().rev()) {
                *dst = vtry!(self.eval_raw(env, sub, a));
            }
            let ce = self.entry(cur);
            self.eval_app_head_raw(env, sub, cur, ce, &vs[..n])
        } else {
            let (cw, rev) = collect_apps_wide(self.base_entries, e, |id| self.exprs.entry(id));
            let mut vs = Vec::with_capacity(rev.len());
            for &a in rev.iter().rev() {
                vs.push(vtry!(self.eval_raw(env, sub, a)));
            }
            let ce = self.entry(cw);
            self.eval_app_head_raw(env, sub, cw, ce, &vs)
        }
    }

    fn eval_binder_core(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
        has_fv: bool,
    ) -> ValId {
        let Some(env1) = self.trim_env(env, ent.w0, e) else {
            return self.fail_val("loose bvar in closure");
        };
        let clo = mk_clos(env1, sub, ent.w2, ent.w0, false);
        if (ent.w0 & 0xF) as u8 == TAG_LAM {
            self.s.hc_intern(
                ValRaw::binder(VT_LAM, ent.w1, clo),
                is_open_id(env1) || has_fv,
            )
        } else {
            let dom = vtry!(self.eval_raw(env1, sub, ent.w1));
            self.s.hc_intern(
                ValRaw::binder(VT_PI, dom, clo),
                any_open_id(dom, env1) || has_fv,
            )
        }
    }

    #[inline(never)]
    fn eval_open_app_miss(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
        idx: usize,
    ) -> ValId {
        step_val!(self, |tc| tc.eval_open_app_miss(env, sub, e, ent, idx));
        let v = vtry!(self.eval_app_core(env, sub, e, ent));
        self.save_open_val(idx, e, sub, env, v);
        v
    }

    #[inline(never)]
    fn eval_open_binder_miss(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
        idx: usize,
    ) -> ValId {
        step_val!(self, |tc| tc.eval_open_binder_miss(env, sub, e, ent, idx));
        let has_fv = ((ent.w0 >> 4) & (FLAG_HAS_FVAR as u32)) != 0 || e >= self.durable_lim;
        let v = vtry!(self.eval_binder_core(env, sub, e, ent, has_fv));
        self.save_open_val(idx, e, sub, env, v);
        v
    }

    fn eval_app_head_raw(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        cur: ExprId,
        ce: ExprEntry,
        vs: &[ValId],
    ) -> ValId {
        if (ce.w0 & 0xF) as u8 == TAG_CONST {
            let ls = self
                .s
                .const_lslice(&self.exprs, &self.env.levels, sub, cur, ce);
            if vs.is_empty() {
                self.s.mk_const_head(ce.w1, ls)
            } else {
                self.s.mk_neu_core(Head::Const(ce.w1, ls), false, 0, 0, vs)
            }
        } else {
            let fv = vtry!(self.eval_raw(env, sub, cur));
            self.apply_raw(fv, vs)
        }
    }

    #[inline(never)]
    fn eval_miss(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        e: ExprId,
        h_key: u64,
        ko: u64,
    ) -> ValId {
        step_val!(self, |tc| tc.eval_miss(env, sub, e, h_key, ko));
        let ent = self.entry(e);
        let ovl = e >= self.durable_lim;
        let (closed, tag) = ((ent.w0 & 0xFFFF_FF10) == 0 && !ovl, (ent.w0 & 0xF) as u8);
        let has_fv = ((ent.w0 >> 4) & (FLAG_HAS_FVAR as u32)) != 0 || ovl;
        let v = match tag {
            TAG_FVAR => return self.fvar_val(ent.w1).unwrap_or(NONE),
            TAG_SORT => {
                let l = self.apply_sub(sub, ent.w1);
                self.s.mk_sort(l)
            }
            TAG_CONST => {
                let ls = self
                    .s
                    .const_lslice(&self.exprs, &self.env.levels, sub, e, ent);
                self.s.mk_const_head(ent.w1, ls)
            }
            TAG_NAT => self.s.mk_nat(self.exprs.nat(ent.w1).clone()),
            TAG_STR => self
                .s
                .hc_intern(ValRaw([((ent.w1 as u64) << 32) | VT_STR, 0]), ovl),
            TAG_APP => vtry!(self.eval_app_core(env, sub, e, ent)),
            TAG_LAM | TAG_PI => vtry!(self.eval_binder_core(env, sub, e, ent, has_fv)),
            TAG_LET => {
                self.counters.zeta_steps += 1;
                let val_v = vtry!(self.eval_raw(env, sub, ent.w2));
                let env1 = self.s.push_frame(env, val_v);
                vtry!(self.eval_raw(env1, sub, ent.w3))
            }
            TAG_PROJ => {
                let sv = vtry!(self.eval_raw(env, sub, ent.w3));
                self.mk_proj(ent.w1, ent.w2, sv)
            }
            _ => unreachable!(),
        };
        store_eval_in(
            &mut self.s.wm[1],
            &mut self.s.ec_open[1],
            (e, sub),
            (h_key, ko),
            (closed, self.local_consts.is_none()),
            v,
        );
        v
    }

    fn build_spine_venv(&mut self, st: u32, len: u32) -> FrameId {
        match len {
            0 => EMPTY_FRAME,
            1 => {
                let a0 = self.spine_at(st as usize);
                self.s.push_frame(EMPTY_FRAME, a0)
            }
            2 => {
                let a0 = self.spine_at(st as usize);
                let a1 = self.spine_at(st as usize + 1);
                let e0 = self.s.push_frame(EMPTY_FRAME, a0);
                self.s.push_frame(e0, a1)
            }
            _ => {
                let n = len as usize;
                let mut rev = [DUMMY_VAL; 32];
                let mut open = false;
                for (k, dst) in rev[..n].iter_mut().enumerate() {
                    let ak = self.spine_at(st as usize + (n - 1 - k));
                    *dst = ak;
                    if is_open_id(ak) {
                        open = true;
                    }
                }
                mk_frame_slice(&mut self.s.bank, &mut self.s.it, &rev[..n], open)
            }
        }
    }

    fn try_bvar_proj_chain(&mut self, st: u32, len: u32, root_e: ExprId) -> Option<ValId> {
        let mut stack = [(0u32, 0u32); 8];
        let mut depth = 0usize;
        let mut cur = root_e;
        while depth < 8 {
            let ce = self.entry(cur);
            if (ce.w0 & 0xF) as u8 == TAG_PROJ {
                stack[depth] = (ce.w1, ce.w2);
                depth += 1;
                cur = ce.w3;
            } else {
                break;
            }
        }
        let ce = self.entry(cur);
        if (ce.w0 & 0xF) as u8 != TAG_BVAR || ce.w1 >= len {
            return None;
        }
        let mut v = self.spine_at((st + len - 1 - ce.w1) as usize);
        for &(ps, pidx) in stack[..depth].iter().rev() {
            v = self.mk_proj(ps, pidx, v);
        }
        Some(v)
    }

    fn try_proj_through_def(&mut self, sname: NameId, idx: u32, mut sv: ValId) -> Option<ValId> {
        if self.deriving || self.local_consts.is_some() || self.stack_low() {
            return None;
        }
        for _ in 0..16 {
            let m = self.memo(sv);
            let t = if m.whnf != NONE {
                m.whnf
            } else if m.whnf_core != NONE {
                m.whnf_core
            } else {
                sv
            };
            let ValView::Neu(Head::Const(cname, ls), st, len) = self.decode(t) else {
                return None;
            };
            let info = self.lookup_const(cname)?;
            if let DeclKind::Constructor {
                induct, num_params, ..
            } = info.kind
            {
                if induct == sname {
                    let pos = num_params.saturating_add(idx);
                    if pos < len {
                        self.counters.proj_steps += 1;
                        return Some(self.spine_at((st + pos) as usize));
                    }
                }
                return None;
            }
            let plans = self.env.sealed_plans.as_ref()?;
            let plan = *plans.def_projs.get(info.order_id as usize)?;
            if plan.fields_start == u32::MAX
                || u32::from(plan.arity) != len
                || level_slice(&self.s.subs, ls).len() != info.level_params.len()
            {
                return None;
            }
            let eval_plan = |tc: &mut Self, expr: ExprId| -> Option<ValId> {
                if let Some(v) = tc.try_bvar_proj_chain(st, len, expr) {
                    return Some(v);
                }
                let arg_env = tc.build_spine_venv(st, len);
                let sub = if ls == EMPTY_LEVELS {
                    ID_LEVEL_SUB
                } else {
                    tc.mk_sub(&info.level_params, ls)
                };
                Some(tc.eval_raw(arg_env, sub, expr)).filter(|&v| v != NONE)
            };
            if plan.num_fields == 0 {
                let inner_v = eval_plan(self, plan.fields_start)?;
                sv = self.mk_proj(plan.struct_name, u32::from(plan.proj_idx), inner_v);
                continue;
            }
            if plan.struct_name != sname || idx >= u32::from(plan.num_fields) {
                return None;
            }
            let out = eval_plan(
                self,
                plans.def_proj_fields[(plan.fields_start + idx) as usize],
            )?;
            self.counters.proj_steps += 1;
            return Some(out);
        }
        None
    }
    fn mk_proj(&mut self, sname: NameId, idx: u32, sv: ValId) -> ValId {
        if let Some(v) = self.try_proj_through_def(sname, idx, sv) {
            return v;
        }
        self.s.mk_proj_val(
            self.env,
            self.local_consts,
            self.order_ceiling,
            (sname, idx, sv),
            &mut self.counters.proj_steps,
        )
    }

    #[inline(always)]
    fn inst_clo(&mut self, c: Clos, x: ValId) -> R<ValId> {
        let v = self.inst_clo_raw(c, x);
        self.ok_val(v)
    }

    #[inline(always)]
    fn inst_clo_raw(&mut self, c: Clos, x: ValId) -> ValId {
        let env1 = self.s.push_frame(c.frame, x);
        if c.typed {
            self.infer_raw(env1, c.sub, c.body, Mode::Only)
        } else {
            self.eval_raw(env1, c.sub, c.body)
        }
    }

    #[inline(always)]
    fn apply(&mut self, f: ValId, args: &[ValId]) -> R<ValId> {
        let v = self.apply_raw(f, args);
        self.ok_val(v)
    }

    fn apply_raw(&mut self, mut f: ValId, args: &[ValId]) -> ValId {
        let mut i = 0usize;
        while i < args.len() {
            match self.decode(f) {
                ValView::Lam(_, c) if !c.typed => {
                    self.counters.beta_steps += 1;
                    let (mut env, mut body) = (self.s.push_frame(c.frame, args[i]), c.body);
                    i += 1;
                    while i < args.len() && (self.entry(body).w0 & 0xF) as u8 == TAG_LAM {
                        (env, body, i) =
                            (self.s.push_frame(env, args[i]), self.entry(body).w2, i + 1);
                    }
                    f = vtry!(self.eval_raw(env, c.sub, body));
                }
                ValView::Lam(_, c) => {
                    self.counters.beta_steps += 1;
                    (f, i) = (vtry!(self.inst_clo_raw(c, args[i])), i + 1);
                }
                ValView::Neu(head, st, len) => {
                    let rest = &args[i..];
                    return if len == 0 {
                        self.s.mk_neu(head, rest)
                    } else {
                        self.s.mk_neu_core(head, is_open_id(f), st, len, rest)
                    };
                }
                _ => return self.fail_val("function expected in application"),
            }
        }
        f
    }
    fn apply_spine(&mut self, f: ValId, st: u32, len: u32) -> R<ValId> {
        let n = len as usize;
        if n == 0 {
            Ok(f)
        } else if n <= 16 {
            let mut buf = [0u32; 16];
            buf[..n].copy_from_slice(self.spine(st, len));
            self.apply(f, &buf[..n])
        } else {
            let vec = self.spine(st, len).to_vec();
            self.apply(f, &vec)
        }
    }

    fn run_zeta(&mut self, sub: Subst<'_>, t: ValId) -> R<ValId> {
        if !is_open_id(t) {
            return Ok(t);
        }
        let mut memo = core::mem::take(&mut self.s.zeta_memo);
        let res = self.zeta_val(sub, t, &mut memo);
        memo.iter_mut().for_each(WordMap::clear);
        self.s.zeta_memo = memo;
        res
    }
    fn zeta_val(&mut self, sub: Subst<'_>, t: ValId, memo: &mut [WordMap<u32>; 2]) -> R<ValId> {
        if !is_open_id(t) {
            return Ok(t);
        }
        if let Some(&r) = memo[0].get(t as u64) {
            return Ok(r);
        }
        self.zeta_open(sub, t, memo)
    }

    #[inline(never)]
    fn zeta_open(&mut self, sub: Subst<'_>, t: ValId, memo: &mut [WordMap<u32>; 2]) -> R<ValId> {
        guard_stack!(self, |tc| tc.zeta_open(sub, t, memo));
        self.tick()?;
        let r = match self.decode(t) {
            ValView::Neu(head, st, len) => {
                let (mut vs, mut changed) = (Vec::with_capacity(len as usize), false);
                for i in 0..len as usize {
                    let old = self.spine_at(st as usize + i);
                    let nv = self.zeta_val(sub, old, memo)?;
                    changed |= nv != old;
                    vs.push(nv);
                }
                let hit = match (head, sub) {
                    (Head::Local(li), Subst::One(u, rep))
                        if self.s.bank.locals[li as usize].0 == u =>
                    {
                        Some(rep)
                    }
                    (Head::Local(li), Subst::Slots(sv)) => {
                        let u = self.s.bank.locals[li as usize].0;
                        ((u & DERIVE_UID_BIT) != 0).then(|| sv[(u as usize) & 63])
                    }
                    _ => None,
                };
                if let Some(rep) = hit {
                    self.apply(rep, &vs)?
                } else if let Head::Proj(sn, idx, sv) = head {
                    let sv1 = self.zeta_val(sub, sv, memo)?;
                    if sv1 != sv {
                        let p = self.mk_proj(sn, idx, sv1);
                        self.apply(p, &vs)?
                    } else if changed {
                        self.s.mk_neu(head, &vs)
                    } else {
                        t
                    }
                } else if changed {
                    self.s.mk_neu(head, &vs)
                } else {
                    t
                }
            }
            ValView::Pi(d, c) => {
                let (d1, env1) = (
                    self.zeta_val(sub, d, memo)?,
                    self.zeta_env(sub, c.frame, memo)?,
                );
                if (d1, env1) == (d, c.frame) {
                    t
                } else {
                    let open = any_open_id(d1, env1)
                        || self.exprs.has_fvar(c.body)
                        || c.body >= self.durable_lim;
                    self.s
                        .hc_intern(ValRaw::binder(VT_PI, d1, Clos { frame: env1, ..c }), open)
                }
            }
            ValView::Lam(de, c) => {
                let env1 = self.zeta_env(sub, c.frame, memo)?;
                if env1 == c.frame {
                    t
                } else {
                    let open = is_open_id(env1)
                        || self.exprs.has_fvar(c.body)
                        || de >= self.durable_lim
                        || c.body >= self.durable_lim;
                    self.s
                        .hc_intern(ValRaw::binder(VT_LAM, de, Clos { frame: env1, ..c }), open)
                }
            }
            _ => t,
        };
        memo[0].insert(t as u64, r);
        Ok(r)
    }

    fn zeta_env(
        &mut self,
        sub: Subst<'_>,
        env: FrameId,
        memo: &mut [WordMap<u32>; 2],
    ) -> R<FrameId> {
        if !is_open_id(env) {
            return Ok(env);
        }
        if let Some(&r) = memo[1].get(env as u64) {
            return Ok(r);
        }
        let FrameNode(a, b, _, meta) = frame_node(&self.s.bank, env);
        let r = if (meta & FRAME_SLICE_BIT) != 0 {
            let (mut vals, mut changed, mut open) = (Vec::with_capacity(b as usize), false, false);
            for i in 0..b as usize {
                let old = frame_at(&self.s.bank, env, a + i as u32);
                let nv = self.zeta_val(sub, old, memo)?;
                changed |= nv != old;
                open |= is_open_id(nv);
                vals.push(nv);
            }
            if changed {
                mk_frame_slice(&mut self.s.bank, &mut self.s.it, &vals, open)
            } else {
                env
            }
        } else {
            let (t1, h1) = (self.zeta_env(sub, b, memo)?, self.zeta_val(sub, a, memo)?);
            if (t1, h1) == (b, a) {
                env
            } else {
                self.s.push_frame(t1, h1)
            }
        };
        memo[1].insert(env as u64, r);
        Ok(r)
    }

    #[inline(always)]
    fn whnf_core_val(&mut self, v: ValId) -> R<ValId> {
        if is_irred(&self.s.bank, v) {
            return Ok(v);
        }
        let cached = self.memo(v).whnf_core;
        if cached != NONE {
            self.counters.whnf_cache_hits += 1;
            return Ok(cached);
        }
        self.whnf_core_miss(v)
    }

    #[inline(never)]
    fn whnf_core_miss(&mut self, v: ValId) -> R<ValId> {
        match self.step_entry() {
            0 => {}
            1 => return self.hop_stack(|tc| tc.whnf_core_miss(v)),
            _ => return Err(self.last_stop),
        }
        let ValView::Neu(head, st, len) = self.decode(v) else {
            unreachable!()
        };
        let r = match head {
            Head::Const(cname, ls) => match self.reduce_rec_or_quot(cname, ls, st, len)? {
                Some(next) => self.whnf_core_val(next)?,
                None => v,
            },
            Head::Proj(sname, idx, sv) => match self.reduce_proj(sname, idx, sv)? {
                Some(fv) => {
                    let app = self.apply_spine(fv, st, len)?;
                    self.whnf_core_val(app)?
                }
                None => v,
            },
            Head::Local(li) => {
                self.counters.zeta_steps += 1;
                let app = self.apply_spine(self.s.bank.locals[li as usize].2, st, len)?;
                self.whnf_core_val(app)?
            }
        };
        if !self.deriving || !is_open_id(v) {
            set_whnf_core(&mut self.s.bank, v, r);
        }
        Ok(r)
    }

    #[inline(always)]
    fn whnf_val(&mut self, v: ValId) -> R<ValId> {
        let r = self.whnf_val_raw(v);
        self.ok_val(r)
    }

    #[inline(always)]
    fn whnf_val_raw(&mut self, v: ValId) -> ValId {
        if is_irred(&self.s.bank, v) {
            return v;
        }
        let cached = self.memo(v).whnf;
        if cached != NONE {
            self.counters.whnf_cache_hits += 1;
            return cached;
        }
        self.whnf_val_slow(v).unwrap_or(NONE)
    }

    #[inline(never)]
    fn whnf_val_slow(&mut self, v: ValId) -> R<ValId> {
        guard_stack!(self, |tc| tc.whnf_val_slow(v));
        let mut mono_oid: Option<usize> = None;
        if !self.deriving
            && self.local_consts.is_none()
            && self.env.nat_verified
            && self.env.bool_verified
            && let ValView::Neu(Head::Const(cname, EMPTY_LEVELS), _, 0) = self.decode(v)
            && let Some(ref plans) = self.env.sealed_plans
            && let Some(&oid) = plans.name_to_order.get(cname as usize)
            && oid < self.order_ceiling
            && oid >= plans.pin_ceiling
            && (oid as usize) < plans.mono_ground.len()
        {
            let g = plans.mono_ground[oid as usize].load(AtomicOrd::Relaxed);
            match g >> 56 {
                0 => mono_oid = Some(oid as usize),
                2 => {
                    let ans = self.s.mk_nat_u64(g & 0x00FF_FFFF_FFFF_FFFF);
                    set_whnf(&mut self.s.bank, v, ans);
                    return Ok(ans);
                }
                3 => {
                    let rc = (g & 0xFFFF_FFFF) as u32;
                    if self.lookup_const(rc).is_some() {
                        let ans = self.s.mk_const_head(rc, EMPTY_LEVELS);
                        set_whnf(&mut self.s.bank, v, ans);
                        return Ok(ans);
                    }
                }
                _ => {}
            }
        }
        self.counters.whnf_calls += 1;
        let (mut cur, mut path, mut plen, mut extra) = (v, [DUMMY_VAL; 16], 0usize, Vec::new());
        let ans = loop {
            self.tick()?;
            let c = self.memo(cur).whnf;
            if c != NONE {
                self.counters.whnf_cache_hits += 1;
                break c;
            }
            if plen < 16 {
                path[plen] = cur;
                plen += 1;
            } else {
                extra.push(cur);
            }
            let t1 = self.whnf_core_val(cur)?;
            if let Some(nv) = self.reduce_nat_opt(t1, true)? {
                break nv;
            }
            if self.deriving
                && is_open_id(t1)
                && matches!(self.decode(t1), ValView::Neu(Head::Const(c, _), _, _) if self.env.is_nat_prim(c))
            {
                return Ok(t1);
            }
            match self.unfold_val(t1, true)? {
                Some(next) => cur = next,
                None => break t1,
            }
        };
        for &p in path[..plen].iter().chain(&extra) {
            if !self.deriving || !is_open_id(p) {
                set_whnf(&mut self.s.bank, p, ans);
            }
        }
        if let Some(oid) = mono_oid
            && let Some(ref plans) = self.env.sealed_plans
        {
            let enc = match self.decode(ans) {
                ValView::NatSmall(n) if n < (1u64 << 56) => (2u64 << 56) | n,
                ValView::Neu(Head::Const(rc, EMPTY_LEVELS), _, 0)
                    if matches!(
                        self.lookup_const(rc).map(|i| &i.kind),
                        Some(DeclKind::Constructor { .. }) | Some(DeclKind::Inductive { .. })
                    ) =>
                {
                    (3u64 << 56) | (rc as u64)
                }
                _ => 1u64 << 56,
            };
            plans.mono_ground[oid].store(enc, AtomicOrd::Relaxed);
        }
        Ok(ans)
    }

    fn whnf_unstr(&mut self, v: ValId) -> R<ValId> {
        let w = self.whnf_val(v)?;
        if let ValView::Str(sid) = self.decode(w)
            && let Some(exp) = self.s.str_to_ctor(
                self.env,
                self.local_consts,
                self.order_ceiling,
                &self.exprs,
                sid,
            )
        {
            return self.whnf_val(exp);
        }
        Ok(w)
    }
    fn delta_hint(&self, v: ValId) -> Option<Reducibility> {
        if self.memo(v).unfold == NONE - 1 {
            return None;
        }
        let ValView::Neu(Head::Const(cname, ls), _, _) = self.decode(v) else {
            return None;
        };
        let info = self.lookup_const(cname)?;
        let DeclKind::Def {
            value: Some(_),
            reducibility,
        } = info.kind
        else {
            return None;
        };
        (level_slice(&self.s.subs, ls).len() == info.level_params.len()).then_some(reducibility)
    }

    fn unfold_val(&mut self, v: ValId, use_rules: bool) -> R<Option<ValId>> {
        let cached = self.memo(v).unfold;
        if cached == NONE - 1 {
            return Ok(None);
        }
        if cached != NONE && !use_rules {
            return Ok(Some(cached));
        }
        let ValView::Neu(Head::Const(cname, ls), st, len) = self.decode(v) else {
            return Ok(None);
        };
        let Some(info) = self.lookup_const(cname) else {
            return Ok(None);
        };
        let DeclKind::Def {
            value: Some(body), ..
        } = info.kind
        else {
            if !self.deriving && self.local_consts.is_none() {
                set_unfold(&mut self.s.bank, v, NONE - 1);
            }
            return Ok(None);
        };
        if level_slice(&self.s.subs, ls).len() != info.level_params.len() {
            return Ok(None);
        }
        if self.local_consts.is_some() {
            let sub = self.mk_sub(&info.level_params, ls);
            let fv = self.eval(EMPTY_FRAME, sub, body)?;
            self.counters.delta_steps += 1;
            return self.apply_spine(fv, st, len).map(Some);
        }
        let (is_deriving, dkey) = (self.deriving, pack_u64(cname, ls));
        let dh = mix64(dkey);
        let (def_val, hot) = match self.s.wm64[1].get_with_hash(dh, dkey).copied() {
            Some(entry) => {
                let (dv, mut h) = ((entry >> 32) as u32, entry as u32);
                if h < 32 && !is_deriving {
                    h += 1;
                    self.s.wm64[1].insert_with_hash(dh, dkey, pack_u64(dv, h));
                }
                (dv, h)
            }
            None => {
                let sub = self.mk_sub(&info.level_params, ls);
                let fv = self.eval(EMPTY_FRAME, sub, body)?;
                if !is_open_id(fv) {
                    let keys = &mut self.s.wm64_1_keys;
                    *self.s.wm64[1].get_or_insert_with_hash(dh, dkey, || {
                        keys.push(dkey);
                        0
                    }) = pack_u64(fv, 1);
                }
                (fv, 1)
            }
        };
        let rule_idx = if !use_rules {
            None
        } else if (hot & HOT_RULE) != 0 {
            Some(hot & !HOT_RULE)
        } else if hot == 32 && !is_deriving && !self.env.is_nat_backed(cname) {
            let h = self.derive_rule(def_val, body)?;
            self.s.wm64[1].insert_with_hash(dh, dkey, pack_u64(def_val, h));
            ((h & HOT_RULE) != 0).then_some(h & !HOT_RULE)
        } else {
            None
        };
        if let Some(ri) = rule_idx
            && let Some(fired) = self.fire_rule(ri, st, len)?
        {
            self.counters.delta_steps += 1;
            return Ok(Some(fired));
        }
        if cached != NONE {
            return Ok(Some(cached));
        }
        self.counters.delta_steps += 1;
        let unfolded = self.apply_spine(def_val, st, len)?;
        if !self.deriving || !is_open_id(v) {
            set_unfold(&mut self.s.bank, v, unfolded);
        }
        Ok(Some(unfolded))
    }

    fn reduce_proj(&mut self, sname: NameId, idx: u32, sv: ValId) -> R<Option<ValId>> {
        if let Some(v) = self.try_proj_through_def(sname, idx, sv) {
            return Ok(Some(v));
        }
        let c = self.whnf_unstr(sv)?;
        let ValView::Neu(Head::Const(cname, _), st, len) = self.decode(c) else {
            return Ok(None);
        };
        let Some(DeclKind::Constructor { num_params, .. }) =
            self.lookup_const(cname).map(|i| &i.kind)
        else {
            return Ok(None);
        };
        let pos = num_params.saturating_add(idx);
        Ok((pos < len).then(|| {
            self.counters.proj_steps += 1;
            self.spine_at((st + pos) as usize)
        }))
    }

    fn inst_params(
        &mut self,
        mut cur: ValId,
        params: &[ValId],
        cache_pi: bool,
    ) -> R<Option<ValId>> {
        for &p in params {
            let w = if (self.raw(cur).0[0] & 7) == VT_PI {
                cur
            } else {
                self.whnf_val(cur)?
            };
            let ValView::Pi(_, c) = self.decode(w) else {
                return Ok(None);
            };
            cur = if cache_pi {
                self.inst_pi(w, c, p)?
            } else {
                self.inst_clo(c, p)?
            };
        }
        Ok(Some(cur))
    }

    fn valid_struct_eta(
        &mut self,
        (ind, ctor, cls, nf): (NameId, NameId, LevelSliceId, u32),
        params: &[ValId],
        s_val: ValId,
        allow_prop: bool,
    ) -> R<bool> {
        let ind_ty = self.infer_const(ind, cls)?;
        let Some(cur) = self.inst_params(ind_ty, params, true)? else {
            return Ok(false);
        };
        let sort_w = self.whnf_val(cur)?;
        let ValView::Sort(ind_lvl) = self.decode(sort_w) else {
            return Ok(false);
        };
        if !allow_prop && level_is_zero(&self.env.levels, &mut self.s.level_scratch, ind_lvl) {
            return Ok(false);
        }
        if level_is_always_nonzero(&self.levels(), ind_lvl) || nf == 0 {
            return Ok(true);
        }
        let ctor_base = self.infer_const(ctor, cls)?;
        let Some(mut ctor_ty) = self.inst_params(ctor_base, params, false)? else {
            return Ok(false);
        };
        for j in 0..nf {
            let w = self.whnf_val(ctor_ty)?;
            let ValView::Pi(dom, c) = self.decode(w) else {
                return Ok(false);
            };
            if !self.is_prop_val(dom)? {
                return Ok(false);
            }
            if j + 1 < nf {
                let pj = if c.uses_b0 {
                    self.mk_proj(ind, j, s_val)
                } else {
                    DUMMY_VAL
                };
                ctor_ty = self.inst_clo(c, pj)?;
            }
        }
        Ok(true)
    }

    fn struct_eta_check(
        &mut self,
        ind: NameId,
        v: ValId,
        cls_opt: Option<LevelSliceId>,
        allow_prop: bool,
    ) -> R<Option<StructEta>> {
        let Some((_, ctor, np, nf)) =
            self.env
                .single_ctor_struct(self.local_consts, self.order_ceiling, ind, false)
        else {
            return Ok(None);
        };
        let t = self.type_of_val(v)?;
        let tw = self.whnf_val(t)?;
        let ValView::Neu(Head::Const(n, ls), st, len) = self.decode(tw) else {
            return Ok(None);
        };
        if n != ind || len != np {
            return Ok(None);
        }
        let mut params = Vec::with_capacity((np + nf) as usize);
        params.extend_from_slice(self.spine(st, np));
        if !self.valid_struct_eta(
            (ind, ctor, cls_opt.unwrap_or(ls), nf),
            &params,
            v,
            allow_prop,
        )? {
            return Ok(None);
        }
        Ok(Some((ctor, ls, nf, tw, params)))
    }

    fn eta_expand_struct(
        &mut self,
        (ind, ctor, cls, nf): (NameId, NameId, LevelSliceId, u32),
        mut all: Vec<ValId>,
        major: ValId,
    ) -> ValId {
        for f in 0..nf {
            all.push(self.mk_proj(ind, f, major));
        }
        self.s.mk_neu(Head::Const(ctor, cls), &all)
    }

    fn is_ctor_val(&self, v: ValId) -> bool {
        matches!(self.decode(v), ValView::Neu(Head::Const(c, _), _, _)
            if matches!(self.lookup_const(c).map(|i| &i.kind), Some(DeclKind::Constructor { .. })))
    }

    fn try_eta_major(
        &mut self,
        ind: NameId,
        rec_ls: LevelSliceId,
        rec_st: u32,
        major: ValId,
    ) -> R<Option<ValId>> {
        if (self.raw(major).0[0] & 7) <= VT_STR
            || self.is_ctor_val(major)
            || (self.deriving && is_open_id(major))
        {
            return Ok(None);
        }
        let Some((ind_info, ctor, np, nf)) =
            self.env
                .single_ctor_struct(self.local_consts, self.order_ceiling, ind, false)
        else {
            return Ok(None);
        };
        if level_slice(&self.s.subs, rec_ls).len() != ind_info.level_params.len() + 1 {
            return Ok(None);
        }
        let Some(cls) = strip_motive_level(&mut self.s.subs, rec_ls, ind_info.level_params.len())
        else {
            return Ok(None);
        };
        let mut all = Vec::with_capacity((np + nf) as usize);
        all.extend_from_slice(self.spine(rec_st, np));
        if !self.valid_struct_eta((ind, ctor, cls, nf), &all, major, false)? {
            return Ok(None);
        }
        Ok(Some(self.eta_expand_struct(
            (ind, ctor, cls, nf),
            all,
            major,
        )))
    }

    fn reduce_rec_or_quot(
        &mut self,
        cname: NameId,
        ls: LevelSliceId,
        st: u32,
        len: u32,
    ) -> R<Option<ValId>> {
        let Some(info) = self.lookup_const(cname) else {
            return Ok(None);
        };
        match &info.kind {
            DeclKind::Quot(qk) => {
                let mk_pos = match qk {
                    QuotKind::Lift => 5usize,
                    QuotKind::Ind => 4usize,
                    _ => return Ok(None),
                };
                if (len as usize) <= mk_pos {
                    return Ok(None);
                }
                let mk_w = self.whnf_val(self.spine_at(st as usize + mk_pos))?;
                let ValView::Neu(Head::Const(mc, _), mst, 3) = self.decode(mk_w) else {
                    return Ok(None);
                };
                if mc != self.env.wk.quot_mk {
                    return Ok(None);
                }
                self.counters.iota_steps += 1;
                let (fn_v, arg_v) = (
                    self.spine_at(st as usize + 3),
                    self.spine_at(mst as usize + 2),
                );
                let r = self.apply(fn_v, &[arg_v])?;
                let rem = mk_pos as u32 + 1;
                self.apply_spine(r, st + rem, len - rem).map(Some)
            }
            DeclKind::Recursor {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
            } => {
                let prefix = (*num_params + *num_motives + *num_minors) as usize;
                let major_idx = prefix + *num_indices as usize;
                if (len as usize) <= major_idx
                    || level_slice(&self.s.subs, ls).len() != info.level_params.len()
                {
                    return Ok(None);
                }
                let mut major = self.spine_at(st as usize + major_idx);
                let ind_opt = (all.len() == 1).then(|| all[0]);
                if *k
                    && rules.len() == 1
                    && rules[0].nfields == 0
                    && !(self.deriving && is_open_id(major))
                    && let Some(ind_name) = ind_opt
                {
                    let m_ty = self.type_of_val(major)?;
                    let m_ty_w = self.whnf_val(m_ty)?;
                    if let ValView::Neu(Head::Const(n, mls), mst, mlen) = self.decode(m_ty_w)
                        && n == ind_name
                        && mlen >= *num_params
                        && self.is_prop_val(m_ty_w)?
                    {
                        let params = self.spine(mst, *num_params).to_vec();
                        let nc = self.s.mk_neu(Head::Const(rules[0].ctor, mls), &params);
                        let nt = self.type_of_val(nc)?;
                        if self.def_eq_val(m_ty_w, nt, true)? {
                            major = nc;
                        }
                    }
                }
                if let Some(ind_name) = ind_opt
                    && let Some(eta_m) = self.try_eta_major(ind_name, ls, st, major)?
                {
                    major = eta_m;
                } else {
                    major = self.whnf_unstr(major)?;
                    match self.decode(major) {
                        ValView::NatSmall(_) | ValView::NatBig(_) => {
                            major = self.s.nat_to_ctor(self.env, major);
                        }
                        _ if ind_opt.is_some()
                            && !self.is_ctor_val(major)
                            && !(self.deriving && is_open_id(major)) =>
                        {
                            let ind_name = ind_opt.unwrap();
                            if let Some((cn, cls, nf, _, all_a)) =
                                self.struct_eta_check(ind_name, major, None, false)?
                            {
                                major =
                                    self.eta_expand_struct((ind_name, cn, cls, nf), all_a, major);
                            }
                        }
                        _ => {}
                    }
                }
                let ValView::Neu(Head::Const(ctor_name, _), mst, mlen) = self.decode(major) else {
                    return Ok(None);
                };
                let Some(ri) = rules.iter().position(|r| r.ctor == ctor_name) else {
                    return Ok(None);
                };
                let nf = rules[ri].nfields;
                let ctor_np = match self.lookup_const(ctor_name).map(|ci| &ci.kind) {
                    Some(DeclKind::Constructor { num_params: cp, .. }) => *cp,
                    _ => *num_params,
                };
                if mlen != ctor_np + nf {
                    return Ok(None);
                }
                self.counters.iota_steps += 1;
                let rkey = (cname, ri as u32, ls);
                let cached_rhs = self
                    .local_consts
                    .is_none()
                    .then(|| self.s.rec_rules.get(&rkey).copied())
                    .flatten();
                let rhs_val = match cached_rhs {
                    Some(rv) => rv,
                    None => {
                        let sub = self.mk_sub(&info.level_params, ls);
                        let rv = self.eval(EMPTY_FRAME, sub, rules[ri].rhs)?;
                        if self.local_consts.is_none() && !is_open_id(rv) {
                            self.s.rec_rules.insert(rkey, rv);
                        }
                        rv
                    }
                };
                let (pfx, extra) = (prefix as u32, len - (major_idx as u32 + 1));
                let mut args = Vec::with_capacity((pfx + nf + extra) as usize);
                args.extend_from_slice(self.spine(st, pfx));
                args.extend_from_slice(self.spine(mst + ctor_np, nf));
                args.extend_from_slice(self.spine(st + major_idx as u32 + 1, extra));
                self.apply(rhs_val, &args).map(Some)
            }
            _ => Ok(None),
        }
    }

    fn extract_nat_opt(&mut self, v: ValId, deep: bool) -> R<Option<Result<u64, u32>>> {
        let w = if deep { self.whnf_val(v)? } else { v };
        Ok(match self.decode(w) {
            ValView::NatSmall(n) => Some(Ok(n)),
            ValView::NatBig(ni) => Some(Err(ni)),
            ValView::Neu(Head::Const(c, EMPTY_LEVELS), _, 0)
                if self.env.nat_verified && c == self.env.wk.nat_zero =>
            {
                Some(Ok(0))
            }
            _ => None,
        })
    }

    fn reduce_nat_opt(&mut self, v: ValId, deep: bool) -> R<Option<ValId>> {
        if !self.env.nat_verified {
            return Ok(None);
        }
        let ValView::Neu(Head::Const(cname, EMPTY_LEVELS), st, len) = self.decode(v) else {
            return Ok(None);
        };
        let wk = &self.env.wk;
        if len == 1 {
            if cname != wk.nat_succ {
                return Ok(None);
            }
            let Some(x) = self.extract_nat_opt(self.spine_at(st as usize), deep)? else {
                return Ok(None);
            };
            self.counters.nat_evals += 1;
            return Ok(Some(match eval_nat_pool_succ(x, &self.s.bank.nats) {
                Ok(s) => self.s.mk_nat_u64(s),
                Err(lit) => self.s.mk_nat(lit),
            }));
        }
        let Some((op, a0, a1)) = (len == 2)
            .then(|| {
                self.s
                    .check_nat_bin(self.env, self.local_consts, self.order_ceiling, cname, st)
            })
            .flatten()
        else {
            return Ok(None);
        };
        if op == NatOp::Land
            && let ValView::Neu(Head::Const(cs, EMPTY_LEVELS), sst, 2) = self.decode(a0)
            && cs == wk.nat_shr
            && self
                .env
                .valid_nat_def(self.local_consts, self.order_ceiling, cs)
            && let Some(Ok(mask)) = self.extract_nat_opt(a1, deep)?
            && let [sa0, sa1] = [self.spine_at(sst as usize), self.spine_at(sst as usize + 1)]
            && let (Some(x), Some(Ok(sh))) = (
                self.extract_nat_opt(sa0, deep)?,
                self.extract_nat_opt(sa1, deep)?,
            )
            && let Some(w) = eval_nat_pool_shr_land(x, sh, mask, &self.s.bank.nats)
        {
            self.counters.nat_evals += 2;
            return Ok(Some(self.s.mk_nat_u64(w)));
        }
        let (Some(lhs), Some(rhs)) = (
            self.extract_nat_opt(a0, deep)?,
            self.extract_nat_opt(a1, deep)?,
        ) else {
            return Ok(None);
        };
        let Some(res) = eval_nat_pool_bin(op, lhs, rhs, &self.s.bank.nats) else {
            return Ok(None);
        };
        self.counters.nat_evals += 1;
        Ok(Some(match res {
            Ok(lit) => self.s.mk_nat(lit),
            Err(b) => self
                .s
                .mk_const_head(if b { wk.bool_true } else { wk.bool_false }, EMPTY_LEVELS),
        }))
    }

    #[cold]
    #[inline(never)]
    fn derive_rule(&mut self, f_val: ValId, body: ExprId) -> R<u32> {
        let (mut arity, mut cur) = (0usize, body);
        while (self.entry(cur).w0 & 0xF) as u8 == TAG_LAM {
            (arity, cur) = (arity + 1, self.entry(cur).w2);
        }
        if arity == 0 || arity > 16 || self.s.derivations >= 256 {
            return Ok(HOT_NEVER);
        }
        self.s.derivations += 1;
        let prev_fuel = self.get_fuel();
        let budget = prev_fuel.map_or(65_536, |f| f.min(65_536));
        self.deriving = true;
        self.set_fuel(Some(budget));
        let mut slots: Vec<DeriveSlot> = (0..arity)
            .map(|k| {
                let u = DERIVE_UID_BIT | (k as u32);
                (u, self.s.mk_local_raw(u, DUMMY_VAL, NONE), None)
            })
            .collect();
        let mark = (self.s.dnodes.len(), self.s.dbranches.len());
        let res = self.explore_derive(f_val, arity, &mut slots, 0, mark.0);
        let used = budget.saturating_sub(self.get_fuel().unwrap_or(0));
        self.deriving = false;
        self.set_fuel(prev_fuel.map(|f| f.saturating_sub(used)));
        match res {
            Ok(root) if !matches!(self.s.dnodes[root as usize], DNode::Fail) => {
                let rid = self.s.drules.len() as u32;
                self.s.drules.push((arity as u16, root));
                Ok(HOT_RULE | rid)
            }
            Err(Stop::Err)
                if self
                    .fail_msg
                    .as_ref()
                    .is_some_and(|e| e.message.contains("4 GiB")) =>
            {
                Err(Stop::Err)
            }
            _ => {
                self.fail_msg = None;
                self.s.dnodes.truncate(mark.0);
                self.s.dbranches.truncate(mark.1);
                Ok(HOT_NEVER)
            }
        }
    }

    fn resolve_slot(&mut self, slots: &[DeriveSlot], i: usize) -> R<ValId> {
        let Some((head, k, n)) = slots[i].2 else {
            return Ok(slots[i].1);
        };
        let mut vs = Vec::with_capacity(n);
        for j in k..k + n {
            vs.push(self.resolve_slot(slots, j)?);
        }
        self.apply(head, &vs)
    }

    fn explore_derive(
        &mut self,
        f_val: ValId,
        arity: usize,
        slots: &mut Vec<DeriveSlot>,
        depth: u32,
        base_nodes: usize,
    ) -> R<u32> {
        if self.s.dnodes.len() - base_nodes >= 64 {
            self.last_stop = Stop::Fuel;
            return Err(Stop::Fuel);
        }
        let mut args = [DUMMY_VAL; 16];
        for (i, slot) in args[..arity].iter_mut().enumerate() {
            *slot = self.resolve_slot(slots, i)?;
        }
        let app = self.apply(f_val, &args[..arity])?;
        let r = self.whnf_val(app)?;
        let mut split = None;
        if depth < 3 {
            let mut cur = r;
            for _ in 0..8 {
                match self.decode(cur) {
                    ValView::Neu(Head::Const(cname, ls), st, len) => {
                        let Some(DeclKind::Recursor {
                            all,
                            num_params: np,
                            num_indices: ni,
                            num_motives: nm,
                            num_minors: nmi,
                            ..
                        }) = self.lookup_const(cname).map(|i| &i.kind)
                        else {
                            break;
                        };
                        let midx = (*np + *nm + *nmi + *ni) as usize;
                        if all.len() != 1 || (len as usize) <= midx {
                            break;
                        }
                        let mw = self.whnf_val(self.spine_at(st as usize + midx))?;
                        if let ValView::Neu(Head::Local(li), _, 0) = self.decode(mw)
                            && self.s.bank.locals[li as usize].2 == NONE
                        {
                            let uid = self.s.bank.locals[li as usize].0;
                            split = slots
                                .iter()
                                .position(|s| s.0 == uid && s.2.is_none())
                                .map(|i| (i, all[0], ls));
                            break;
                        }
                        cur = mw;
                    }
                    ValView::Neu(Head::Proj(_, _, sv), _, _) => cur = self.whnf_val(sv)?,
                    _ => break,
                }
            }
        }
        let mut ctor_arities = [(0u32, 0usize); 8];
        let (lc, ceil) = (self.local_consts, self.order_ceiling);
        let prep = split.and_then(|(si, ind, rls)| {
            self.s
                .prep_derive_ctors(
                    self.env,
                    lc,
                    ceil,
                    (ind, rls, slots.len()),
                    &mut ctor_arities,
                )
                .map(|(c, n)| (si, c, n))
        });
        let Some((slot_idx, cls, n_ctors)) = prep else {
            return Ok(self.s.push_dleaf(r));
        };
        let mut built = Vec::with_capacity(n_ctors);
        for &(c, n) in &ctor_arities[..n_ctors] {
            let k = slots.len();
            for j in 0..n {
                let u = DERIVE_UID_BIT | ((k + j) as u32);
                slots.push((u, self.s.mk_local_raw(u, DUMMY_VAL, NONE), None));
            }
            slots[slot_idx].2 = Some((self.s.mk_const_head(c, cls), k, n));
            let child = self.explore_derive(f_val, arity, slots, depth + 1, base_nodes)?;
            slots[slot_idx].2 = None;
            slots.truncate(k);
            built.push((c, cls, n as u16, k as u16, child));
        }
        let (bstart, blen) = (self.s.dbranches.len() as u32, built.len() as u16);
        self.s.dbranches.extend_from_slice(&built);
        let id = self.s.dnodes.len() as u32;
        self.s
            .dnodes
            .push(DNode::Split(slot_idx as u16, bstart, blen));
        Ok(id)
    }

    #[inline(never)]
    fn fire_rule(&mut self, rule_idx: u32, st: u32, len: u32) -> R<Option<ValId>> {
        let (arity, mut node) = self.s.drules[rule_idx as usize];
        let (ar, n) = (arity as usize, len as usize);
        if n < ar || ar > 64 {
            return Ok(None);
        }
        self.tick()?;
        let mut slot_vals = [DUMMY_VAL; 64];
        slot_vals[..ar].copy_from_slice(self.spine(st, arity as u32));
        let extra = self.spine(st + arity as u32, len - arity as u32).to_vec();
        loop {
            match self.s.dnodes[node as usize] {
                DNode::Fail => return Ok(None),
                DNode::Leaf(r) => {
                    let v = self.run_zeta(Subst::Slots(&slot_vals), r)?;
                    return Ok(Some(if extra.is_empty() {
                        v
                    } else {
                        self.apply(v, &extra)?
                    }));
                }
                DNode::Split(slot, start, blen) => {
                    let w = self.whnf_unstr(slot_vals[slot as usize])?;
                    let Some(next) =
                        self.s
                            .step_dbranch(self.env, (start, blen), w, &mut slot_vals)
                    else {
                        return Ok(None);
                    };
                    node = next;
                }
            }
        }
    }

    /// Verifies a declaration signature and body using typed definitional equality.
    pub fn check_decl_body(
        &mut self,
        ty: ExprId,
        value: ExprId,
        require_prop_ty: bool,
    ) -> Result<(), KernelError> {
        let r = (|| {
            let s = self.check_telescope(ty)?;
            let ok =
                !require_prop_ty || level_is_zero(&self.env.levels, &mut self.s.level_scratch, s);
            self.req(ok, "theorem proposition type must inhabit Prop (Sort 0)")?;
            self.check_value(value, ty)
        })();
        self.export(r)
    }

    fn check_telescope(&mut self, ty: ExprId) -> R<LevelId> {
        let ent = self.entry(ty);
        if (ent.w0 & 0xFFFF_FF10) != 0
            || ty >= self.durable_lim
            || (ent.w0 & 0xF) as u8 != TAG_PI
            || self.s.wm[0]
                .get_with_hash(
                    mix64(pack_u64(ty, ID_LEVEL_SUB)),
                    pack_u64(ty, ID_LEVEL_SUB),
                )
                .is_some_and(|&v| (v & CHECKED_BIT) != 0)
        {
            return self.ensure_sort_at(EMPTY_FRAME, ID_LEVEL_SUB, ty);
        }
        self.with_depth(|tc| {
            let (mut env, mut cur, mut s_inline, mut n) = (EMPTY_FRAME, ty, [0u32; 32], 0usize);
            let mut s_rest = Vec::new();
            while (tc.entry(cur).w0 & 0xF) as u8 == TAG_PI {
                let ce = tc.entry(cur);
                tc.tick()?;
                let s = tc.ensure_sort_at(env, ID_LEVEL_SUB, ce.w1)?;
                if n < 32 {
                    s_inline[n] = s;
                } else {
                    s_rest.push(s);
                }
                n += 1;
                let dom = tc.eval(env, ID_LEVEL_SUB, ce.w1)?;
                let x = tc.binder_local(dom);
                (env, cur) = (tc.s.push_frame(env, x), ce.w2);
            }
            let mut l = tc.ensure_sort_at(env, ID_LEVEL_SUB, cur)?;
            for &s1 in s_rest
                .iter()
                .rev()
                .chain(s_inline[..n.min(32)].iter().rev())
            {
                l = intern_level_imax(&mut tc.levels_mut(), s1, l);
            }
            if tc.local_consts.is_none() && ty < tc.durable_lim {
                let (kc, sv) = (pack_u64(ty, ID_LEVEL_SUB), tc.s.mk_sort(l) | CHECKED_BIT);
                tc.s.wm[0].insert_with_hash(mix64(kc), kc, sv);
            }
            Ok(l)
        })
    }

    fn check_value(&mut self, mut v: ExprId, mut ty: ExprId) -> R<()> {
        self.with_depth(|tc| {
            let (mut env, mut doms) = (EMPTY_FRAME, Vec::new());
            loop {
                let (ve, te) = (tc.entry(v), tc.entry(ty));
                if (ve.w0 & 0xF) as u8 != TAG_LAM || (te.w0 & 0xF) as u8 != TAG_PI {
                    break;
                }
                let dom = tc.eval(env, ID_LEVEL_SUB, ve.w1)?;
                if ve.w1 != te.w1 && !tc.exprs.struct_eq(ve.w1, te.w1) {
                    tc.ensure_sort_at(env, ID_LEVEL_SUB, ve.w1)?;
                    doms.push((dom, env, te.w1));
                }
                let x = tc.binder_local(dom);
                (env, v, ty) = (tc.s.push_frame(env, x), ve.w2, te.w2);
            }
            for (dom, d_env, pi_dom) in doms {
                let want = tc.eval(d_env, ID_LEVEL_SUB, pi_dom)?;
                let eq = dom == want || tc.def_eq_val(dom, want, true)?;
                tc.req(
                    eq,
                    "definition/theorem binder domain does not match declared signature",
                )?;
            }
            let want = tc.eval(env, ID_LEVEL_SUB, ty)?;
            let ok = tc.check_term(env, ID_LEVEL_SUB, v, want)?;
            tc.req(
                ok,
                "definition/theorem body type does not match declared signature",
            )
        })
    }

    /// Infers `ty_e` has type `Sort(u)` and returns `u`.
    pub fn ensure_type_sort(&mut self, ty_e: ExprId) -> Result<LevelId, KernelError> {
        let r = self.ensure_sort_at(EMPTY_FRAME, ID_LEVEL_SUB, ty_e);
        self.export(r)
    }

    pub(crate) fn infer_sort_unchecked(&mut self, ty_e: ExprId) -> Result<LevelId, KernelError> {
        let r = self
            .infer(EMPTY_FRAME, ID_LEVEL_SUB, ty_e, Mode::Only)
            .and_then(|s| self.ensure_sort_val(s));
        self.export(r)
    }

    pub(crate) fn mark_tainted(&mut self) {
        self.s.tainted = true;
    }
    fn ensure_sort_at(&mut self, env: FrameId, sub: LevelSubId, ty_e: ExprId) -> R<LevelId> {
        let s = self.infer(env, sub, ty_e, Mode::Check)?;
        self.ensure_sort_val(s)
    }

    fn eval_checked_dom_raw(&mut self, env: FrameId, sub: LevelSubId, dom_e: ExprId) -> ValId {
        let ent = self.entry(dom_e);
        let tag = (ent.w0 & 0xF) as u8;
        if tag == TAG_BVAR {
            let Some(v) = frame_get(&self.s.bank, env, ent.w1) else {
                return self.fail_val("loose bvar in infer_type");
            };
            if let Some(ty) = bare_local_ty(&self.s.bank, v)
                && (self.raw(ty).0[0] & 7) == VT_SORT
            {
                return v;
            }
            let Ok(ty) = self.type_of_val(v) else {
                return NONE;
            };
            if self.ensure_sort_val(ty).is_err() {
                return NONE;
            }
            return v;
        }
        if tag == TAG_SORT {
            if (ent.w0 & 0x20) == 0 && ent.w1 <= 1 {
                return if ent.w1 == 0 { DUMMY_VAL } else { SORT1_VAL };
            }
            let l = self.apply_sub(sub, ent.w1);
            return self.s.mk_sort(l);
        }
        let eff_sub = if (ent.w0 & 0x20) == 0 {
            ID_LEVEL_SUB
        } else {
            sub
        };
        if (ent.w0 & 0xFFFF_FF10) == 0 && dom_e < self.durable_lim {
            let kc = pack_u64(dom_e, eff_sub);
            let hc = mix64(kc);
            let cached_ty = self.s.wm[0].get_with_hash(hc, kc).copied().unwrap_or(NONE);
            if cached_ty != NONE
                && (cached_ty & CHECKED_BIT) != 0
                && (self.raw(cached_ty & !CHECKED_BIT).0[0] & 7) == VT_SORT
            {
                self.counters.infer_cache_hits += 1;
                if let Some(&ev) = self.s.wm[1].get_with_hash(hc, kc) {
                    return ev;
                }
                return self.eval_miss(EMPTY_FRAME, eff_sub, dom_e, hc, u64::MAX);
            }
        } else if ent.w3 != 0 && ExprEntry::has_open_slot_tag(tag) && self.local_consts.is_none() {
            let idx = (ent.w3 as usize) & crate::env::APP_MEMO_MASK;
            let slot = self.s.app_memo[idx];
            if slot.expr_id == dom_e
                && slot.sub == eff_sub
                && slot.ty_enc != NONE
                && (slot.ty_enc & CHECKED_BIT) != 0
                && (self.raw(slot.ty_enc & !CHECKED_BIT).0[0] & 7) == VT_SORT
                && self.app_env_matches(slot.ty_env, env, dom_e)
            {
                self.s.app_memo[idx].ty_env = env;
                self.counters.infer_cache_hits += 1;
                if slot.val != NONE && self.app_env_matches(slot.val_env, env, dom_e) {
                    self.s.app_memo[idx].val_env = env;
                    return slot.val;
                }
                if tag == TAG_APP {
                    return self.eval_open_app_miss(env, eff_sub, dom_e, ent, idx);
                }
                return self.eval_open_binder_miss(env, eff_sub, dom_e, ent, idx);
            }
        } else {
            let ko = pack_open(dom_e, eff_sub, env);
            if ko != u64::MAX {
                let ho = mix64(ko);
                if let Some(cached_ty) = self.s.ec_open[0].get_with_hash(ho, ko)
                    && (cached_ty & CHECKED_BIT) != 0
                    && (self.raw(cached_ty & !CHECKED_BIT).0[0] & 7) == VT_SORT
                {
                    self.counters.infer_cache_hits += 1;
                    if let Some(ev) = self.s.ec_open[1].get_with_hash(ho, ko) {
                        return ev;
                    }
                    return self.eval_miss(env, eff_sub, dom_e, ho, ko);
                }
            }
        }
        if self.ensure_sort_at(env, sub, dom_e).is_err() {
            return NONE;
        }
        self.eval_raw(env, sub, dom_e)
    }

    fn ensure_sort_val(&mut self, t: ValId) -> R<LevelId> {
        if let ValView::Sort(l) = self.decode(t) {
            return Ok(l);
        }
        let w = self.whnf_val(t)?;
        match self.decode(w) {
            ValView::Sort(l) => Ok(l),
            _ => self.fail("type expected (Sort)"),
        }
    }

    fn is_prop_val(&mut self, ty_v: ValId) -> R<bool> {
        let s = self.type_of_val(ty_v)?;
        let sw = self.whnf_val(s)?;
        Ok(
            matches!(self.decode(sw), ValView::Sort(l) if level_is_zero(&self.env.levels, &mut self.s.level_scratch, l)),
        )
    }

    fn infer_const(&mut self, cname: NameId, ls: LevelSliceId) -> R<ValId> {
        if ls == EMPTY_LEVELS
            && self.local_consts.is_none()
            && let Some(ty) = self.s.try_mono_const_ty(cname)
        {
            return Ok(ty);
        }
        let key = pack_u64(cname, ls);
        let h = mix64(key);
        if self.local_consts.is_none()
            && let Some(&w) = self.s.wm64[0].get_with_hash(h, key)
            && (w as u32) != NONE
        {
            let ty = w as u32;
            if ls == EMPTY_LEVELS {
                self.s.put_mono_const_pair(cname, (w >> 32) as u32, ty);
            }
            return Ok(ty);
        }
        let Some(info) = self.lookup_const(cname) else {
            let dn = format_name(&self.env.names, cname);
            return self.fail(format!("unknown constant `{dn}`"));
        };
        self.req(
            level_slice(&self.s.subs, ls).len() == info.level_params.len(),
            "constant universe arity mismatch",
        )?;
        let sub = if ls == EMPTY_LEVELS {
            ID_LEVEL_SUB
        } else {
            self.mk_sub(&info.level_params, ls)
        };
        let v = self.eval(EMPTY_FRAME, sub, info.ty)?;
        if self.local_consts.is_none() && !is_open_id(v) {
            let e = self.s.wm64[0].get_or_insert_with_hash(h, key, || u64::MAX);
            let hd = (*e >> 32) as u32;
            *e = pack_u64(hd, v);
            if ls == EMPTY_LEVELS {
                self.s.put_mono_const_pair(cname, hd, v);
            }
        }
        Ok(v)
    }

    fn literal_type_val(&mut self, cname: NameId, label: &'static str) -> R<ValId> {
        let Some(info) = self.lookup_const(cname) else {
            return self.fail(label);
        };
        self.req(
            info.level_params.is_empty(),
            "invalid literal type universe params",
        )?;
        let ty = self.s.mk_const_head(cname, EMPTY_LEVELS);
        let s = self.type_of_val(ty)?;
        let l = self.ensure_sort_val(s)?;
        let ok = level_eq(&self.env.levels, &mut self.s.level_scratch, l, LEVEL_ONE);
        self.req(ok, "invalid literal type sort")?;
        Ok(ty)
    }
    #[inline(always)]
    fn type_of_val(&mut self, v: ValId) -> R<ValId> {
        let cached = self.memo(v).ty;
        if cached != NONE {
            Ok(cached & !CHECKED_BIT)
        } else {
            self.type_of_miss(v)
        }
    }

    #[inline(never)]
    fn type_of_miss(&mut self, v: ValId) -> R<ValId> {
        guard_stack!(self, |tc| tc.type_of_miss(v));
        self.tick()?;
        let t = match self.decode(v) {
            ValView::Sort(l) => {
                let su = intern_level_succ(&mut self.levels_mut(), l);
                self.s.mk_sort(su)
            }
            ValView::NatSmall(_) | ValView::NatBig(_) => {
                self.literal_type_val(self.env.wk.nat, "Nat not in environment")?
            }
            ValView::Str(_) => {
                self.literal_type_val(self.env.wk.string_ty, "String not in environment")?
            }
            ValView::Pi(d, c) => {
                let s1_v = self.type_of_val(d)?;
                let s1 = self.ensure_sort_val(s1_v)?;
                let s2_v = self.with_depth(|tc| {
                    let x = tc.binder_local(d);
                    let b = tc.inst_clo(c, x)?;
                    tc.type_of_val(b)
                })?;
                let s2 = self.ensure_sort_val(s2_v)?;
                let im = intern_level_imax(&mut self.levels_mut(), s1, s2);
                self.s.mk_sort(im)
            }
            ValView::Lam(de, c) => {
                let d = self.eval(c.frame, c.sub, de)?;
                self.s.hc_intern(
                    ValRaw::binder(VT_PI, d, Clos { typed: true, ..c }),
                    any_open_id(v, d),
                )
            }
            ValView::Neu(head, st, len) => {
                let mut cur_t = match head {
                    Head::Local(li) => self.s.bank.locals[li as usize].1,
                    Head::Const(cname, ls) => self.infer_const(cname, ls)?,
                    Head::Proj(sname, idx, sv) => {
                        self.proj_type_val(sname, idx, sv, None, false)?
                    }
                };
                let mut i = 0;
                while i < len {
                    let mut p = self.spine_at((st + i) as usize);
                    let w = if (self.raw(cur_t).0[0] & 7) == VT_PI {
                        cur_t
                    } else {
                        self.whnf_val(cur_t)?
                    };
                    let ValView::Pi(_, c) = self.decode(w) else {
                        return self.fail("function expected in neutral spine");
                    };
                    i += 1;
                    let c_cod = self.memo(w).whnf_core;
                    if c_cod != NONE {
                        cur_t = c_cod;
                        continue;
                    }
                    if !c.uses_b0 {
                        if !is_open_id(w) && !self.deriving {
                            cur_t = self.inst_pi(w, c, DUMMY_VAL)?;
                            continue;
                        }
                        p = DUMMY_VAL;
                    } else {
                        let h = hash_u32x2(w, p);
                        if let Some(v) = get_inst_pi_in(&self.s.ec2, h, w, p) {
                            cur_t = v;
                            continue;
                        }
                        let can_fuse = i < len
                            && !c.typed
                            && (self.entry(c.body).w0 & 0xF) as u8 == TAG_PI
                            && should_fuse_pi_in(&mut self.s.seen_pi, w, p, h);
                        if !can_fuse {
                            let v = self.inst_pi_miss(w, c, p, h);
                            cur_t = self.ok_val(v)?;
                            continue;
                        }
                    }
                    if i < len && !c.typed && (self.entry(c.body).w0 & 0xF) as u8 == TAG_PI {
                        let mut capture = c.frame;
                        let mut pi_e = c.body;
                        loop {
                            let pi_ent = self.entry(pi_e);
                            capture = if (pi_ent.w0 >> 8) == 0 {
                                EMPTY_FRAME
                            } else {
                                self.s.push_frame(capture, p)
                            };
                            p = self.spine_at((st + i) as usize);
                            i += 1;
                            let next_body = pi_ent.w2;
                            let more_pi =
                                i < len && (self.entry(next_body).w0 & 0xF) as u8 == TAG_PI;
                            if !more_pi {
                                let end_env = if (self.entry(next_body).w0 >> 8) == 0 {
                                    EMPTY_FRAME
                                } else {
                                    self.s.push_frame(capture, p)
                                };
                                cur_t = self.eval(end_env, c.sub, next_body)?;
                                break;
                            }
                            pi_e = next_body;
                        }
                    } else {
                        cur_t = self.inst_pi(w, c, p)?;
                    }
                }
                cur_t
            }
        };
        set_ty_if_none(&mut self.s.bank, v, t);
        Ok(t)
    }

    fn proj_type_val(
        &mut self,
        sname: NameId,
        idx: u32,
        sv: ValId,
        known_ty: Option<ValId>,
        check_prop: bool,
    ) -> R<ValId> {
        let st = match known_ty {
            Some(t) => t,
            None => self.type_of_val(sv)?,
        };
        let st_w = self.whnf_val(st)?;
        let ValView::Neu(Head::Const(iname, ls), sp_st, sp_len) = self.decode(st_w) else {
            return self.fail("projection target does not have inductive structure type");
        };
        self.req(iname == sname, "projection structure name mismatch")?;
        if self.local_consts.is_none()
            && let Some(ref plans) = self.env.sealed_plans
            && let Some(ind_info) = self.lookup_const(sname)
            && let Some(&sp) = plans.struct_plans.get(ind_info.order_id as usize)
            && sp.fields_start != u32::MAX
            && sp_len == u32::from(sp.num_params)
            && idx < u32::from(sp.num_fields)
            && (!check_prop || sp.always_nonzero_sort)
        {
            let (fdom, non_dep) = plans.struct_fields[(sp.fields_start + idx) as usize];
            if non_dep
                && (sp_len + idx) <= 48
                && let Some(cinfo) = self.lookup_const(sp.ctor_name)
                && level_slice(&self.s.subs, ls).len() == cinfo.level_params.len()
            {
                let fde = self.entry(fdom);
                if (fde.w0 & 0xF) as u8 == TAG_BVAR && fde.w1 >= idx && (fde.w1 - idx) < sp_len {
                    return Ok(val_spine_at(
                        &self.s.bank,
                        (sp_st + sp_len - 1 - (fde.w1 - idx)) as usize,
                    ));
                }
                let tot = (idx + sp_len) as usize;
                let f_env = if tot == 0 {
                    EMPTY_FRAME
                } else if idx == 0 && sp_len == 1 {
                    let p0 = self.spine_at(sp_st as usize);
                    self.s.push_frame(EMPTY_FRAME, p0)
                } else {
                    let mut buf = [DUMMY_VAL; 48];
                    let mut open = false;
                    let np = sp_len as usize;
                    for k in 0..np {
                        let pk = self.spine_at(sp_st as usize + (np - 1 - k));
                        buf[idx as usize + k] = pk;
                        if is_open_id(pk) {
                            open = true;
                        }
                    }
                    mk_frame_slice(&mut self.s.bank, &mut self.s.it, &buf[..tot], open)
                };
                let c_sub = if ls == EMPTY_LEVELS {
                    ID_LEVEL_SUB
                } else {
                    self.mk_sub(&cinfo.level_params, ls)
                };
                return self.eval(f_env, c_sub, fdom);
            }
        }
        let Some((_, ctor, np, nf)) =
            self.env
                .single_ctor_struct(self.local_consts, self.order_ceiling, sname, true)
        else {
            return self.fail("projections require single-constructor zero-index structures");
        };
        self.req(
            sp_len == np && idx < nf,
            "projection index or parameter mismatch",
        )?;
        let maybe_prop = check_prop && {
            let s_ty = self.type_of_val(st_w)?;
            let sort = self.ensure_sort_val(s_ty)?;
            !level_is_always_nonzero(&self.levels(), sort)
        };
        let params = self.spine(sp_st, sp_len).to_vec();
        let ctor_base = self.infer_const(ctor, ls)?;
        let Some(mut r) = self.inst_params(ctor_base, &params, false)? else {
            return self.fail("malformed constructor parameter telescope");
        };
        for i in 0..idx {
            let w = self.whnf_val(r)?;
            let ValView::Pi(d, c) = self.decode(w) else {
                return self.fail("malformed constructor field telescope");
            };
            let pj = if c.uses_b0 {
                let ok = !maybe_prop || self.is_prop_val(d)?;
                self.req(ok, "invalid dependent projection from Prop structure")?;
                self.mk_proj(sname, i, sv)
            } else {
                DUMMY_VAL
            };
            r = self.inst_clo(c, pj)?;
        }
        let w = self.whnf_val(r)?;
        let ValView::Pi(d, _) = self.decode(w) else {
            return self.fail("malformed constructor field telescope");
        };
        let ok = !maybe_prop || self.is_prop_val(d)?;
        self.req(
            ok,
            "invalid projection of non-Prop field from Prop structure",
        )?;
        Ok(d)
    }
    #[inline(always)]
    fn inst_pi(&mut self, p_val: ValId, c: Clos, x: ValId) -> R<ValId> {
        let v = self.inst_pi_raw(p_val, c, x);
        self.ok_val(v)
    }
    #[inline(always)]
    fn inst_pi_raw(&mut self, p_val: ValId, c: Clos, x: ValId) -> ValId {
        let c_cod = self.memo(p_val).whnf_core;
        if c_cod != NONE {
            return c_cod;
        }
        if !c.uses_b0 {
            return self.inst_pi_const_miss(p_val, c);
        }
        let h = hash_u32x2(p_val, x);
        if let Some(v) = get_inst_pi_in(&self.s.ec2, h, p_val, x) {
            return v;
        }
        self.inst_pi_miss(p_val, c, x, h)
    }

    #[inline(never)]
    fn inst_pi_const_miss(&mut self, p_val: ValId, c: Clos) -> ValId {
        let v = vtry!(self.inst_clo_raw(c, DUMMY_VAL));
        if !self.deriving || !is_open_id(p_val) {
            set_whnf_core(&mut self.s.bank, p_val, v);
        }
        v
    }

    #[inline(never)]
    fn inst_pi_miss(&mut self, p_val: ValId, c: Clos, x: ValId, h: u64) -> ValId {
        let v = vtry!(self.inst_clo_raw(c, x));
        if !self.deriving || !any_open_id(p_val, x) {
            put_inst_pi_in(&mut self.s.ec2, h, p_val, x, v);
        }
        v
    }

    #[inline(always)]
    fn infer(&mut self, env: FrameId, sub: LevelSubId, e: ExprId, mode: Mode) -> R<ValId> {
        let v = self.infer_raw(env, sub, e, mode);
        self.ok_val(v)
    }

    #[inline(always)]
    fn infer_raw(&mut self, env: FrameId, sub: LevelSubId, e: ExprId, mode: Mode) -> ValId {
        self.counters.infer_calls += 1;
        let ent = self.entry(e);
        let tag = (ent.w0 & 0xF) as u8;
        if tag == TAG_BVAR {
            flow_inc!(self, INFER_ATOM);
            let Some(v) = frame_get(&self.s.bank, env, ent.w1) else {
                return self.fail_val("loose bvar in infer_type");
            };
            return match bare_local_ty(&self.s.bank, v) {
                Some(ty) => ty,
                None => self.type_of_val(v).unwrap_or(NONE),
            };
        }
        if tag == TAG_SORT && (ent.w0 & 0x20) == 0 && ent.w1 == 0 {
            flow_inc!(self, INFER_ATOM);
            return SORT1_VAL;
        }
        let is_mono_c = tag == TAG_CONST && ent.w3 == 0;
        if is_mono_c
            && self.local_consts.is_none()
            && let Some(ty) = self.s.try_mono_const_ty(ent.w1)
        {
            flow_inc!(self, INFER_MONO_CONST_HIT);
            self.counters.infer_cache_hits += 1;
            return ty;
        }
        self.infer_cached(env, sub, e, ent, mode)
    }

    #[inline(always)]
    fn ty_mode_ok(ty_enc: u32, mode: Mode) -> bool {
        if (ty_enc & CHECKED_BIT) != 0 {
            return true;
        }
        mode == Mode::Only
    }

    fn infer_cached(
        &mut self,
        env: FrameId,
        mut sub: LevelSubId,
        e: ExprId,
        ent: ExprEntry,
        mode: Mode,
    ) -> ValId {
        let w0 = ent.w0;
        if (w0 & 0x20) == 0 {
            sub = ID_LEVEL_SUB;
        }
        if (w0 & 0xFFFF_FF10) == 0 && e < self.durable_lim {
            let kc = pack_u64(e, sub);
            let hc = mix64(kc);
            let cached = self.s.wm[0].get_with_hash(hc, kc).copied().unwrap_or(NONE);
            if cached != NONE && Self::ty_mode_ok(cached, mode) {
                flow_inc!(self, INFER_CLOSED_HIT);
                self.counters.infer_cache_hits += 1;
                return cached & !CHECKED_BIT;
            }
            flow_inc!(self, INFER_CLOSED_MISS);
            return self.infer_slow(EMPTY_FRAME, sub, e, mode, hc, true);
        }
        let tag = (w0 & 0xF) as u8;
        if ent.w3 != 0 && ExprEntry::has_open_slot_tag(tag) && self.local_consts.is_none() {
            let idx = (ent.w3 as usize) & crate::env::APP_MEMO_MASK;
            let slot = self.s.app_memo[idx];
            if slot.expr_id == e
                && slot.sub == sub
                && slot.ty_enc != NONE
                && Self::ty_mode_ok(slot.ty_enc, mode)
                && self.app_env_matches(slot.ty_env, env, e)
            {
                flow_inc!(
                    self,
                    slot.ty_env == env,
                    INFER_OPEN_EXACT_HIT,
                    INFER_OPEN_PROJ_HIT
                );
                self.s.app_memo[idx].ty_env = env;
                self.counters.infer_cache_hits += 1;
                return slot.ty_enc & !CHECKED_BIT;
            }
            flow_inc!(self, INFER_OPEN_MISS);
            if tag == TAG_APP {
                return self.infer_open_app_miss(env, sub, e, mode, idx);
            }
            return self.infer_open_binder_miss(env, sub, e, mode, idx);
        }
        let ko = pack_open(e, sub, env);
        let ho = if ko != u64::MAX { mix64(ko) } else { 0 };
        if ko != u64::MAX
            && let Some(cached) = self.s.ec_open[0].get_with_hash(ho, ko)
            && Self::ty_mode_ok(cached, mode)
        {
            flow_inc!(self, INFER_OTHER_OPEN_HIT);
            self.counters.infer_cache_hits += 1;
            return cached & !CHECKED_BIT;
        }
        flow_inc!(self, INFER_OTHER_OPEN_MISS);
        self.infer_slow(env, sub, e, mode, ho, false)
    }

    fn save_open_ty_slot(
        &mut self,
        idx: usize,
        e: ExprId,
        sub: LevelSubId,
        env: FrameId,
        mode: Mode,
        ty: ValId,
    ) {
        let enc = ty | if mode == Mode::Check { CHECKED_BIT } else { 0 };
        let slot = &mut self.s.app_memo[idx];
        if slot.expr_id == e && slot.sub == sub {
            let prev_chk = if slot.ty_enc != NONE && slot.ty_env == env {
                slot.ty_enc & CHECKED_BIT
            } else {
                0
            };
            (slot.ty_env, slot.ty_enc) = (env, enc | prev_chk);
        } else {
            *slot = crate::env::OpenAppSlot {
                expr_id: e,
                sub,
                ty_env: env,
                ty_enc: enc,
                ..crate::env::OpenAppSlot::EMPTY
            };
        }
    }

    fn infer_app_core(&mut self, env: FrameId, sub: LevelSubId, e: ExprId, mode: Mode) -> ValId {
        let mut raw16 = [0u32; 16];
        let (cur, n, more) =
            collect_app_slice(self.base_entries, e, &mut raw16, |id| self.exprs.entry(id));
        if !more {
            self.infer_spine(env, sub, cur, &raw16[..n], mode)
        } else {
            let (cw, ov) = collect_apps_wide(self.base_entries, e, |id| self.exprs.entry(id));
            self.infer_spine(env, sub, cw, &ov, mode)
        }
    }

    #[inline(never)]
    fn infer_open_binder_miss(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
        idx: usize,
    ) -> ValId {
        let ty = vtry!(self.infer_slow(env, sub, e, mode, u64::MAX, false));
        self.save_open_ty_slot(idx, e, sub, env, mode, ty);
        ty
    }

    #[inline(never)]
    fn infer_open_app_miss(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
        idx: usize,
    ) -> ValId {
        step_val!(self, |tc| tc.infer_open_app_miss(env, sub, e, mode, idx));
        let ty = vtry!(self.infer_app_core(env, sub, e, mode));
        self.save_open_ty_slot(idx, e, sub, env, mode, ty);
        ty
    }

    #[inline(never)]
    fn infer_slow(
        &mut self,
        raw_env: FrameId,
        sub: LevelSubId,
        e: ExprId,
        mode: Mode,
        h_in: u64,
        closed: bool,
    ) -> ValId {
        step_val!(self, |tc| tc
            .infer_slow(raw_env, sub, e, mode, h_in, closed));
        let ent = self.entry(e);
        let tag = (ent.w0 & 0xF) as u8;
        if tag == TAG_FVAR {
            let v = vtry!(self.fvar_val(ent.w1).unwrap_or(NONE));
            return self.s.bank.locals[(self.raw(v).0[0] >> 32) as usize].1;
        }
        let env = if !closed && matches!(tag, TAG_LAM | TAG_PI | TAG_LET) {
            let Some(id) = self.trim_env(raw_env, ent.w0, e) else {
                return self.fail_val("loose bvar in closure");
            };
            id
        } else {
            raw_env
        };
        if !closed
            && h_in != u64::MAX
            && let Some(hit) = probe_open_infer_in(
                &mut self.s.ec_open[0],
                (e, sub, raw_env, env),
                h_in,
                mode == Mode::Only,
            )
        {
            self.counters.infer_cache_hits += 1;
            return hit;
        }
        let has_fv = ((ent.w0 >> 4) & (FLAG_HAS_FVAR as u32)) != 0 || e >= self.durable_lim;
        let ty = match tag {
            TAG_SORT => {
                let l = self.apply_sub(sub, ent.w1);
                let su = intern_level_succ(&mut self.levels_mut(), l);
                self.s.mk_sort(su)
            }
            TAG_CONST => {
                let ls = self
                    .s
                    .const_lslice(&self.exprs, &self.env.levels, sub, e, ent);
                vtry!(self.infer_const(ent.w1, ls).unwrap_or(NONE))
            }
            TAG_NAT => vtry!(
                self.literal_type_val(self.env.wk.nat, "Nat not in environment")
                    .unwrap_or(NONE)
            ),
            TAG_STR => vtry!(
                self.literal_type_val(self.env.wk.string_ty, "String not in environment")
                    .unwrap_or(NONE)
            ),
            TAG_APP => vtry!(self.infer_app_core(env, sub, e, mode)),
            TAG_LAM => {
                let dom = if mode == Mode::Check {
                    vtry!(self.eval_checked_dom_raw(env, sub, ent.w1))
                } else {
                    vtry!(self.eval_raw(env, sub, ent.w1))
                };
                let mut bt_pair = None;
                if mode == Mode::Check {
                    let saved = self.binder_depth;
                    let x = self.binder_local(dom);
                    let e1 = self.s.push_frame(env, x);
                    let bt = self.infer_raw(e1, sub, ent.w2, Mode::Check);
                    self.binder_depth = saved;
                    if bt == NONE {
                        return NONE;
                    }
                    bt_pair = Some((x, bt));
                }
                let mut clo = mk_clos(env, sub, ent.w2, ent.w0, true);
                if let Some((_, bt)) = bt_pair
                    && !self.deriving
                    && !is_open_id(bt)
                {
                    clo.uses_b0 = false;
                }
                let p_val = self.s.hc_intern(
                    ValRaw::binder(VT_PI, dom, clo),
                    any_open_id(dom, env) || has_fv,
                );
                if let Some((x, bt)) = bt_pair
                    && !self.deriving
                {
                    if !clo.uses_b0 {
                        set_whnf_core(&mut self.s.bank, p_val, bt);
                    } else {
                        put_inst_pi_in(&mut self.s.ec2, hash_u32x2(p_val, x), p_val, x, bt);
                    }
                }
                p_val
            }
            TAG_PI => {
                let s1_v = vtry!(self.infer_raw(env, sub, ent.w1, mode));
                let Ok(s1) = self.ensure_sort_val(s1_v) else {
                    return NONE;
                };
                let dom = vtry!(self.eval_raw(env, sub, ent.w1));
                let saved = self.binder_depth;
                let x = self.binder_local(dom);
                let e1 = self.s.push_frame(env, x);
                let s2_v = self.infer_raw(e1, sub, ent.w2, mode);
                self.binder_depth = saved;
                if s2_v == NONE {
                    return NONE;
                }
                let Ok(s2) = self.ensure_sort_val(s2_v) else {
                    return NONE;
                };
                let im = intern_level_imax(&mut self.levels_mut(), s1, s2);
                self.s.mk_sort(im)
            }
            TAG_LET => {
                let mut tv = DUMMY_VAL;
                if mode == Mode::Check {
                    tv = vtry!(self.eval_checked_dom_raw(env, sub, ent.w1));
                    if !self.check_arg(env, sub, ent.w2, tv, "let value type mismatch") {
                        return NONE;
                    }
                }
                let v = vtry!(self.eval_raw(env, sub, ent.w2));
                let te = self.entry(ent.w1);
                if mode == Mode::Check
                    && (te.w0 & 0xF) as u8 == TAG_CONST
                    && te.w1 == self.env.wk.nat
                    && te.w3 == 0
                {
                    let uid = self.s.next_local_uid;
                    self.s.next_local_uid += 1;
                    let x = self.s.mk_local_raw(uid, tv, v);
                    let env1 = self.s.push_frame(env, x);
                    let bt = vtry!(self.infer_raw(env1, sub, ent.w3, Mode::Check));
                    vtry!(self.run_zeta(Subst::One(uid, v), bt).unwrap_or(NONE))
                } else {
                    let env1 = self.s.push_frame(env, v);
                    vtry!(self.infer_raw(env1, sub, ent.w3, mode))
                }
            }
            TAG_PROJ => {
                let known_ty = if mode == Mode::Check {
                    let t = self.infer_raw(env, sub, ent.w3, Mode::Check);
                    if t == NONE {
                        return NONE;
                    }
                    Some(t)
                } else {
                    None
                };
                let sv = vtry!(self.eval_raw(env, sub, ent.w3));
                let p_neu = self.s.mk_neu(Head::Proj(ent.w1, ent.w2, sv), &[]);
                let m_ty = self.memo(p_neu).ty;
                if m_ty != NONE && ((m_ty & CHECKED_BIT) != 0 || mode == Mode::Only) {
                    m_ty & !CHECKED_BIT
                } else {
                    let pt = vtry!(
                        self.proj_type_val(ent.w1, ent.w2, sv, known_ty, mode == Mode::Check)
                            .unwrap_or(NONE)
                    );
                    set_ty_checked(&mut self.s.bank, p_neu, pt, mode == Mode::Check);
                    pt
                }
            }
            _ => unreachable!(),
        };
        let enc = ty | if mode == Mode::Check { CHECKED_BIT } else { 0 };
        if closed || h_in != u64::MAX {
            store_infer_in(
                &mut self.s.wm[0],
                &mut self.s.ec_open[0],
                (e, sub, raw_env, env),
                h_in,
                (closed, self.local_consts.is_none()),
                enc,
            );
        }
        ty
    }

    fn check_arg(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        a: ExprId,
        dom: ValId,
        msg: &'static str,
    ) -> bool {
        match self.check_term(env, sub, a, dom) {
            Ok(true) => true,
            Ok(false) => {
                self.fail_val(msg);
                false
            }
            Err(_) => false,
        }
    }

    fn check_term(&mut self, env: FrameId, sub: LevelSubId, a: ExprId, want: ValId) -> R<bool> {
        flow_inc!(self, CHECK_TERM_CALLS);
        if (self.entry(a).w0 & 0xF) as u8 == TAG_LAM {
            let pw = if (self.raw(want).0[0] & 7) == VT_PI {
                want
            } else {
                let w = self.whnf_val_raw(want);
                if w == NONE {
                    flow_inc!(self, CHECK_ERR);
                    return Err(self.last_stop);
                }
                w
            };
            if (self.raw(pw).0[0] & 7) == VT_PI {
                flow_inc!(self, CHECK_LAM_PI);
                return self.check_lam(env, sub, a, pw);
            }
        }
        let at = self.infer_raw(env, sub, a, Mode::Check);
        if at == NONE {
            flow_inc!(self, CHECK_ERR);
            return Err(self.last_stop);
        }
        if at == want {
            flow_inc!(self, CHECK_PTR_EQ_HIT);
            return Ok(true);
        }
        flow_inc!(self, CHECK_DEF_EQ_ENTERED);
        self.def_eq_val(at, want, true)
    }
    fn infer_spine(
        &mut self,
        env: FrameId,
        sub: LevelSubId,
        head_e: ExprId,
        rev_args: &[ExprId],
        mode: Mode,
    ) -> ValId {
        let he = self.entry(head_e);
        let htag = (he.w0 & 0xF) as u8;
        let (mut ft, rest) = if htag == TAG_CONST {
            let ls = self
                .s
                .const_lslice(&self.exprs, &self.env.levels, sub, head_e, he);
            (vtry!(self.infer_const(he.w1, ls).unwrap_or(NONE)), rev_args)
        } else if mode == Mode::Check && htag == TAG_LAM {
            let (&first_arg, tail) = rev_args.split_last().expect("non-empty spine");
            let dom = vtry!(self.eval_checked_dom_raw(env, sub, he.w1));
            if !self.check_arg(
                env,
                sub,
                first_arg,
                dom,
                "application argument type mismatch",
            ) {
                return NONE;
            }
            let uses0 = mk_clos(env, sub, he.w2, he.w0, true).uses_b0;
            let av = if uses0 {
                Some(vtry!(self.eval_raw(env, sub, first_arg)))
            } else {
                None
            };
            let saved = self.binder_depth;
            let x = self.binder_local(dom);
            let li = (self.raw(x).0[0] >> 32) as usize;
            let (uid, env1) = (self.s.bank.locals[li].0, self.s.push_frame(env, x));
            let t = self.infer_raw(env1, sub, he.w2, Mode::Check);
            self.binder_depth = saved;
            if t == NONE {
                return NONE;
            }
            let rt = match av {
                Some(v) => vtry!(self.run_zeta(Subst::One(uid, v), t).unwrap_or(NONE)),
                None => t,
            };
            (rt, tail)
        } else {
            (vtry!(self.infer_raw(env, sub, head_e, mode)), rev_args)
        };
        let mut idx = rest.len();
        while idx > 0 {
            idx -= 1;
            let a = rest[idx];
            if (self.raw(ft).0[0] & 7) != VT_PI {
                ft = vtry!(self.whnf_val_raw(ft));
            }
            let ValView::Pi(dom, c) = self.decode(ft) else {
                return self.fail_val("function expected in application");
            };
            if mode == Mode::Check
                && !self.check_arg(env, sub, a, dom, "application argument type mismatch")
            {
                return NONE;
            }
            let mut cur_x = if c.uses_b0 {
                vtry!(self.eval_raw(env, sub, a))
            } else {
                DUMMY_VAL
            };
            let c_cod = self.memo(ft).whnf_core;
            if c_cod != NONE {
                ft = c_cod;
                continue;
            }
            if !c.uses_b0 {
                if !is_open_id(ft) && !self.deriving {
                    ft = vtry!(self.inst_pi_const_miss(ft, c));
                    continue;
                }
            } else {
                let h = hash_u32x2(ft, cur_x);
                if let Some(v) = get_inst_pi_in(&self.s.ec2, h, ft, cur_x) {
                    ft = v;
                    continue;
                }
                let can_fuse = idx > 0
                    && !c.typed
                    && (self.entry(c.body).w0 & 0xF) as u8 == TAG_PI
                    && should_fuse_pi_in(&mut self.s.seen_pi, ft, cur_x, h);
                if !can_fuse {
                    ft = vtry!(self.inst_pi_miss(ft, c, cur_x, h));
                    continue;
                }
            }
            if idx > 0 && !c.typed && (self.entry(c.body).w0 & 0xF) as u8 == TAG_PI {
                let mut capture = c.frame;
                let mut pi_e = c.body;
                loop {
                    let pi_ent = self.entry(pi_e);
                    capture = if (pi_ent.w0 >> 8) == 0 {
                        EMPTY_FRAME
                    } else {
                        self.s.push_frame(capture, cur_x)
                    };
                    let next_dom = vtry!(self.eval_raw(capture, c.sub, pi_ent.w1));
                    idx -= 1;
                    let next_a = rest[idx];
                    if mode == Mode::Check
                        && !self.check_arg(
                            env,
                            sub,
                            next_a,
                            next_dom,
                            "application argument type mismatch",
                        )
                    {
                        return NONE;
                    }
                    let uses0 =
                        (pi_ent.w0 & ((crate::syntax::expr::FLAG_BODY_B0 as u32) << 4)) != 0;
                    cur_x = if uses0 {
                        vtry!(self.eval_raw(env, sub, next_a))
                    } else {
                        DUMMY_VAL
                    };
                    let next_body = pi_ent.w2;
                    let more_pi = idx > 0 && (self.entry(next_body).w0 & 0xF) as u8 == TAG_PI;
                    if !more_pi {
                        let end_env = if (self.entry(next_body).w0 >> 8) == 0 {
                            EMPTY_FRAME
                        } else {
                            self.s.push_frame(capture, cur_x)
                        };
                        ft = vtry!(self.eval_raw(end_env, c.sub, next_body));
                        break;
                    }
                    pi_e = next_body;
                }
            } else {
                ft = vtry!(self.inst_pi_raw(ft, c, cur_x));
            }
        }
        ft
    }

    #[inline(never)]
    fn check_lam(&mut self, env: FrameId, mut sub: LevelSubId, le: ExprId, want: ValId) -> R<bool> {
        guard_stack!(self, |tc| tc.check_lam(env, sub, le, want));
        let lw0 = self.entry(le).w0;
        if (lw0 & 0x20) == 0 {
            sub = ID_LEVEL_SUB;
        }
        let k_env = if (lw0 & 0xFFFF_FF10) == 0 {
            EMPTY_FRAME
        } else {
            env
        };
        let key = [le, sub, k_env, want];
        let h = hash_u64_pair(pack_u64(le, sub), pack_u64(k_env, want));
        if self.s.checked_lam.get_with_hash(h, key) == Some(true) {
            return Ok(true);
        }
        let ok = self.with_depth(|tc| {
            let (mut cur_env, mut cur_e, mut cur_want) = (env, le, want);
            loop {
                let ce = tc.entry(cur_e);
                if (ce.w0 & 0xF) as u8 != TAG_LAM {
                    break;
                }
                let pw = if (val_raw(&tc.s.bank, cur_want).0[0] & 7) == VT_PI {
                    cur_want
                } else {
                    tc.whnf_val(cur_want)?
                };
                let ValView::Pi(d, c) = tc.decode(pw) else {
                    cur_want = pw;
                    break;
                };
                tc.tick()?;
                let dom = {
                    let v = tc.eval_checked_dom_raw(cur_env, sub, ce.w1);
                    tc.ok_val(v)?
                };
                if dom != d && !tc.def_eq_val(dom, d, true)? {
                    return Ok(false);
                }
                let x = tc.binder_local(dom);
                (cur_env, cur_want, cur_e) =
                    (tc.s.push_frame(cur_env, x), tc.inst_pi(pw, c, x)?, ce.w2);
            }
            tc.check_term(cur_env, sub, cur_e, cur_want)
        })?;
        if ok {
            self.s.checked_lam.insert_with_hash(h, key, true);
        }
        Ok(ok)
    }
    #[inline(always)]
    fn def_eq_val(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        self.counters.def_eq_calls += 1;
        if t == s {
            return Ok(true);
        }
        let (rf_t, rf_s) = (rigid_fp(&self.s.bank, t), rigid_fp(&self.s.bank, s));
        if rf_t != 0 && rf_s != 0 && rf_t != rf_s {
            return Ok(false);
        }
        if let Some(ans) = lookup_verdict_in(&self.s.verdicts, t, s, typed) {
            self.counters.def_eq_cache_hits += 1;
            return Ok(ans);
        }
        self.def_eq_slow(t, s, typed)
    }

    #[inline(never)]
    fn def_eq_slow(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        self.tick()?;
        let mut fuel = 512u32;
        if same_val(&self.s.bank, t, s, &mut fuel) {
            self.save_verdict(t, s, typed, true);
            return Ok(true);
        }
        let eq = if self.stack_low() {
            self.hop_stack(|tc| tc.def_eq_core(t, s, typed))?
        } else {
            self.def_eq_core(t, s, typed)?
        };
        self.save_verdict(t, s, typed, eq);
        Ok(eq)
    }

    fn quick_eq(&mut self, t: ValId, s: ValId, typed: bool) -> R<Option<bool>> {
        if t == s || lookup_verdict_in(&self.s.verdicts, t, s, typed) == Some(true) {
            return Ok(Some(true));
        }
        Ok(match (self.decode(t), self.decode(s)) {
            (ValView::Lam(..), ValView::Lam(..)) | (ValView::Pi(..), ValView::Pi(..)) => {
                Some(self.def_eq_binding(t, s, typed)?)
            }
            (ValView::Sort(a), ValView::Sort(b)) => {
                Some(level_eq(&self.env.levels, &mut self.s.level_scratch, a, b))
            }
            (ValView::NatSmall(a), ValView::NatSmall(b)) => Some(a == b),
            (ValView::NatBig(a), ValView::NatBig(b)) => {
                Some(self.s.bank.nats[a as usize] == self.s.bank.nats[b as usize])
            }
            (ValView::NatSmall(_), ValView::NatBig(_))
            | (ValView::NatBig(_), ValView::NatSmall(_)) => Some(false),
            (ValView::Str(a), ValView::Str(b)) => {
                Some(a == b || self.exprs.string(a) == self.exprs.string(b))
            }
            _ => None,
        })
    }

    #[inline(never)]
    fn def_eq_binding(&mut self, t0: ValId, s0: ValId, typed: bool) -> R<bool> {
        self.with_depth(|tc| {
            let (mut t, mut s) = (t0, s0);
            loop {
                let (is_pi, td, c1, sd, c2) = match (tc.decode(t), tc.decode(s)) {
                    (ValView::Pi(td, c1), ValView::Pi(sd, c2)) => (true, td, c1, sd, c2),
                    (ValView::Lam(te, c1), ValView::Lam(se, c2)) => {
                        if te == se && c1.same_key(c2) {
                            return Ok(true);
                        }
                        (
                            false,
                            tc.eval(c1.frame, c1.sub, te)?,
                            c1,
                            tc.eval(c2.frame, c2.sub, se)?,
                            c2,
                        )
                    }
                    _ => return tc.def_eq_val(t, s, typed),
                };
                if td != sd && !tc.def_eq_val(td, sd, typed)? {
                    return Ok(false);
                }
                if c1.same_key(c2) {
                    return Ok(true);
                }
                let x = if c1.uses_b0 || c2.uses_b0 {
                    tc.s.conv_local(tc.binder_depth, sd)
                } else {
                    DUMMY_VAL
                };
                tc.binder_depth += 1;
                (t, s) = if is_pi {
                    (tc.inst_pi(t, c1, x)?, tc.inst_pi(s, c2, x)?)
                } else {
                    (tc.inst_clo(c1, x)?, tc.inst_clo(c2, x)?)
                };
            }
        })
    }

    fn try_const_congr(&mut self, a: ValId, b: ValId, typed: bool, reg_only: bool) -> R<bool> {
        let (
            ValView::Neu(Head::Const(ca, la), _, len_a),
            ValView::Neu(Head::Const(cb, lb), _, len_b),
        ) = (self.decode(a), self.decode(b))
        else {
            return Ok(false);
        };
        if len_a == 0 || len_a != len_b || ca != cb {
            return Ok(false);
        }
        let Some(hint) = self.delta_hint(a) else {
            return Ok(false);
        };
        if reg_only && !matches!(hint, Reducibility::Regular(_)) {
            return Ok(false);
        }
        if !self.levels_eq(la, lb) {
            return Ok(false);
        }
        let budget =
            if !reg_only && matches!(hint, Reducibility::Abbrev | Reducibility::Regular(0..=2)) {
                1_024
            } else {
                16_384
            };
        self.probe_args(a, b, typed, budget)
    }

    #[inline(never)]
    fn def_eq_core(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        if let Some(r) = self.quick_eq(t, s, typed)? {
            return Ok(r);
        }
        if self.env.bool_verified {
            let (bt, bf) = (self.env.wk.bool_true, self.env.wk.bool_false);
            for (x, y) in [(t, s), (s, t)] {
                if !is_open_id(x)
                    && matches!(self.decode(y), ValView::Neu(Head::Const(n, EMPTY_LEVELS), _, 0) if n == bt)
                {
                    let xw = self.whnf_val(x)?;
                    if let ValView::Neu(Head::Const(n, EMPTY_LEVELS), _, 0) = self.decode(xw)
                        && (n == bt || n == bf)
                    {
                        return Ok(n == bt);
                    }
                }
            }
        }
        if self.try_const_congr(t, s, typed, false)? {
            return Ok(true);
        }
        if typed && let Some(r) = self.check_proof_irrel(t, s)? {
            return Ok(r);
        }
        let (tn, sn) = (self.whnf_core_val(t)?, self.whnf_core_val(s)?);
        if (tn != t || sn != s)
            && let Some(r) = self.quick_eq(tn, sn, typed)?
        {
            return Ok(r);
        }
        let (tn, sn) = match self.lazy_delta(tn, sn, typed)? {
            Ok(r) => return Ok(r),
            Err(pair) => pair,
        };
        match (self.decode(tn), self.decode(sn)) {
            (ValView::Neu(Head::Const(ca, la), _, 0), ValView::Neu(Head::Const(cb, lb), _, 0))
                if ca == cb && self.levels_eq(la, lb) =>
            {
                return Ok(true);
            }
            (
                ValView::Neu(Head::Proj(ma, ia, xa), _, 0),
                ValView::Neu(Head::Proj(mb, ib, xb), _, 0),
            ) if (ma, ia) == (mb, ib) && self.def_eq_val(xa, xb, typed)? => {
                return Ok(true);
            }
            _ => {}
        }
        let (tnn, snn) = (self.whnf_core_val(tn)?, self.whnf_core_val(sn)?);
        if tnn != tn || snn != sn {
            return self.def_eq_core(tnn, snn, typed);
        }
        if self.def_eq_app(tn, sn, typed)?
            || self.eta_fun(tn, sn, typed)?
            || self.eta_fun(sn, tn, typed)?
            || self.eta_struct(tn, sn, typed)?
            || self.eta_struct(sn, tn, typed)?
            || self.eta_partial(tn, sn, typed)?
        {
            return Ok(true);
        }
        if let Some(r) = self.string_expand_eq(tn, sn, typed)? {
            return Ok(r);
        }
        if self.deriving || !self.unit_valued(tn, typed)? {
            return Ok(false);
        }
        let (tt, st) = (self.type_of_val(tn)?, self.type_of_val(sn)?);
        self.def_eq_core(tt, st, typed)
    }

    fn check_proof_irrel(&mut self, t: ValId, s: ValId) -> R<Option<bool>> {
        if self.deriving || self.not_proof(t) {
            return Ok(None);
        }
        let tt = self.type_of_val(t)?;
        if !self.is_prop_val(tt)? {
            return Ok(None);
        }
        self.counters.proof_irrel_hits += 1;
        if self.not_proof(s) {
            return Ok(Some(false));
        }
        let st = self.type_of_val(s)?;
        self.def_eq_val(tt, st, true).map(Some)
    }

    fn probe_args(&mut self, t: ValId, s: ValId, typed: bool, budget: u32) -> R<bool> {
        let vtier = usize::from(any_open_id(t, s));
        let fkey = pack_sym(t, s);
        let fh = mix64(fkey);
        if (self.s.verdicts[vtier]
            .get_with_hash(fh, fkey)
            .copied()
            .unwrap_or(0)
            & V_PFAIL)
            != 0
        {
            return Ok(false);
        }
        if self.get_fuel().is_some() {
            return self.args_eq(t, s, typed);
        }
        self.set_fuel(Some(budget));
        let r = self.args_eq(t, s, typed);
        self.set_fuel(None);
        match r {
            Ok(true) => Ok(true),
            Ok(false) | Err(Stop::Fuel) => {
                *self.s.verdicts[vtier].get_or_insert_with_hash(fh, fkey, || 0) |= V_PFAIL;
                Ok(false)
            }
            Err(Stop::Err) => Err(Stop::Err),
        }
    }

    fn args_eq(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        let (ValView::Neu(th, ts, tl), ValView::Neu(_, ss, sl)) = (self.decode(t), self.decode(s))
        else {
            return Ok(false);
        };
        if tl != sl {
            return Ok(false);
        }
        let n = tl as usize;
        if n == 0 {
            return Ok(true);
        }
        let rel = match th {
            Head::Const(cname, _) => self.s.relevant_mask64(
                self.env,
                self.local_consts,
                self.order_ceiling,
                &self.exprs,
                (cname, n, typed),
            ),
            _ => u64::MAX,
        };
        for i in 0..n {
            if i >= 64 || ((rel >> i) & 1) != 0 {
                let (ai, bi) = (
                    self.spine_at(ts as usize + i),
                    self.spine_at(ss as usize + i),
                );
                if ai != bi && !self.def_eq_val(ai, bi, typed)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn nat_offset_eq(&mut self, mut t: ValId, mut s: ValId, typed: bool) -> R<Option<bool>> {
        let is_zero = |tc: &Self, v: ValId| {
            v == NAT0_VAL
                || (tc.env.nat_verified
                    && matches!(tc.decode(v), ValView::Neu(Head::Const(c, EMPTY_LEVELS), _, 0) if c == tc.env.wk.nat_zero))
        };
        let is_succ = |tc: &Self, v: ValId| {
            tc.env.nat_verified
                && matches!(tc.decode(v), ValView::Neu(Head::Const(c, EMPTY_LEVELS), _, 1) if c == tc.env.wk.nat_succ)
        };
        let mut peeled = false;
        loop {
            if t == s || (is_zero(self, t) && is_zero(self, s)) {
                return Ok(Some(true));
            }
            if (is_succ(self, t) || is_succ(self, s))
                && let (Some(a), Some(b)) = (
                    self.s.nat_pred_val(self.env, t),
                    self.s.nat_pred_val(self.env, s),
                )
            {
                (t, s, peeled) = (a, b, true);
                continue;
            }
            return if peeled {
                self.def_eq_val(t, s, typed).map(Some)
            } else {
                Ok(None)
            };
        }
    }

    fn step_delta(&mut self, v: ValId) -> R<ValId> {
        match self.unfold_val(v, false)? {
            Some(u) => self.whnf_core_val(u),
            None => self.fail("delta hint without unfolding"),
        }
    }

    fn lazy_delta(
        &mut self,
        mut t: ValId,
        mut s: ValId,
        typed: bool,
    ) -> R<Result<bool, (ValId, ValId)>> {
        let (mut past, mut past_len, mut steps) = ([(false, DUMMY_VAL); 4], 0usize, 0u32);
        loop {
            if let Some(r) = self.nat_offset_eq(t, s, typed)? {
                return Ok(Ok(r));
            }
            let (ht, hs) = (self.delta_hint(t), self.delta_hint(s));
            let is_add = |tc: &Self, v: ValId| {
                tc.env.nat_verified
                    && matches!(tc.decode(v), ValView::Neu(Head::Const(c, EMPTY_LEVELS), _, 2) if c == tc.env.wk.nat_add)
            };
            let (ta, sa) = (is_add(self, t), is_add(self, s));
            if ta && sa && self.try_const_congr(t, s, typed, true)? {
                return Ok(Ok(true));
            }
            let (defer_t, defer_s) = (
                ta && !sa && hs.is_some() && steps < 16,
                sa && !ta && ht.is_some() && steps < 16,
            );
            if !is_open_id(t)
                && let Some(tv) = self.reduce_nat_opt(t, !defer_t)?
            {
                return Ok(Ok(self.def_eq_core(tv, s, typed)?));
            }
            if !is_open_id(s)
                && let Some(sv) = self.reduce_nat_opt(s, !defer_s)?
            {
                return Ok(Ok(self.def_eq_core(t, sv, typed)?));
            }
            if past_len > 0 && self.met_past(t, s, &past[..past_len], typed)? {
                return Ok(Ok(true));
            }
            match (ht, hs) {
                (None, None) => return Ok(Err((t, s))),
                (Some(_), None) => t = self.step_delta(t)?,
                (None, Some(_)) => s = self.step_delta(s)?,
                (Some(ha), Some(hb)) => {
                    let ord = if defer_t {
                        Ordering::Greater
                    } else if defer_s {
                        Ordering::Less
                    } else {
                        ha.cmp_prio(hb)
                    };
                    if ord == Ordering::Equal {
                        if self.try_const_congr(t, s, typed, true)? {
                            return Ok(Ok(true));
                        }
                        (t, s) = (self.step_delta(t)?, self.step_delta(s)?);
                    } else {
                        let (right, h_cur, cur) = if ord == Ordering::Greater {
                            (true, hb, s)
                        } else {
                            (false, ha, t)
                        };
                        if past_len < 4
                            && matches!(h_cur, Reducibility::Regular(_))
                            && matches!(self.decode(cur), ValView::Neu(Head::Const(..), _, len) if len > 0)
                        {
                            past[past_len] = (right, cur);
                            past_len += 1;
                        }
                        if right {
                            s = self.step_delta(s)?;
                        } else {
                            t = self.step_delta(t)?;
                        }
                    }
                }
            }
            steps += 1;
            if let Some(r) = self.quick_eq(t, s, typed)? {
                return Ok(Ok(r));
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn met_past(&mut self, t: ValId, s: ValId, past: &[(bool, ValId)], typed: bool) -> R<bool> {
        for &(right, p) in past {
            if self.try_const_congr(if right { t } else { s }, p, typed, true)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn def_eq_app(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        let (ValView::Neu(th, _, tl), ValView::Neu(sh, _, sl)) = (self.decode(t), self.decode(s))
        else {
            return Ok(false);
        };
        if tl == 0 || tl != sl {
            return Ok(false);
        }
        let h_eq = match (th, sh) {
            (Head::Local(ia), Head::Local(ib)) => ia == ib,
            (Head::Const(ca, la), Head::Const(cb, lb)) => ca == cb && self.levels_eq(la, lb),
            (Head::Proj(ma, ia, xa), Head::Proj(mb, ib, xb)) => {
                ma == mb && ia == ib && self.def_eq_val(xa, xb, typed)?
            }
            _ => false,
        };
        if h_eq {
            self.args_eq(t, s, typed)
        } else {
            Ok(false)
        }
    }

    fn eta_fun(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        let ValView::Lam(tl, tc_clo) = self.decode(t) else {
            return Ok(false);
        };
        if (self.raw(s).0[0] & 7) == VT_LAM || self.deriving {
            return Ok(false);
        }
        let st = self.type_of_val(s)?;
        let st_w = self.whnf_val(st)?;
        let ValView::Pi(d, _) = self.decode(st_w) else {
            return Ok(false);
        };
        let td = self.eval(tc_clo.frame, tc_clo.sub, tl)?;
        if td != d && !self.def_eq_val(td, d, typed)? {
            return Ok(false);
        }
        self.with_depth(|tc| {
            let x = tc.binder_local(d);
            let (a, b) = (tc.inst_clo(tc_clo, x)?, tc.apply(s, &[x])?);
            tc.def_eq_val(a, b, typed)
        })
    }

    fn eta_struct(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        if self.deriving {
            return Ok(false);
        }
        let ValView::Neu(Head::Const(ctor_name, cls), st, len) = self.decode(s) else {
            return Ok(false);
        };
        let Some(DeclKind::Constructor {
            induct,
            num_params,
            num_fields,
            ..
        }) = self.lookup_const(ctor_name).map(|i| &i.kind)
        else {
            return Ok(false);
        };
        let (induct, np, nf) = (*induct, *num_params, *num_fields);
        if len != np + nf {
            return Ok(false);
        }
        let Some((cn, _, _, ttw, _)) = self.struct_eta_check(induct, t, Some(cls), typed)? else {
            return Ok(false);
        };
        if cn != ctor_name {
            return Ok(false);
        }
        let st_ty = self.type_of_val(s)?;
        if !self.def_eq_val(ttw, st_ty, typed)? {
            return Ok(false);
        }
        for (i, fv) in self.spine(st + np, nf).to_vec().into_iter().enumerate() {
            let p = self.mk_proj(induct, i as u32, t);
            if !self.def_eq_val(p, fv, typed)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn string_expand_eq(&mut self, t: ValId, s: ValId, typed: bool) -> R<Option<bool>> {
        let (wk, lc, ceil) = (&self.env.wk, self.local_consts, self.order_ceiling);
        for (a, b, flip) in [(t, s, false), (s, t, true)] {
            if let ValView::Str(sid) = self.decode(a)
                && matches!(self.decode(b), ValView::Neu(Head::Const(n, _), _, _) if n == wk.string_of_list || n == wk.string_mk)
                && let Some(exp) = self.s.str_to_ctor(self.env, lc, ceil, &self.exprs, sid)
            {
                let (x, y) = if flip { (b, exp) } else { (exp, b) };
                return self.def_eq_core(x, y, typed).map(Some);
            }
        }
        Ok(None)
    }

    fn eta_partial(&mut self, t: ValId, s: ValId, typed: bool) -> R<bool> {
        let cand = |tc: &Self, v: ValId| {
            matches!(tc.decode(v), ValView::Neu(Head::Const(c, _), _, l)
                if tc.env.is_partial_eta_cand(tc.local_consts, tc.order_ceiling, c, l))
        };
        if self.deriving || (!cand(self, t) && !cand(self, s)) {
            return Ok(false);
        }
        let (tt, st) = (self.type_of_val(t)?, self.type_of_val(s)?);
        let (ttw, stw) = (self.whnf_val(tt)?, self.whnf_val(st)?);
        let (ValView::Pi(d, _), ValView::Pi(e, _)) = (self.decode(ttw), self.decode(stw)) else {
            return Ok(false);
        };
        if d != e && !self.def_eq_val(d, e, typed)? {
            return Ok(false);
        }
        self.with_depth(|tc| {
            let x = tc.binder_local(d);
            let (a, b) = (tc.apply(t, &[x])?, tc.apply(s, &[x])?);
            tc.def_eq_val(a, b, typed)
        })
    }

    fn unit_valued(&mut self, v: ValId, typed: bool) -> R<bool> {
        let ty = self.type_of_val(v)?;
        let tyw = self.whnf_val(ty)?;
        match self.decode(tyw) {
            ValView::Pi(d, _) if typed => self.with_depth(|tc| {
                let x = tc.binder_local(d);
                let b = tc.apply(v, &[x])?;
                tc.unit_valued(b, typed)
            }),
            ValView::Neu(Head::Const(ind_name, _), _, _) => {
                let Some((_, _, nf, _, _)) = self.struct_eta_check(ind_name, v, None, typed)?
                else {
                    return Ok(false);
                };
                if !typed && nf != 0 {
                    return Ok(false);
                }
                for i in 0..nf {
                    let p = self.mk_proj(ind_name, i, v);
                    let pt = self.type_of_val(p)?;
                    if !(typed && self.is_prop_val(pt)?) && !self.unit_valued(p, typed)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn eval_and_quote(&mut self, e: ExprId, core_only: bool) -> Result<ExprId, KernelError> {
        let r = (|| {
            let v = self.eval(EMPTY_FRAME, ID_LEVEL_SUB, e)?;
            let w = if core_only {
                self.whnf_core_val(v)
            } else {
                self.whnf_val(v)
            }?;
            self.quote_val(w, 0, &mut Vec::new())
        })();
        self.export(r)
    }
    /// Weak-head normalizes `e` and quotes the resulting value back into [`ExprId`].
    pub fn whnf(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        self.eval_and_quote(e, false)
    }
    /// Reduces `e` via iota/projection/zeta without delta unfolding or `Nat` arithmetic.
    pub fn whnf_core(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        self.eval_and_quote(e, true)
    }

    /// Infers and checks the closed type of `root`.
    pub fn infer_type(&mut self, root: ExprId) -> Result<ExprId, KernelError> {
        let r = (|| {
            self.req(
                self.exprs.loose_bvar_range(root) == 0,
                "loose bvar in infer_type",
            )?;
            let ty = self.infer(EMPTY_FRAME, ID_LEVEL_SUB, root, Mode::Check)?;
            self.quote_val(ty, 0, &mut Vec::new())
        })();
        self.export(r)
    }

    /// Checks typed definitional equality between `root_t` and `root_s`.
    pub fn is_def_eq(&mut self, root_t: ExprId, root_s: ExprId) -> Result<bool, KernelError> {
        let r = self.def_eq_roots(root_t, root_s, true);
        self.export(r)
    }

    pub(crate) fn check_def_eq_with_types(
        &mut self,
        a: ExprId,
        b: ExprId,
    ) -> Result<bool, KernelError> {
        let r = (|| {
            let ta = self.infer(EMPTY_FRAME, ID_LEVEL_SUB, a, Mode::Check)?;
            let tb = self.infer(EMPTY_FRAME, ID_LEVEL_SUB, b, Mode::Check)?;
            Ok(self.def_eq_val(ta, tb, true)? && self.def_eq_roots(a, b, true)?)
        })();
        self.export(r)
    }

    fn def_eq_roots(&mut self, a: ExprId, b: ExprId, typed: bool) -> R<bool> {
        if a == b {
            self.counters.def_eq_calls += 1;
            return Ok(true);
        }
        let (vt, vs) = (
            self.eval(EMPTY_FRAME, ID_LEVEL_SUB, a)?,
            self.eval(EMPTY_FRAME, ID_LEVEL_SUB, b)?,
        );
        self.def_eq_val(vt, vs, typed)
    }

    #[inline(never)]
    fn quote_val(&mut self, v: ValId, depth: u32, binds: &mut Vec<(u32, u32)>) -> R<ExprId> {
        guard_stack!(self, |tc| tc.quote_val(v, depth, binds));
        self.tick()?;
        match self.decode(v) {
            ValView::Sort(l) => Ok(self.mk_sort(l)),
            ValView::NatSmall(n) => Ok(self.exprs.intern_nat(NatLit::from_u64(n))),
            ValView::NatBig(ni) => Ok(self.exprs.intern_nat(self.s.bank.nats[ni as usize].clone())),
            ValView::Str(sid) => {
                let s = self.exprs.string(sid).to_owned();
                Ok(self.exprs.intern_str(&s))
            }
            ValView::Pi(dom, clo) => {
                let c_cod = self.memo(v).whnf_core;
                if c_cod != NONE {
                    let dom_e = self.quote_val(dom, depth, binds)?;
                    let body_e = self.quote_val(c_cod, depth + 1, binds)?;
                    Ok(self.exprs.mk_pi(0, BinderInfo::Default, dom_e, body_e))
                } else {
                    self.quote_binder(dom, clo, true, depth, binds)
                }
            }
            ValView::Lam(de, clo) => {
                let dom = self.eval(clo.frame, clo.sub, de)?;
                self.quote_binder(dom, clo, false, depth, binds)
            }
            ValView::Neu(head, st, len) => {
                let mut acc = match head {
                    Head::Const(c, ls) => {
                        let lv = (&self.env.levels, &self.s.level_scratch);
                        self.exprs.mk_const(&lv, c, level_slice(&self.s.subs, ls))
                    }
                    Head::Proj(sname, idx, sv) => {
                        let se = self.quote_val(sv, depth, binds)?;
                        self.exprs.mk_proj(sname, idx, se)
                    }
                    Head::Local(lidx) => {
                        let (uid, _, let_val) = self.s.bank.locals[lidx as usize];
                        if (uid & FVAR_UID_BIT) != 0 {
                            self.exprs.mk_fvar(uid & !FVAR_UID_BIT)
                        } else if let Some((_, lvl)) = binds.iter().rev().find(|p| p.0 == uid) {
                            self.exprs.mk_bvar(depth - 1 - *lvl)
                        } else if let_val != NONE {
                            self.quote_val(let_val, depth, binds)?
                        } else {
                            return self.fail("unbound local in quote");
                        }
                    }
                };
                for a in self.spine(st, len).to_vec() {
                    let ae = self.quote_val(a, depth, binds)?;
                    acc = self.exprs.mk_app(acc, ae);
                }
                Ok(acc)
            }
        }
    }

    fn quote_binder(
        &mut self,
        dom: ValId,
        clo: Clos,
        is_pi: bool,
        depth: u32,
        binds: &mut Vec<(u32, u32)>,
    ) -> R<ExprId> {
        let dom_e = self.quote_val(dom, depth, binds)?;
        let body_e = if !clo.typed && clo.frame == EMPTY_FRAME && clo.sub == ID_LEVEL_SUB {
            clo.body
        } else {
            let uid = self.s.next_local_uid;
            self.s.next_local_uid += 1;
            let x = self.s.mk_local_raw(uid, dom, NONE);
            binds.push((uid, depth));
            let res = self
                .inst_clo(clo, x)
                .and_then(|val| self.quote_val(val, depth + 1, binds));
            binds.pop();
            res?
        };
        Ok(if is_pi {
            self.exprs.mk_pi(0, BinderInfo::Default, dom_e, body_e)
        } else {
            self.exprs.mk_lam(0, BinderInfo::Default, dom_e, body_e)
        })
    }
}
