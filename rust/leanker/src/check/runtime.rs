// SPDX-License-Identifier: BSD-2-Clause

//! Checker runtime operations. Errors and resource limits retain the public checker contract.

pub(crate) use crate::check::state::SavedTcState;
use stria::FlatMap;

use crate::check::session::{
    EXTENDED_STACK_BUDGET, MemQuotaGuard, run_on_extended_stack, stack_addr,
};
use crate::nbe::val::{EMPTY_VENV, FVAR_UID_BIT, NONE, ValId};
use crate::nbe::{
    ID_LEVEL_SUB, LevelSliceId, LevelSubId, apply_level_sub, level_slices_eq, mk_level_sub,
};
use crate::syntax::expr::{ExprBank, ExprEntry, ExprId, FVarId};
use crate::syntax::theory::{ConstantInfo, Environment, KernelError};
use crate::syntax::{LevelBank, LevelId, LevelScratch, NameId};

use crate::check::context::{R, Stop, TypeChecker, WorkerLevels};

impl<'env> TypeChecker<'env> {
    /// Creates a new [`TypeChecker`] session over `env`.
    pub fn new(env: &'env Environment) -> Self {
        Self::from_saved(
            env,
            env.exprs.fork(),
            SavedTcState::new(&env.levels),
            env.len() as u32,
        )
    }

    pub(crate) fn from_saved(
        env: &'env Environment,
        exprs: ExprBank,
        mut saved: SavedTcState,
        _ceil: u32,
    ) -> Self {
        saved.flush_fvars(env);
        let counters = saved.counters;
        let durable_lim = if exprs.has_base() {
            exprs.base_len()
        } else {
            u32::MAX
        };
        let (base_entries, base_masks) = if env.exprs.base_len() == exprs.base_len() {
            env.exprs.base_slices()
        } else {
            (&[][..], &[][..])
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
        (exprs, saved): (ExprBank, SavedTcState),
        (stack_top, ext_stack): (usize, bool),
        (ceil, local_consts, allow_reset): (u32, Option<&'env FlatMap<NameId, ConstantInfo>>, bool),
    ) -> Self {
        let mut tc = Self::from_saved(env, exprs, saved, ceil);
        tc.stack_top = stack_top;
        if ext_stack {
            tc.stack_budget = EXTENDED_STACK_BUDGET;
            (tc.step_rem, tc.step_chunk) = (1024, 1024);
        }
        if allow_reset && local_consts.is_none() {
            tc.prepare_for_decl(ceil);
        } else {
            let non_mono_reset = ceil < tc.s.last_ceiling
                && env
                    .sealed_plans
                    .as_deref()
                    .is_none_or(|p| ceil < p.pin_ceiling || tc.s.last_ceiling < p.pin_ceiling);
            if non_mono_reset {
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

    pub(crate) fn into_parts(mut self) -> (ExprBank, SavedTcState) {
        #[cfg(feature = "tc-stats")]
        self.counters.sync_bank(&self.s.bank_stats);
        self.s.counters = self.counters;
        (self.exprs, self.s)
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
    pub fn arenas_mut(&mut self) -> (&mut ExprBank, WorkerLevels<'_>) {
        (
            &mut self.exprs,
            (&self.env.levels, &mut self.s.level_scratch),
        )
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
    pub(crate) fn mk_sub(&mut self, p: &[NameId], ls: LevelSliceId) -> LevelSubId {
        let lv = (&self.env.levels, &self.s.level_scratch);
        mk_level_sub(&mut self.s.subs, &lv, p, ls)
    }
    pub(crate) fn apply_sub(&mut self, sub: LevelSubId, u: LevelId) -> LevelId {
        let mut lv = (&self.env.levels, &mut self.s.level_scratch);
        apply_level_sub(&mut self.s.subs, &mut lv, sub, u)
    }
    pub(crate) fn levels_eq(&mut self, a: LevelSliceId, b: LevelSliceId) -> bool {
        let (b0, sc) = (&self.env.levels, &mut self.s.level_scratch);
        level_slices_eq(&self.s.subs, b0, sc, a, b)
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn fail<T>(&mut self, msg: impl Into<String>) -> R<T> {
        self.fail_msg = Some(KernelError::new(None, msg));
        self.last_stop = Stop::Err;
        Err(Stop::Err)
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn fail_val(&mut self, msg: &'static str) -> ValId {
        self.fail_msg = Some(KernelError::new(None, msg));
        self.last_stop = Stop::Err;
        NONE
    }

    #[inline(always)]
    pub(crate) fn req(&mut self, cond: bool, msg: &'static str) -> R<()> {
        if cond { Ok(()) } else { self.fail(msg) }
    }
    #[inline(always)]
    pub(crate) fn ok_val(&self, v: ValId) -> R<ValId> {
        (v != NONE).then_some(v).ok_or(self.last_stop)
    }

    pub(crate) fn export<T>(&mut self, r: R<T>) -> Result<T, KernelError> {
        if r.is_err() {
            self.s.tainted = true;
        }
        r.map_err(|_| {
            self.fail_msg
                .take()
                .unwrap_or_else(|| KernelError::new(None, "kernel limit exceeded"))
        })
    }

    pub(crate) fn push_local(&mut self, ty: ExprId, let_val: Option<ExprId>) -> ExprId {
        self.push_local_with_id(ty, let_val).1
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

    pub(crate) fn rearm_step(&mut self) {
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
        let over_q = self
            .s
            .sync_session(self.env, &mut self.exprs, order_ceiling);
        self.counters.overlay_quota_resets += u64::from(over_q);
    }

    pub(crate) fn sync_fuel(&mut self) {
        let used = self.step_chunk.saturating_sub(self.step_rem);
        if self.fuel_rem != u32::MAX {
            self.fuel_rem = self.fuel_rem.saturating_sub(used);
        }
        self.mem_rem = self.mem_rem.saturating_sub(used);
        self.rearm_step();
    }

    pub(crate) fn set_fuel(&mut self, f: Option<u32>) {
        self.sync_fuel();
        self.fuel_rem = f.unwrap_or(u32::MAX);
        self.rearm_step();
    }

    pub(crate) fn get_fuel(&mut self) -> Option<u32> {
        self.sync_fuel();
        (self.fuel_rem != u32::MAX).then_some(self.fuel_rem)
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn step_slow(&mut self, check_stack: bool) -> u8 {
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
    pub(crate) fn step_entry(&mut self) -> u8 {
        if self.step_rem > 1 {
            self.step_rem -= 1;
            0
        } else {
            self.step_slow(true)
        }
    }

    #[inline(always)]
    pub(crate) fn tick(&mut self) -> R<()> {
        if self.step_rem > 1 {
            self.step_rem -= 1;
            Ok(())
        } else if self.step_slow(false) == 0 {
            Ok(())
        } else {
            Err(self.last_stop)
        }
    }

    #[inline(always)]
    pub(crate) fn stack_low(&mut self) -> bool {
        self.stack_top.saturating_sub(stack_addr()) >= self.stack_budget
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn hop_stack<T: Send>(&mut self, f: impl FnOnce(&mut Self) -> R<T> + Send) -> R<T> {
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
    pub(crate) fn hop_val(&mut self, f: impl FnOnce(&mut Self) -> ValId + Send) -> ValId {
        self.hop_stack(|tc| {
            let v = f(tc);
            if v != NONE { Ok(v) } else { Err(tc.last_stop) }
        })
        .unwrap_or(NONE)
    }

    #[inline(always)]
    pub(crate) fn with_depth<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let saved = self.binder_depth;
        let r = f(self);
        self.binder_depth = saved;
        r
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn entry_slow(&self, id: ExprId) -> ExprEntry {
        self.exprs.entry(id)
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn mask_slow(&self, id: ExprId) -> u64 {
        self.exprs.mask(id)
    }

    #[inline(always)]
    pub(crate) fn entry(&self, id: ExprId) -> ExprEntry {
        match self.base_entries.get(id as usize) {
            Some(&e) => e,
            None => self.entry_slow(id),
        }
    }

    #[inline(always)]
    pub(crate) fn mask(&self, id: ExprId) -> u64 {
        match self.base_masks.get(id as usize) {
            Some(&m) => m,
            None => self.mask_slow(id),
        }
    }
    pub(crate) fn binder_local(&mut self, dom: ValId) -> ValId {
        let x = self.s.conv_local(self.binder_depth, dom);
        self.binder_depth += 1;
        x
    }

    pub(crate) fn fvar_val(&mut self, fv: FVarId) -> R<ValId> {
        let Some(idx) = fv.checked_sub(self.s.fvar_base) else {
            return self.fail("undeclared FVar");
        };
        let Some(&(ty_e, let_e, cached)) = self.s.fvar_decls.get(idx as usize) else {
            return self.fail("undeclared FVar");
        };
        if cached != NONE {
            return Ok(cached);
        }
        let ty_v = self.eval(EMPTY_VENV, ID_LEVEL_SUB, ty_e)?;
        let let_v = match let_e {
            Some(le) => self.eval(EMPTY_VENV, ID_LEVEL_SUB, le)?,
            None => NONE,
        };
        let v = self.s.mk_local_raw(FVAR_UID_BIT | fv, ty_v, let_v);
        self.s.fvar_decls[idx as usize].2 = v;
        Ok(v)
    }
}
