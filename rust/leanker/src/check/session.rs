// SPDX-License-Identifier: BSD-2-Clause

//! Scoped and worker sessions own checker reuse, resource quotas, and stack lifetimes.

use stria::FlatMap;

use crate::expr::{ExprArena, ExprId, FVarId};
use crate::syntax::{LevelBank, LevelId, NameId, merge_level_scratch};

use crate::check::state::SavedTcState;
use crate::syntax::theory::{ConstantInfo, Environment, KernelError};

/// Persistent local-context [`crate::check::checker::TypeChecker`] session preserving caches across binder scopes.
pub struct ScopedTcSession<'env> {
    /// Underlying persistent kernel [`crate::check::checker::TypeChecker`].
    pub tc: crate::check::checker::TypeChecker<'env>,
    pub(crate) scope_fvars: Vec<FVarId>,
    pub(crate) scope_fvar_exprs: Vec<ExprId>,
}

impl<'env> ScopedTcSession<'env> {
    /// Creates a new [`ScopedTcSession`] over `env`.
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
        exprs: ExprArena,
        saved: SavedTcState,
        persist_ceiling: u32,
    ) -> Self {
        Self {
            tc: crate::check::checker::TypeChecker::from_saved(env, exprs, saved, persist_ceiling),
            scope_fvars: Vec::new(),
            scope_fvar_exprs: Vec::new(),
        }
    }

    pub(crate) fn into_parts(self) -> (ExprArena, SavedTcState) {
        self.tc.into_parts()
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
pub(crate) const GLOBAL_HARD_CAP_BYTES: usize = 4 * 1024 * 1024 * 1024;
pub(crate) static ACTIVE_OVERLAY_BYTES: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[inline(never)]
pub(crate) fn stack_addr() -> usize {
    let x = 0usize;
    core::ptr::from_ref(core::hint::black_box(&x)).addr()
}

pub(crate) struct MemQuotaGuard(pub(crate) usize);

impl MemQuotaGuard {
    #[inline(always)]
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
    let mut serr = None;
    let res = std::thread::scope(|sc| {
        match std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(sc, || f(stack_addr()))
        {
            Ok(h) => h.join().map_err(|_| ()),
            Err(e) => {
                serr = Some(format!("stack extension failed: {e}"));
                Err(())
            }
        }
    });
    res.map_err(|()| serr)
}

/// Lifetime-free parallel worker state owning a forked expression overlay and value caches.
pub struct WorkerTcSession {
    pub(crate) exprs: ExprArena,
    pub(crate) saved: Option<SavedTcState>,
    pub(crate) stack_top: usize,
    pub(crate) ext_stack: bool,
}

impl WorkerTcSession {
    /// Creates a worker session from a sealed [`Environment`].
    pub fn new(env: &Environment) -> Self {
        Self {
            exprs: env.exprs.fork(),
            saved: Some(SavedTcState::new(&env.levels)),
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
        f: impl FnOnce(&mut crate::check::checker::TypeChecker<'a>) -> T,
    ) -> T {
        if self.stack_top == 0 {
            self.stack_top = stack_addr();
        }
        let exprs = std::mem::replace(&mut self.exprs, ExprArena::empty_placeholder());
        let mut tc = crate::check::checker::TypeChecker::enter_worker(
            env,
            (exprs, self.saved.take().expect("saved")),
            (self.stack_top, self.ext_stack),
            (order_ceiling, local_consts, allow_quota_reset),
        );
        let res = f(&mut tc);
        let s;
        (self.exprs, s) = tc.into_parts();
        self.saved = Some(s);
        res
    }

    pub(crate) fn take_exprs_and_merge_levels(&mut self, dst_levels: &mut LevelBank) -> ExprArena {
        if let Some(ref mut s) = self.saved {
            merge_level_scratch(dst_levels, &mut s.level_scratch);
        }
        std::mem::replace(&mut self.exprs, ExprArena::empty_placeholder())
    }

    pub(crate) fn finish_inductive_block(&mut self) {
        if let Some(s) = &mut self.saved {
            s.finish_local_consts();
        }
    }
}
