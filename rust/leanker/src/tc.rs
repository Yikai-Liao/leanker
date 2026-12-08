// SPDX-License-Identifier: BSD-2-Clause

//! Single-representation Lean 4 kernel typechecker (`infer_type`, `whnf`, `whnf_core`,
//! `is_def_eq_typed`, `is_def_eq_raw`) operating directly over 16-byte hash-consed
//! [`ExprId`] nodes and explicit `BVar`-closed [`ExprKind::Subst`] closures.
//!
//! All traversals execute on explicit heap frame stacks with zero unbounded OS recursion.

use dct8::BankSlice;
use stria::{FlatMap, FlatSet};

use crate::env::{DeclKind, Environment, KernelError, QuotKind, Reducibility, Safety};
use crate::expr::{
    ActiveEnv, ActiveEnvBank, BinderInfo, EMPTY_ENV, EnvId, ExprArena, ExprId, ExprKind, FVarId,
};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::NatLit;

const MAX_SPEC_DEPTH: u32 = 6;
const MAX_CROSS_DEPTH: u32 = 512;
const WORKER_QUOTA_BYTES: usize = 16 * 1024 * 1024;
const NAT_LAZY_DELTA_BUDGET: u32 = 16;
const MAX_NAT_EVAL_VISITS: usize = 65_536;

enum InferFrame {
    Eval(ExprId),
    StoreCache {
        e: ExprId,
        prev_dep: u32,
        is_closed: bool,
    },
    RedexStep {
        doms: Vec<ExprId>,
        lam_body: ExprId,
        args: Vec<ExprId>,
        idx: usize,
        peel: usize,
        opaque_env: ActiveEnv,
        applied_env: ActiveEnv,
        fv_ids: Vec<FVarId>,
    },
    RedexAfterDom {
        raw_dom: ExprId,
        doms: Vec<ExprId>,
        lam_body: ExprId,
        args: Vec<ExprId>,
        idx: usize,
        peel: usize,
        opaque_env: ActiveEnv,
        applied_env: ActiveEnv,
        fv_ids: Vec<FVarId>,
    },
    RedexAfterArg {
        raw_dom: ExprId,
        doms: Vec<ExprId>,
        lam_body: ExprId,
        args: Vec<ExprId>,
        idx: usize,
        peel: usize,
        opaque_env: ActiveEnv,
        applied_env: ActiveEnv,
        fv_ids: Vec<FVarId>,
    },
    RedexFinishBody {
        args: Vec<ExprId>,
        peel: usize,
        fv_ids: Vec<FVarId>,
    },
    AppAfterHead {
        args: Vec<ExprId>,
        idx: usize,
    },
    AppAfterArg {
        args: Vec<ExprId>,
        idx: usize,
        f_ty: ExprId,
    },
    LamOpen {
        rem: Vec<ExprId>,
        body: ExprId,
        cur_env: ActiveEnv,
        doms: Vec<ExprId>,
        fv_ids: Vec<FVarId>,
    },
    LamAfterDom {
        dom_sub: ExprId,
        rem: Vec<ExprId>,
        body: ExprId,
        cur_env: ActiveEnv,
        doms: Vec<ExprId>,
        fv_ids: Vec<FVarId>,
    },
    LamFinish {
        doms: Vec<ExprId>,
        fv_ids: Vec<FVarId>,
    },
    PiOpen {
        rem: Vec<ExprId>,
        body: ExprId,
        cur_env: ActiveEnv,
        sorts: Vec<LevelId>,
    },
    PiAfterDom {
        dom_sub: ExprId,
        rem: Vec<ExprId>,
        body: ExprId,
        cur_env: ActiveEnv,
        sorts: Vec<LevelId>,
    },
    PiFinish {
        sorts: Vec<LevelId>,
    },
    LetOpen {
        rem: Vec<(ExprId, ExprId)>,
        body: ExprId,
        cur_env: ActiveEnv,
        let_fvs: Vec<FVarId>,
        let_vals: Vec<ExprId>,
    },
    LetAfterTy {
        ty_sub: ExprId,
        val_sub: ExprId,
        rem: Vec<(ExprId, ExprId)>,
        body: ExprId,
        cur_env: ActiveEnv,
        let_fvs: Vec<FVarId>,
        let_vals: Vec<ExprId>,
    },
    LetAfterVal {
        ty_sub: ExprId,
        val_sub: ExprId,
        rem: Vec<(ExprId, ExprId)>,
        body: ExprId,
        cur_env: ActiveEnv,
        let_fvs: Vec<FVarId>,
        let_vals: Vec<ExprId>,
    },
    LetFinish {
        let_fvs: Vec<FVarId>,
        let_vals: Vec<ExprId>,
    },
    ProjAfterStruct {
        struct_name: NameId,
        idx: u32,
        s_expr: ExprId,
    },
}

enum WhnfCont {
    Memo {
        src: ExprId,
        ad: bool,
        prev_dep: u32,
    },
    ApplyArgs {
        saved_stack: Vec<ExprId>,
        ad: bool,
    },
    Proj {
        struct_name: NameId,
        idx: u32,
        orig_s: ExprId,
        saved_stack: Vec<ExprId>,
        ad: bool,
    },
    RecMajor {
        cname: NameId,
        sl: BankSlice<LevelId>,
        rec_args: Vec<ExprId>,
        saved_stack: Vec<ExprId>,
        outer_ad: bool,
    },
    QuotMajor {
        cname: NameId,
        sl: BankSlice<LevelId>,
        quot_args: Vec<ExprId>,
        saved_stack: Vec<ExprId>,
        outer_ad: bool,
    },
    NatUnary {
        cname: NameId,
        orig_a0: ExprId,
        saved_stack: Vec<ExprId>,
        ad: bool,
    },
    NatBinLhs {
        cname: NameId,
        orig_a0: ExprId,
        orig_a1: ExprId,
        saved_stack: Vec<ExprId>,
        ad: bool,
    },
    NatBinRhs {
        cname: NameId,
        lhs: NatLit,
        orig_a0: ExprId,
        orig_a1: ExprId,
        saved_stack: Vec<ExprId>,
        ad: bool,
    },
}

#[derive(Clone, Copy, Debug)]
struct LocalDecl {
    ty: ExprId,
    let_val: Option<ExprId>,
}

/// Per-worker typechecking session over unified 16-byte [`ExprId`] nodes.
pub struct TypeChecker<'env> {
    /// Read-only global environment.
    pub env: &'env Environment,
    /// Worker-local expression arena (O(1) forked overlay over sealed `env.exprs`).
    pub exprs: ExprArena,
    /// Worker-local level arena.
    pub levels: LevelArena,
    active_bank: ActiveEnvBank,
    whnf_bank: ActiveEnvBank,
    locals: Vec<LocalDecl>,
    order_ceiling: u32,
    max_dep_order: u32,
    closed_infer: FlatMap<ExprId, (ExprId, u32)>,
    open_infer: FlatMap<ExprId, ExprId>,
    fast_closed_ty: FlatMap<ExprId, (ExprId, u32)>,
    fast_open_ty: FlatMap<ExprId, ExprId>,
    closed_whnf_core: FlatMap<ExprId, (ExprId, u32)>,
    open_whnf_core: FlatMap<ExprId, ExprId>,
    closed_whnf: FlatMap<ExprId, (ExprId, u32)>,
    open_whnf: FlatMap<ExprId, ExprId>,
    closed_is_prop: FlatMap<ExprId, (bool, u32)>,
    open_is_prop: FlatMap<ExprId, bool>,
    closed_nat_eval: FlatMap<ExprId, (Option<NatLit>, u32)>,
    nat_bin_prefix_cache: FlatMap<ExprId, (Option<NameId>, u32)>,
    nat_sentinel_ty: Option<ExprId>,
    const_unfold_cache: FlatMap<(NameId, u32, u32), ExprId>,
    const_ty_cache: FlatMap<(NameId, u32, u32), ExprId>,
    rec_rhs_cache: FlatMap<(ExprId, [LevelId; 3]), ExprId>,
    closed_raw_equiv: FlatMap<(ExprId, ExprId), u32>,
    open_raw_equiv: FlatSet<(ExprId, ExprId)>,
    closed_typed_equiv: FlatMap<(ExprId, ExprId), u32>,
    open_typed_equiv: FlatSet<(ExprId, ExprId)>,
    closed_inequiv: FlatMap<(ExprId, ExprId), u32>,
    open_inequiv: FlatSet<(ExprId, ExprId)>,
    probe_fail_cache: FlatSet<(ExprId, ExprId)>,
    arg_mask_cache: FlatMap<(NameId, u32), Vec<bool>>,
    spec_fuel: Option<u32>,
    spec_exhausted: bool,
    spec_depth: u32,
    cross_depth: u32,
    in_nat_eval: bool,
}

impl<'env> TypeChecker<'env> {
    /// Creates a new [`TypeChecker`] session over `env` (O(1) zero-copy fork when sealed).
    #[inline]
    pub fn new(env: &'env Environment) -> Self {
        Self::with_arenas(env, env.exprs.fork(), env.levels.fork())
    }

    /// Creates a [`TypeChecker`] taking ownership of explicit `(exprs, levels)` arenas.
    pub fn with_arenas(env: &'env Environment, exprs: ExprArena, levels: LevelArena) -> Self {
        Self {
            env,
            exprs,
            levels,
            active_bank: ActiveEnvBank::new(),
            whnf_bank: ActiveEnvBank::new(),
            locals: Vec::new(),
            order_ceiling: u32::MAX,
            max_dep_order: 0,
            closed_infer: FlatMap::with_capacity(512),
            open_infer: FlatMap::with_capacity(256),
            fast_closed_ty: FlatMap::with_capacity(256),
            fast_open_ty: FlatMap::with_capacity(128),
            closed_whnf_core: FlatMap::with_capacity(512),
            open_whnf_core: FlatMap::with_capacity(256),
            closed_whnf: FlatMap::with_capacity(512),
            open_whnf: FlatMap::with_capacity(256),
            closed_is_prop: FlatMap::with_capacity(256),
            open_is_prop: FlatMap::with_capacity(128),
            closed_nat_eval: FlatMap::with_capacity(128),
            nat_bin_prefix_cache: FlatMap::with_capacity(32),
            nat_sentinel_ty: None,
            const_unfold_cache: FlatMap::with_capacity(256),
            const_ty_cache: FlatMap::with_capacity(256),
            rec_rhs_cache: FlatMap::with_capacity(64),
            closed_raw_equiv: FlatMap::with_capacity(512),
            open_raw_equiv: FlatSet::with_capacity(256),
            closed_typed_equiv: FlatMap::with_capacity(512),
            open_typed_equiv: FlatSet::with_capacity(256),
            closed_inequiv: FlatMap::with_capacity(512),
            open_inequiv: FlatSet::with_capacity(256),
            probe_fail_cache: FlatSet::with_capacity(256),
            arg_mask_cache: FlatMap::with_capacity(64),
            spec_fuel: None,
            spec_exhausted: false,
            spec_depth: 0,
            cross_depth: 0,
            in_nat_eval: false,
        }
    }

    #[inline]
    pub(crate) fn into_arenas(self) -> (ExprArena, LevelArena) {
        (self.exprs, self.levels)
    }

    /// Pushes a syntactic local variable (`FVar`) and returns its `ExprId`.
    #[inline]
    pub(crate) fn push_local(&mut self, ty: ExprId, let_val: Option<ExprId>) -> ExprId {
        self.push_local_with_id(ty, let_val).1
    }

    #[inline]
    fn push_local_with_id(&mut self, ty: ExprId, let_val: Option<ExprId>) -> (FVarId, ExprId) {
        let fv = self.locals.len() as FVarId;
        self.locals.push(LocalDecl { ty, let_val });
        (fv, self.exprs.mk_fvar(fv))
    }

    #[inline(always)]
    fn local_decl(&self, fvar: FVarId) -> LocalDecl {
        if let Some(&decl) = self.locals.get(fvar as usize) {
            decl
        } else {
            LocalDecl {
                ty: self.nat_sentinel_ty.expect("sentinel fvar"),
                let_val: None,
            }
        }
    }

    #[inline(always)]
    fn visible_const(&mut self, cname: NameId) -> Option<&'env crate::env::ConstantInfo> {
        let info = self.env.get_visible(cname, self.order_ceiling)?;
        self.max_dep_order = self.max_dep_order.max(info.order_id.saturating_add(1));
        Some(info)
    }

    /// Prepares the persistent worker session for verifying a declaration at `order_ceiling`,
    /// performing an atomic `32 MiB` quota epoch reset when the local overlay fills.
    pub fn prepare_for_decl(&mut self, order_ceiling: u32) {
        self.order_ceiling = order_ceiling;
        self.max_dep_order = 0;
        self.spec_fuel = None;
        self.spec_exhausted = false;
        self.spec_depth = 0;
        self.cross_depth = 0;
        self.in_nat_eval = false;
        self.locals.clear();
        self.active_bank.clear();
        self.whnf_bank.clear();
        self.open_infer.clear();
        self.fast_open_ty.clear();
        self.open_whnf_core.clear();
        self.open_whnf.clear();
        self.open_is_prop.clear();
        self.open_raw_equiv.clear();
        self.open_typed_equiv.clear();
        self.open_inequiv.clear();
        self.probe_fail_cache.clear();
        if self.exprs.overlay_bytes() >= WORKER_QUOTA_BYTES {
            self.exprs.reset_worker_overlay();
            self.levels = self.env.levels.fork();
            self.closed_infer.clear();
            self.fast_closed_ty.clear();
            self.closed_whnf_core.clear();
            self.closed_whnf.clear();
            self.closed_is_prop.clear();
            self.closed_nat_eval.clear();
            self.nat_bin_prefix_cache.clear();
            self.nat_sentinel_ty = None;
            self.const_unfold_cache.clear();
            self.const_ty_cache.clear();
            self.rec_rhs_cache.clear();
            self.closed_raw_equiv.clear();
            self.closed_typed_equiv.clear();
            self.closed_inequiv.clear();
        }
    }

    /// Resets per-declaration open state with unrestricted visibility (`u32::MAX`).
    #[inline]
    pub fn reset_for_next_decl(&mut self) {
        self.prepare_for_decl(u32::MAX);
    }

    /// Verifies a declaration signature and body using typed definitional equality.
    pub fn check_decl_body(
        &mut self,
        ty: ExprId,
        value: ExprId,
        require_prop_ty: bool,
    ) -> Result<(), KernelError> {
        let ty_sort = self.ensure_type_sort(ty)?;
        if require_prop_ty && !self.levels.is_zero(ty_sort) {
            return Err(KernelError::new(
                None,
                "theorem proposition type must inhabit Prop (Sort 0)",
            ));
        }
        let val_ty = self.infer_type(value)?;
        if !self.is_def_eq_typed(val_ty, ty)? {
            return Err(KernelError::new(
                None,
                "definition/theorem body type does not match declared signature",
            ));
        }
        Ok(())
    }

    /// Infers `ty_e` has type `Sort(u)` and returns `u`.
    pub fn ensure_type_sort(&mut self, ty_e: ExprId) -> Result<LevelId, KernelError> {
        let ty_of_ty = self.infer_type(ty_e)?;
        self.ensure_sort_of_ty(ty_of_ty)
    }

    #[inline]
    fn ensure_sort_of_ty(&mut self, ty_of_ty: ExprId) -> Result<LevelId, KernelError> {
        let w = self.whnf(ty_of_ty)?;
        match self.exprs.kind(w) {
            ExprKind::Sort(u) => Ok(u),
            _ => Err(KernelError::new(None, "type expected (Sort)")),
        }
    }

    fn is_prop_type(&mut self, ty: ExprId) -> Result<bool, KernelError> {
        let is_closed = !self.exprs.has_fvar(ty);
        if is_closed {
            if let Some(&(ans, dep)) = self.closed_is_prop.get(&ty)
                && dep <= self.order_ceiling
            {
                self.max_dep_order = self.max_dep_order.max(dep);
                return Ok(ans);
            }
        } else if let Some(&ans) = self.open_is_prop.get(&ty) {
            return Ok(ans);
        }
        let prev = self.max_dep_order;
        self.max_dep_order = 0;
        let res = (|| -> Result<bool, KernelError> {
            let ty_of_ty = self.infer_type_fast(ty)?;
            let w = self.whnf(ty_of_ty)?;
            Ok(matches!(self.exprs.kind(w), ExprKind::Sort(u) if self.levels.is_zero(u)))
        })();
        let used = self.max_dep_order;
        self.max_dep_order = prev.max(used);
        let ans = res?;
        if is_closed {
            self.closed_is_prop.insert(ty, (ans, used));
        } else {
            self.open_is_prop.insert(ty, ans);
        }
        Ok(ans)
    }

    #[inline]
    fn is_whnf_terminal(&self, e: ExprId) -> bool {
        matches!(self.exprs.kind(e), ExprKind::Sort(_) | ExprKind::NatVal(_))
            || self.exprs.is_lam(e)
            || self.exprs.is_pi(e)
    }

    #[inline]
    fn lookup_whnf_cache(&mut self, e: ExprId, allow_delta: bool) -> Option<ExprId> {
        if !self.exprs.has_fvar(e) {
            let map = if allow_delta {
                &self.closed_whnf
            } else {
                &self.closed_whnf_core
            };
            if let Some(&(w, dep)) = map.get(&e)
                && dep <= self.order_ceiling
            {
                self.max_dep_order = self.max_dep_order.max(dep);
                return Some(w);
            }
            None
        } else {
            let map = if allow_delta {
                &self.open_whnf
            } else {
                &self.open_whnf_core
            };
            map.get(&e).copied()
        }
    }

    #[inline]
    fn store_whnf_cache(&mut self, src: ExprId, res: ExprId, allow_delta: bool, used_dep: u32) {
        if !self.exprs.has_fvar(src) && !self.exprs.has_fvar(res) {
            let map = if allow_delta {
                &mut self.closed_whnf
            } else {
                &mut self.closed_whnf_core
            };
            map.insert(src, (res, used_dep));
        } else {
            let map = if allow_delta {
                &mut self.open_whnf
            } else {
                &mut self.open_whnf_core
            };
            if map.len() >= 262_144 {
                map.clear();
            }
            map.insert(src, res);
        }
    }

    /// Full Weak-Head Normal Form (`whnf_core` + $\delta$-unfolding of definitions).
    #[inline]
    pub fn whnf(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        self.whnf_run(e, true)
    }

    /// Core WHNF without unfolding regular/abbrev global definitions.
    #[inline]
    pub fn whnf_core(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        self.whnf_run(e, false)
    }

    fn whnf_run(&mut self, root: ExprId, allow_delta: bool) -> Result<ExprId, KernelError> {
        debug_assert_eq!(self.exprs.loose_bvar_range(root), 0);
        if self.is_whnf_terminal(root) {
            return Ok(root);
        }
        if let Some(w) = self.lookup_whnf_cache(root, allow_delta) {
            return Ok(w);
        }
        if self.cross_depth >= MAX_CROSS_DEPTH {
            if self.spec_fuel.is_some() {
                self.spec_exhausted = true;
                return Err(KernelError::new(None, "__spec_budget__"));
            }
            return Err(KernelError::new(
                None,
                "maximum kernel reduction nesting depth exceeded",
            ));
        }
        let prev_dep = self.max_dep_order;
        self.max_dep_order = 0;
        self.cross_depth += 1;
        let res = self.whnf_loop(root, Vec::new(), allow_delta);
        self.cross_depth -= 1;
        let used_dep = self.max_dep_order;
        self.max_dep_order = prev_dep.max(used_dep);
        let w = res?;
        self.store_whnf_cache(root, w, allow_delta, used_dep);
        Ok(w)
    }

    #[inline]
    fn rebuild_stuck_stack(&mut self, mut head: ExprId, stack: &mut Vec<ExprId>) -> ExprId {
        while let Some(arg) = stack.pop() {
            head = self.exprs.mk_app(head, arg);
        }
        head
    }

    #[inline]
    fn tick_spec_fuel(&mut self) -> Result<(), KernelError> {
        if let Some(ref mut fuel) = self.spec_fuel {
            if *fuel == 0 {
                self.spec_exhausted = true;
                return Err(KernelError::new(None, "__spec_budget__"));
            }
            *fuel -= 1;
        }
        Ok(())
    }

    fn peel_interleaved_chain(
        &mut self,
        mut cur_body: ExprId,
        base_expr: ExprId,
        base_env: EnvId,
        init_args: &[ExprId],
    ) -> Result<ExprId, KernelError> {
        let has_chain = match self.exprs.kind(cur_body) {
            ExprKind::Let(_, _, _, _) => true,
            ExprKind::App(rf, _) => matches!(self.exprs.kind(rf), ExprKind::Lam(_, _, _, _)),
            _ => false,
        };
        if !has_chain {
            return Ok(self
                .exprs
                .mk_subst_peeled(cur_body, base_expr, base_env, init_args));
        }
        let mut act = ActiveEnv::from_subst(base_expr, base_env, 0);
        for &a in init_args {
            act = self.whnf_bank.push(act, a);
        }
        loop {
            match self.exprs.kind(cur_body) {
                ExprKind::Let(_, _, rv, nb) => {
                    let v_sub = self.exprs.mk_subst_active(rv, act, &self.whnf_bank);
                    act = self.whnf_bank.push(act, v_sub);
                    cur_body = nb;
                }
                ExprKind::App(rf, ra) => {
                    if let ExprKind::Lam(_, _, _, nb) = self.exprs.kind(rf) {
                        self.tick_spec_fuel()?;
                        let a_sub = self.exprs.mk_subst_active(ra, act, &self.whnf_bank);
                        act = self.whnf_bank.push(act, a_sub);
                        cur_body = nb;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        Ok(self.exprs.mk_subst_active(cur_body, act, &self.whnf_bank))
    }

    fn whnf_loop(
        &mut self,
        mut focus: ExprId,
        mut stack: Vec<ExprId>,
        mut cur_ad: bool,
    ) -> Result<ExprId, KernelError> {
        let mut conts: Vec<WhnfCont> = Vec::new();
        let mut peel_buf: Vec<ExprId> = Vec::new();

        'eval: loop {
            self.tick_spec_fuel()?;
            let mut finished: ExprId = if stack.is_empty()
                && !self.is_whnf_terminal(focus)
                && let Some(cached) = self.lookup_whnf_cache(focus, cur_ad)
            {
                cached
            } else {
                match self.exprs.kind(focus) {
                    ExprKind::BVar(_) => {
                        return Err(KernelError::new(None, "loose BVar in whnf"));
                    }
                    ExprKind::FVar(fv) => {
                        if let Some(let_v) = self.local_decl(fv).let_val {
                            focus = let_v;
                            continue;
                        }
                        self.rebuild_stuck_stack(focus, &mut stack)
                    }
                    ExprKind::Sort(_)
                    | ExprKind::NatVal(_)
                    | ExprKind::StrVal(_)
                    | ExprKind::Pi(_, _, _, _) => self.rebuild_stuck_stack(focus, &mut stack),
                    ExprKind::Lam(_, _, _, mut cur_body) => {
                        if stack.is_empty() {
                            focus
                        } else {
                            self.tick_spec_fuel()?;
                            peel_buf.clear();
                            peel_buf.push(stack.pop().expect("lam arg"));
                            while !stack.is_empty() {
                                if let ExprKind::Lam(_, _, _, nb) = self.exprs.kind(cur_body) {
                                    peel_buf.push(stack.pop().expect("lam arg"));
                                    cur_body = nb;
                                } else {
                                    break;
                                }
                            }
                            focus =
                                self.peel_interleaved_chain(cur_body, focus, EMPTY_ENV, &peel_buf)?;
                            continue;
                        }
                    }
                    ExprKind::Let(_, _, val, body) => {
                        focus = self.peel_interleaved_chain(body, focus, EMPTY_ENV, &[val])?;
                        continue;
                    }
                    ExprKind::App(_, _) => {
                        let started_open = self.exprs.has_fvar(focus);
                        let mut memo_closed_prefix = false;
                        while let ExprKind::App(f, a) = self.exprs.kind(focus) {
                            stack.push(a);
                            focus = f;
                            if !self.exprs.has_fvar(focus)
                                && matches!(self.exprs.kind(focus), ExprKind::App(_, _))
                            {
                                if let Some(pw) = self.lookup_whnf_cache(focus, cur_ad) {
                                    focus = pw;
                                    break;
                                }
                                if started_open {
                                    memo_closed_prefix = true;
                                    break;
                                }
                            }
                        }
                        if memo_closed_prefix {
                            let saved = std::mem::take(&mut stack);
                            conts.push(WhnfCont::ApplyArgs {
                                saved_stack: saved,
                                ad: cur_ad,
                            });
                            let pd = self.max_dep_order;
                            self.max_dep_order = 0;
                            conts.push(WhnfCont::Memo {
                                src: focus,
                                ad: cur_ad,
                                prev_dep: pd,
                            });
                        }
                        continue;
                    }
                    ExprKind::Proj(struct_name, idx, s_expr) => {
                        let saved = std::mem::take(&mut stack);
                        conts.push(WhnfCont::Proj {
                            struct_name,
                            idx,
                            orig_s: s_expr,
                            saved_stack: saved,
                            ad: cur_ad,
                        });
                        if !self.is_whnf_terminal(s_expr) {
                            let pd = self.max_dep_order;
                            self.max_dep_order = 0;
                            conts.push(WhnfCont::Memo {
                                src: s_expr,
                                ad: true,
                                prev_dep: pd,
                            });
                        }
                        focus = s_expr;
                        cur_ad = true;
                        continue;
                    }
                    ExprKind::Subst(inner, env_id) => match self.exprs.kind(inner) {
                        ExprKind::Lam(_, _, _, mut cur_body) => {
                            if stack.is_empty() {
                                focus
                            } else {
                                self.tick_spec_fuel()?;
                                peel_buf.clear();
                                peel_buf.push(stack.pop().expect("subst lam arg"));
                                while !stack.is_empty() {
                                    if let ExprKind::Lam(_, _, _, nb) = self.exprs.kind(cur_body) {
                                        peel_buf.push(stack.pop().expect("subst lam arg"));
                                        cur_body = nb;
                                    } else {
                                        break;
                                    }
                                }
                                focus = self
                                    .peel_interleaved_chain(cur_body, inner, env_id, &peel_buf)?;
                                continue;
                            }
                        }
                        ExprKind::Pi(_, _, _, _) => self.rebuild_stuck_stack(focus, &mut stack),
                        ExprKind::App(_, _) => {
                            let mut cur = inner;
                            while let ExprKind::App(rf, ra) = self.exprs.kind(cur) {
                                let a_sub = self.exprs.mk_subst_sub(ra, inner, env_id);
                                stack.push(a_sub);
                                cur = rf;
                            }
                            focus = self.exprs.mk_subst_sub(cur, inner, env_id);
                            continue;
                        }
                        ExprKind::Let(_, _, raw_v, raw_b) => {
                            let v_sub = self.exprs.mk_subst_sub(raw_v, inner, env_id);
                            focus = self.peel_interleaved_chain(raw_b, inner, env_id, &[v_sub])?;
                            continue;
                        }
                        ExprKind::Proj(struct_name, idx, raw_s) => {
                            let s_sub = self.exprs.mk_subst_sub(raw_s, inner, env_id);
                            let saved = std::mem::take(&mut stack);
                            conts.push(WhnfCont::Proj {
                                struct_name,
                                idx,
                                orig_s: s_sub,
                                saved_stack: saved,
                                ad: cur_ad,
                            });
                            if !self.is_whnf_terminal(s_sub) {
                                let pd = self.max_dep_order;
                                self.max_dep_order = 0;
                                conts.push(WhnfCont::Memo {
                                    src: s_sub,
                                    ad: true,
                                    prev_dep: pd,
                                });
                            }
                            focus = s_sub;
                            cur_ad = true;
                            continue;
                        }
                        _ => inner,
                    },
                    ExprKind::Const(cname, sl) => {
                        if let Some((next_f, next_ad)) = self
                            .dispatch_const_whnf(focus, cname, sl, cur_ad, &mut stack, &mut conts)?
                        {
                            focus = next_f;
                            cur_ad = next_ad;
                            continue;
                        }
                        self.rebuild_stuck_stack(focus, &mut stack)
                    }
                }
            };

            'ret: loop {
                let Some(frame) = conts.pop() else {
                    return Ok(finished);
                };
                match frame {
                    WhnfCont::Memo { src, ad, prev_dep } => {
                        let used = self.max_dep_order;
                        self.max_dep_order = prev_dep.max(used);
                        self.store_whnf_cache(src, finished, ad, used);
                    }
                    WhnfCont::ApplyArgs { saved_stack, ad } => {
                        stack = saved_stack;
                        focus = finished;
                        cur_ad = ad;
                        continue 'eval;
                    }
                    WhnfCont::Proj {
                        struct_name,
                        idx,
                        orig_s,
                        mut saved_stack,
                        ad,
                    } => {
                        if let ExprKind::StrVal(sid) = self.exprs.kind(finished)
                            && let Some(expanded) = self.expand_str_lit_raw(sid)
                        {
                            conts.push(WhnfCont::Proj {
                                struct_name,
                                idx,
                                orig_s,
                                saved_stack,
                                ad,
                            });
                            focus = expanded;
                            cur_ad = true;
                            continue 'eval;
                        }
                        cur_ad = ad;
                        if let Some(field_e) = self.try_project_whnf(struct_name, idx, finished) {
                            stack = saved_stack;
                            focus = field_e;
                            continue 'eval;
                        } else {
                            let base_s = if ad { finished } else { orig_s };
                            let stuck_p = self.exprs.mk_proj(struct_name, idx, base_s);
                            finished = self.rebuild_stuck_stack(stuck_p, &mut saved_stack);
                            continue 'ret;
                        }
                    }
                    WhnfCont::RecMajor {
                        cname,
                        sl,
                        rec_args,
                        mut saved_stack,
                        outer_ad,
                    } => {
                        if let ExprKind::StrVal(sid) = self.exprs.kind(finished)
                            && let Some(expanded) = self.expand_str_lit_raw(sid)
                        {
                            conts.push(WhnfCont::RecMajor {
                                cname,
                                sl,
                                rec_args,
                                saved_stack,
                                outer_ad,
                            });
                            focus = expanded;
                            cur_ad = true;
                            continue 'eval;
                        }
                        cur_ad = outer_ad;
                        if let Some((rhs_expr, next_args)) =
                            self.try_reduce_recursor(cname, sl, &rec_args, finished)?
                        {
                            self.tick_spec_fuel()?;
                            stack = saved_stack;
                            for &a in next_args.iter().rev() {
                                stack.push(a);
                            }
                            focus = rhs_expr;
                            continue 'eval;
                        } else {
                            let us: Vec<LevelId> = self.exprs.level_slice(sl).to_vec();
                            let c_head = self.exprs.mk_const(&self.levels, cname, &us);
                            let stuck = self.exprs.mk_app_many(c_head, &rec_args);
                            finished = self.rebuild_stuck_stack(stuck, &mut saved_stack);
                            continue 'ret;
                        }
                    }
                    WhnfCont::QuotMajor {
                        cname,
                        sl,
                        quot_args,
                        mut saved_stack,
                        outer_ad,
                    } => {
                        cur_ad = outer_ad;
                        let mut m_args = Vec::new();
                        let m_head = self.exprs.unfold_apps(finished, &mut m_args);
                        if let ExprKind::Const(m_cn, _) = self.exprs.kind(m_head)
                            && m_cn == self.env.wk.quot_mk
                            && m_args.len() == 3
                        {
                            stack = saved_stack;
                            stack.push(m_args[2]);
                            focus = quot_args[3];
                            continue 'eval;
                        } else {
                            let us: Vec<LevelId> = self.exprs.level_slice(sl).to_vec();
                            let c_head = self.exprs.mk_const(&self.levels, cname, &us);
                            let stuck = self.exprs.mk_app_many(c_head, &quot_args);
                            finished = self.rebuild_stuck_stack(stuck, &mut saved_stack);
                            continue 'ret;
                        }
                    }
                    WhnfCont::NatUnary {
                        cname,
                        orig_a0,
                        mut saved_stack,
                        ad,
                    } => {
                        cur_ad = ad;
                        if let Some(n) = self.extract_concrete_nat(finished) {
                            let nv = self.exprs.intern_nat(n.succ());
                            stack = saved_stack;
                            focus = nv;
                            continue 'eval;
                        } else {
                            let c_head = self.exprs.mk_const(&self.levels, cname, &[]);
                            let stuck = self.exprs.mk_app(c_head, orig_a0);
                            finished = self.rebuild_stuck_stack(stuck, &mut saved_stack);
                            continue 'ret;
                        }
                    }
                    WhnfCont::NatBinLhs {
                        cname,
                        orig_a0,
                        orig_a1,
                        mut saved_stack,
                        ad,
                    } => {
                        cur_ad = ad;
                        if let Some(lhs) = self.extract_concrete_nat(finished) {
                            conts.push(WhnfCont::NatBinRhs {
                                cname,
                                lhs,
                                orig_a0,
                                orig_a1,
                                saved_stack,
                                ad,
                            });
                            if !self.is_whnf_terminal(orig_a1) {
                                let pd = self.max_dep_order;
                                self.max_dep_order = 0;
                                conts.push(WhnfCont::Memo {
                                    src: orig_a1,
                                    ad,
                                    prev_dep: pd,
                                });
                            }
                            focus = orig_a1;
                            continue 'eval;
                        } else if ad && let Some(body) = self.unfold_mono_def_body(cname) {
                            stack = saved_stack;
                            stack.push(orig_a1);
                            stack.push(orig_a0);
                            focus = body;
                            continue 'eval;
                        } else {
                            let c_head = self.exprs.mk_const(&self.levels, cname, &[]);
                            let app1 = self.exprs.mk_app(c_head, orig_a0);
                            let stuck = self.exprs.mk_app(app1, orig_a1);
                            finished = self.rebuild_stuck_stack(stuck, &mut saved_stack);
                            continue 'ret;
                        }
                    }
                    WhnfCont::NatBinRhs {
                        cname,
                        lhs,
                        orig_a0,
                        orig_a1,
                        mut saved_stack,
                        ad,
                    } => {
                        cur_ad = ad;
                        if let Some(rhs) = self.extract_concrete_nat(finished) {
                            if let Some(res_e) = self.eval_nat_bin_op_expr(cname, &lhs, &rhs) {
                                stack = saved_stack;
                                focus = res_e;
                                continue 'eval;
                            } else {
                                let c_head = self.exprs.mk_const(&self.levels, cname, &[]);
                                let app1 = self.exprs.mk_app(c_head, orig_a0);
                                let stuck = self.exprs.mk_app(app1, orig_a1);
                                finished = self.rebuild_stuck_stack(stuck, &mut saved_stack);
                                continue 'ret;
                            }
                        } else if ad && let Some(body) = self.unfold_mono_def_body(cname) {
                            stack = saved_stack;
                            stack.push(orig_a1);
                            stack.push(orig_a0);
                            focus = body;
                            continue 'eval;
                        } else {
                            let c_head = self.exprs.mk_const(&self.levels, cname, &[]);
                            let app1 = self.exprs.mk_app(c_head, orig_a0);
                            let stuck = self.exprs.mk_app(app1, orig_a1);
                            finished = self.rebuild_stuck_stack(stuck, &mut saved_stack);
                            continue 'ret;
                        }
                    }
                }
            }
        }
    }

    fn is_nat_arith_bin(&self, cname: NameId) -> bool {
        let wk = &self.env.wk;
        [
            wk.nat_add,
            wk.nat_sub,
            wk.nat_mul,
            wk.nat_pow,
            wk.nat_div,
            wk.nat_mod,
            wk.nat_gcd,
            wk.nat_land,
            wk.nat_lor,
            wk.nat_xor,
            wk.nat_shl,
            wk.nat_shr,
        ]
        .contains(&cname)
    }

    fn dispatch_const_whnf(
        &mut self,
        _const_e: ExprId,
        cname: NameId,
        sl: BankSlice<LevelId>,
        cur_ad: bool,
        stack: &mut Vec<ExprId>,
        conts: &mut Vec<WhnfCont>,
    ) -> Result<Option<(ExprId, bool)>, KernelError> {
        let Some(info) = self.visible_const(cname) else {
            return Ok(None);
        };

        if self.env.nat_verified
            && info.safety == Safety::Safe
            && info.level_params.is_empty()
            && sl.is_empty()
        {
            let wk = &self.env.wk;
            if cname == wk.nat_succ && !stack.is_empty() {
                let a0 = stack.pop().expect("succ arg");
                let saved = std::mem::take(stack);
                conts.push(WhnfCont::NatUnary {
                    cname,
                    orig_a0: a0,
                    saved_stack: saved,
                    ad: cur_ad,
                });
                if !self.is_whnf_terminal(a0) {
                    let pd = self.max_dep_order;
                    self.max_dep_order = 0;
                    conts.push(WhnfCont::Memo {
                        src: a0,
                        ad: cur_ad,
                        prev_dep: pd,
                    });
                }
                return Ok(Some((a0, cur_ad)));
            }
            if matches!(info.kind, DeclKind::Def { value: Some(_), .. }) && stack.len() >= 2 {
                let is_bin = self.is_nat_arith_bin(cname);
                let is_cmp = (cname == wk.nat_beq || cname == wk.nat_ble) && self.env.bool_verified;
                if is_bin || is_cmp {
                    let a0 = stack.pop().expect("nat lhs");
                    let a1 = stack.pop().expect("nat rhs");
                    let saved = std::mem::take(stack);
                    conts.push(WhnfCont::NatBinLhs {
                        cname,
                        orig_a0: a0,
                        orig_a1: a1,
                        saved_stack: saved,
                        ad: cur_ad,
                    });
                    if !self.is_whnf_terminal(a0) {
                        let pd = self.max_dep_order;
                        self.max_dep_order = 0;
                        conts.push(WhnfCont::Memo {
                            src: a0,
                            ad: cur_ad,
                            prev_dep: pd,
                        });
                    }
                    return Ok(Some((a0, cur_ad)));
                }
            }
        }

        match &info.kind {
            DeclKind::Recursor {
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                ..
            } => {
                let np = *num_params as usize;
                let nm = *num_motives as usize;
                let nmin = *num_minors as usize;
                let ni = *num_indices as usize;
                let major_idx = np + nm + nmin + ni;
                if stack.len() <= major_idx {
                    return Ok(None);
                }
                let k_ctor = if *k && rules.len() == 1 && rules[0].nfields == 0 {
                    Some((rules[0].ctor, rules[0].rhs, info.level_params.clone()))
                } else {
                    None
                };
                let mut rec_args = Vec::with_capacity(major_idx + 1);
                for _ in 0..=major_idx {
                    rec_args.push(stack.pop().expect("rec arg"));
                }
                if let Some((ctor_name, raw_rhs, lparams)) = k_ctor {
                    let us: Vec<LevelId> = self.exprs.level_slice(sl).to_vec();
                    if self.check_k_reduction(
                        ctor_name,
                        &us,
                        &rec_args[..np],
                        rec_args[major_idx],
                    )? {
                        let rhs = self.inst_rec_rhs(raw_rhs, &lparams, &us);
                        for &a in rec_args[..np + nm + nmin].iter().rev() {
                            stack.push(a);
                        }
                        return Ok(Some((rhs, cur_ad)));
                    }
                }
                let major = rec_args[major_idx];
                let saved = std::mem::take(stack);
                conts.push(WhnfCont::RecMajor {
                    cname,
                    sl,
                    rec_args,
                    saved_stack: saved,
                    outer_ad: cur_ad,
                });
                if !self.is_whnf_terminal(major) {
                    let pd = self.max_dep_order;
                    self.max_dep_order = 0;
                    conts.push(WhnfCont::Memo {
                        src: major,
                        ad: true,
                        prev_dep: pd,
                    });
                }
                Ok(Some((major, true)))
            }
            DeclKind::Quot(qkind) => {
                let req = match qkind {
                    QuotKind::Lift => Some(6usize),
                    QuotKind::Ind => Some(5usize),
                    _ => None,
                };
                if let Some(arity) = req
                    && stack.len() >= arity
                {
                    let mut quot_args = Vec::with_capacity(arity);
                    for _ in 0..arity {
                        quot_args.push(stack.pop().expect("quot arg"));
                    }
                    let major = quot_args[arity - 1];
                    let saved = std::mem::take(stack);
                    conts.push(WhnfCont::QuotMajor {
                        cname,
                        sl,
                        quot_args,
                        saved_stack: saved,
                        outer_ad: cur_ad,
                    });
                    return Ok(Some((major, true)));
                }
                Ok(None)
            }
            DeclKind::Def { value: Some(_), .. } if cur_ad => {
                self.tick_spec_fuel()?;
                Ok(self.inst_const_def_body(cname, sl).map(|b| (b, cur_ad)))
            }
            _ => Ok(None),
        }
    }

    fn try_project_whnf(
        &mut self,
        struct_name: NameId,
        idx: u32,
        s_whnf: ExprId,
    ) -> Option<ExprId> {
        if let ExprKind::NatVal(_) = self.exprs.kind(s_whnf) {
            return None;
        }
        let mut args = Vec::new();
        let head = self.exprs.unfold_apps(s_whnf, &mut args);
        let ExprKind::Const(ctor_name, _) = self.exprs.kind(head) else {
            return None;
        };
        let ctor_info = self.visible_const(ctor_name)?;
        let DeclKind::Constructor {
            induct,
            num_params,
            num_fields,
            ..
        } = ctor_info.kind
        else {
            return None;
        };
        if induct != struct_name || idx >= num_fields {
            return None;
        }
        let field_pos = (num_params + idx) as usize;
        if args.len() == (num_params + num_fields) as usize {
            Some(args[field_pos])
        } else {
            None
        }
    }

    fn try_reduce_recursor(
        &mut self,
        rec_name: NameId,
        sl: BankSlice<LevelId>,
        rec_args: &[ExprId],
        major_w: ExprId,
    ) -> Result<Option<(ExprId, Vec<ExprId>)>, KernelError> {
        let Some(rec_info) = self.visible_const(rec_name) else {
            return Ok(None);
        };
        let DeclKind::Recursor {
            num_params,
            num_motives,
            num_minors,
            ref rules,
            ..
        } = rec_info.kind
        else {
            return Ok(None);
        };
        let prefix_len = (num_params + num_motives + num_minors) as usize;
        let lparams = rec_info.level_params.clone();

        let matched: Option<(ExprId, Vec<ExprId>)> = match self.exprs.kind(major_w) {
            ExprKind::NatVal(nid) if self.env.nat_verified => {
                let n = self.exprs.nat(nid).clone();
                if n.is_zero() {
                    let z = self.env.wk.nat_zero;
                    rules
                        .iter()
                        .find(|r| r.ctor == z && r.nfields == 0)
                        .map(|r| (r.rhs, Vec::new()))
                } else {
                    let s = self.env.wk.nat_succ;
                    let pred_e = self
                        .exprs
                        .intern_nat(n.pred_checked().expect("nonzero nat"));
                    rules
                        .iter()
                        .find(|r| r.ctor == s && r.nfields == 1)
                        .map(|r| (r.rhs, vec![pred_e]))
                }
            }
            _ => {
                let mut m_args = Vec::new();
                let m_head = self.exprs.unfold_apps(major_w, &mut m_args);
                if let ExprKind::Const(ctor_name, _) = self.exprs.kind(m_head)
                    && let Some(rule) = rules.iter().find(|r| r.ctor == ctor_name)
                {
                    let ctor_np = self
                        .visible_const(ctor_name)
                        .and_then(|ci| match ci.kind {
                            DeclKind::Constructor { num_params: cp, .. } => Some(cp as usize),
                            _ => None,
                        })
                        .unwrap_or(num_params as usize);
                    let expected = ctor_np + rule.nfields as usize;
                    if m_args.len() == expected {
                        Some((rule.rhs, m_args[ctor_np..].to_vec()))
                    } else {
                        None
                    }
                } else if rules.len() == 1 {
                    let expected_ctor = rules[0].ctor;
                    let expected_nf = rules[0].nfields;
                    let raw_rhs = rules[0].rhs;
                    self.try_eta_struct_fields(expected_ctor, expected_nf, major_w)?
                        .map(|fields| (raw_rhs, fields))
                } else {
                    None
                }
            }
        };

        let Some((raw_rhs, fields)) = matched else {
            return Ok(None);
        };
        let us: Vec<LevelId> = self.exprs.level_slice(sl).to_vec();
        let rhs = self.inst_rec_rhs(raw_rhs, &lparams, &us);
        let mut next_args = Vec::with_capacity(prefix_len + fields.len());
        next_args.extend_from_slice(&rec_args[..prefix_len]);
        next_args.extend_from_slice(&fields);
        Ok(Some((rhs, next_args)))
    }

    #[inline]
    fn extract_concrete_nat(&self, e: ExprId) -> Option<NatLit> {
        match self.exprs.kind(e) {
            ExprKind::NatVal(nid) => Some(self.exprs.nat(nid).clone()),
            ExprKind::Const(cn, sl)
                if self.env.nat_verified && cn == self.env.wk.nat_zero && sl.is_empty() =>
            {
                Some(NatLit::ZERO)
            }
            _ => None,
        }
    }

    fn eval_nat_bin_op_lit(&self, cname: NameId, lhs: &NatLit, rhs: &NatLit) -> Option<NatLit> {
        let wk = &self.env.wk;
        if cname == wk.nat_add {
            Some(lhs.add(rhs))
        } else if cname == wk.nat_sub {
            Some(lhs.sub(rhs))
        } else if cname == wk.nat_mul {
            Some(lhs.mul(rhs))
        } else if cname == wk.nat_pow {
            lhs.pow(rhs)
        } else if cname == wk.nat_div {
            Some(lhs.div_rem(rhs).0)
        } else if cname == wk.nat_mod {
            Some(lhs.div_rem(rhs).1)
        } else if cname == wk.nat_gcd {
            Some(lhs.gcd(rhs))
        } else if cname == wk.nat_land {
            Some(lhs.bitwise(rhs, |a, b| a & b))
        } else if cname == wk.nat_lor {
            Some(lhs.bitwise(rhs, |a, b| a | b))
        } else if cname == wk.nat_xor {
            Some(lhs.bitwise(rhs, |a, b| a ^ b))
        } else if cname == wk.nat_shl {
            lhs.shl(rhs)
        } else if cname == wk.nat_shr {
            Some(lhs.shr(rhs))
        } else {
            None
        }
    }

    fn eval_nat_bin_op_expr(
        &mut self,
        cname: NameId,
        lhs: &NatLit,
        rhs: &NatLit,
    ) -> Option<ExprId> {
        if let Some(n) = self.eval_nat_bin_op_lit(cname, lhs, rhs) {
            return Some(self.exprs.intern_nat(n));
        }
        let wk = &self.env.wk;
        if self.env.bool_verified {
            let b = if cname == wk.nat_beq {
                lhs == rhs
            } else if cname == wk.nat_ble {
                lhs.cmp_nat(rhs) != std::cmp::Ordering::Greater
            } else {
                return None;
            };
            let bc = if b { wk.bool_true } else { wk.bool_false };
            return Some(self.exprs.mk_const(&self.levels, bc, &[]));
        }
        None
    }

    fn resolve_nat_bin_prefix(&mut self, prefix: ExprId) -> Option<NameId> {
        if self.exprs.has_fvar(prefix)
            || self.exprs.has_level_param(prefix)
            || self.exprs.loose_bvar_range(prefix) != 0
        {
            return None;
        }
        if let ExprKind::Const(cname, sl) = self.exprs.kind(prefix)
            && sl.is_empty()
            && self.is_nat_arith_bin(cname)
        {
            let info = self.visible_const(cname)?;
            if info.safety == Safety::Safe
                && info.level_params.is_empty()
                && matches!(info.kind, DeclKind::Def { value: Some(_), .. })
            {
                return Some(cname);
            }
            return None;
        }
        if let Some(&(ans, dep)) = self.nat_bin_prefix_cache.get(&prefix)
            && dep <= self.order_ceiling
        {
            self.max_dep_order = self.max_dep_order.max(dep);
            return ans;
        }
        let (head, arity) = self.exprs.app_head_and_arity(prefix);
        if !matches!(arity, 2 | 4) || !matches!(self.exprs.kind(head), ExprKind::Const(_, _)) {
            return None;
        }

        let saved_dep = self.max_dep_order;
        let saved_fuel = self.spec_fuel;
        let saved_exh = self.spec_exhausted;
        let saved_in_nat = self.in_nat_eval;

        if self.nat_sentinel_ty.is_none() {
            self.nat_sentinel_ty = Some(self.exprs.mk_const(&self.levels, self.env.wk.nat, &[]));
        }
        let fv0 = self.exprs.mk_fvar(u32::MAX - 1);
        let fv1 = self.exprs.mk_fvar(u32::MAX - 2);
        let app0 = self.exprs.mk_app(prefix, fv0);
        let probe = self.exprs.mk_app(app0, fv1);

        self.max_dep_order = 0;
        self.in_nat_eval = false;
        self.spec_fuel = Some(128);
        self.spec_exhausted = false;

        let mut ans = None;
        let mut cur = probe;
        for _ in 0..8 {
            let Ok(wc) = self.whnf_core(cur) else {
                break;
            };
            cur = wc;
            if let ExprKind::App(g1, r1) = self.exprs.kind(cur)
                && r1 == fv1
                && let ExprKind::App(g0, r0) = self.exprs.kind(g1)
                && r0 == fv0
                && let ExprKind::Const(op, sl) = self.exprs.kind(g0)
                && sl.is_empty()
                && self.is_nat_arith_bin(op)
                && let Some(info) = self.visible_const(op)
                && info.safety == Safety::Safe
                && info.level_params.is_empty()
                && matches!(info.kind, DeclKind::Def { value: Some(_), .. })
            {
                ans = Some(op);
                break;
            }
            match self.unfold_definition_once(cur) {
                Ok(Some(next)) if next != cur => cur = next,
                _ => break,
            }
        }

        let used_dep = self.max_dep_order;
        let exhausted = self.spec_exhausted;
        self.max_dep_order = saved_dep.max(used_dep);
        self.spec_fuel = saved_fuel;
        self.spec_exhausted = saved_exh;
        self.in_nat_eval = saved_in_nat;

        if !exhausted || ans.is_some() {
            self.nat_bin_prefix_cache.insert(prefix, (ans, used_dep));
        }
        ans
    }

    /// DAG-memoized explicit-stack evaluator for ground `Nat` expression trees.
    pub(crate) fn eval_nat_val(&mut self, root: ExprId, allow_deep: bool) -> Option<NatLit> {
        if self.in_nat_eval
            || !self.env.nat_verified
            || self.exprs.has_fvar(root)
            || self.exprs.has_level_param(root)
        {
            return None;
        }
        if let Some((ans, dep)) = self.closed_nat_eval.get(&root)
            && *dep <= self.order_ceiling
        {
            let cloned = ans.clone();
            let d = *dep;
            self.max_dep_order = self.max_dep_order.max(d);
            return cloned;
        }
        self.in_nat_eval = true;

        enum NatTask {
            Eval(ExprId, u8),
            StoreMemo { src: ExprId, prev_dep: u32 },
            Succ,
            BinRhs { op: NameId, rhs_e: ExprId },
            BinApply { op: NameId, lhs: NatLit },
        }

        let mut work: Vec<NatTask> = vec![NatTask::Eval(root, 0)];
        let mut vals: Vec<Option<NatLit>> = Vec::with_capacity(32);
        let mut visits = 0usize;

        while let Some(task) = work.pop() {
            match task {
                NatTask::Eval(e, node_unfolds) => {
                    if self.exprs.has_fvar(e) || self.exprs.has_level_param(e) {
                        vals.push(None);
                        continue;
                    }
                    if let Some((ans, dep)) = self.closed_nat_eval.get(&e)
                        && *dep <= self.order_ceiling
                    {
                        let cloned = ans.clone();
                        let d = *dep;
                        self.max_dep_order = self.max_dep_order.max(d);
                        vals.push(cloned);
                        continue;
                    }
                    if let Some(lit) = self.extract_concrete_nat(e) {
                        vals.push(Some(lit));
                        continue;
                    }
                    let visit_cap = if allow_deep && self.spec_fuel.is_none() {
                        2_500_000
                    } else {
                        MAX_NAT_EVAL_VISITS
                    };
                    if visits >= visit_cap {
                        vals.push(None);
                        continue;
                    }
                    visits += 1;
                    let pd = self.max_dep_order;
                    self.max_dep_order = 0;
                    work.push(NatTask::StoreMemo {
                        src: e,
                        prev_dep: pd,
                    });

                    if let ExprKind::App(f1, rhs) = self.exprs.kind(e) {
                        if let ExprKind::App(prefix, lhs) = self.exprs.kind(f1)
                            && let Some(op) = self.resolve_nat_bin_prefix(prefix)
                        {
                            work.push(NatTask::BinRhs { op, rhs_e: rhs });
                            work.push(NatTask::Eval(lhs, 0));
                            continue;
                        }
                        if let ExprKind::Const(cname, sl) = self.exprs.kind(f1)
                            && sl.is_empty()
                            && cname == self.env.wk.nat_succ
                        {
                            work.push(NatTask::Succ);
                            work.push(NatTask::Eval(rhs, 0));
                            continue;
                        }
                    } else if let ExprKind::Subst(inner, env_id) = self.exprs.kind(e)
                        && let ExprKind::App(rf1, r_rhs) = self.exprs.kind(inner)
                    {
                        if let ExprKind::App(r_prefix, r_lhs) = self.exprs.kind(rf1) {
                            let prefix = self.exprs.mk_subst_sub(r_prefix, inner, env_id);
                            if let Some(op) = self.resolve_nat_bin_prefix(prefix) {
                                let lhs = self.exprs.mk_subst_sub(r_lhs, inner, env_id);
                                let rhs = self.exprs.mk_subst_sub(r_rhs, inner, env_id);
                                work.push(NatTask::BinRhs { op, rhs_e: rhs });
                                work.push(NatTask::Eval(lhs, 0));
                                continue;
                            }
                        } else if let ExprKind::Const(cname, sl) = self.exprs.kind(rf1)
                            && sl.is_empty()
                            && cname == self.env.wk.nat_succ
                        {
                            let rhs = self.exprs.mk_subst_sub(r_rhs, inner, env_id);
                            work.push(NatTask::Succ);
                            work.push(NatTask::Eval(rhs, 0));
                            continue;
                        }
                    }

                    let max_unfolds: u8 = if allow_deep && self.spec_fuel.is_none() {
                        16
                    } else {
                        4
                    };
                    if node_unfolds >= max_unfolds {
                        vals.push(None);
                        continue;
                    }
                    let step_res = if allow_deep && self.spec_fuel.is_none() {
                        match self.whnf_core(e) {
                            Ok(wc) if wc != e => Some(wc),
                            Ok(wc) => self.unfold_definition_once(wc).ok().flatten(),
                            Err(_) => None,
                        }
                    } else {
                        let saved_fuel = self.spec_fuel;
                        let saved_exh = self.spec_exhausted;
                        let cap = saved_fuel.map_or(128, |f| f.min(128));
                        self.spec_fuel = Some(cap);
                        self.spec_exhausted = false;
                        let r = match self.whnf_core(e) {
                            Ok(wc) if wc != e => Some(wc),
                            Ok(wc) => self.unfold_definition_once(wc).ok().flatten(),
                            Err(_) => None,
                        };
                        let rem_inner = self.spec_fuel.unwrap_or(0);
                        let burned = cap.saturating_sub(rem_inner);
                        if let Some(sf) = saved_fuel {
                            let next_outer = sf.saturating_sub(burned);
                            self.spec_fuel = Some(next_outer);
                            self.spec_exhausted = saved_exh || next_outer == 0;
                        } else {
                            self.spec_fuel = None;
                            self.spec_exhausted = saved_exh;
                        }
                        r
                    };
                    if let Some(next_e) = step_res {
                        work.push(NatTask::Eval(next_e, node_unfolds + 1));
                    } else {
                        vals.push(None);
                    }
                }
                NatTask::StoreMemo { src, prev_dep } => {
                    let used = self.max_dep_order;
                    self.max_dep_order = prev_dep.max(used);
                    let cur = vals.last().expect("nat val").clone();
                    if (allow_deep && self.spec_fuel.is_none()) || cur.is_some() {
                        self.closed_nat_eval.insert(src, (cur, used));
                    }
                }
                NatTask::Succ => {
                    let v = vals.pop().expect("succ arg").map(|n| n.succ());
                    vals.push(v);
                }
                NatTask::BinRhs { op, rhs_e } => match vals.pop().expect("bin lhs") {
                    Some(lhs) => {
                        work.push(NatTask::BinApply { op, lhs });
                        work.push(NatTask::Eval(rhs_e, 0));
                    }
                    None => vals.push(None),
                },
                NatTask::BinApply { op, lhs } => {
                    let v = vals
                        .pop()
                        .expect("bin rhs")
                        .and_then(|rhs| self.eval_nat_bin_op_lit(op, &lhs, &rhs));
                    vals.push(v);
                }
            }
        }
        self.in_nat_eval = false;
        vals.pop().flatten()
    }

    pub(crate) fn inst_const_def_body(
        &mut self,
        cname: NameId,
        sl: BankSlice<LevelId>,
    ) -> Option<ExprId> {
        let info = self.visible_const(cname)?;
        let DeclKind::Def {
            value: Some(body), ..
        } = info.kind
        else {
            return None;
        };
        if info.level_params.is_empty() {
            return Some(body);
        }
        let key = (cname, sl.start_raw(), sl.len() as u32);
        if let Some(&cached) = self.const_unfold_cache.get(&key) {
            return Some(cached);
        }
        let us: Vec<LevelId> = self.exprs.level_slice(sl).to_vec();
        let sub = self
            .exprs
            .subst_levels(&mut self.levels, body, &info.level_params, &us);
        self.const_unfold_cache.insert(key, sub);
        Some(sub)
    }

    #[inline]
    fn unfold_mono_def_body(&mut self, cname: NameId) -> Option<ExprId> {
        let info = self.visible_const(cname)?;
        if !info.level_params.is_empty() {
            return None;
        }
        match info.kind {
            DeclKind::Def {
                value: Some(body), ..
            } => Some(body),
            _ => None,
        }
    }

    fn inst_rec_rhs(&mut self, raw_rhs: ExprId, lparams: &[NameId], us: &[LevelId]) -> ExprId {
        if lparams.is_empty() || !self.exprs.has_level_param(raw_rhs) {
            return raw_rhs;
        }
        if us.len() <= 3 {
            let key = (
                raw_rhs,
                [
                    us.first().copied().unwrap_or(u32::MAX),
                    us.get(1).copied().unwrap_or(u32::MAX),
                    us.get(2).copied().unwrap_or(u32::MAX),
                ],
            );
            if let Some(&cached) = self.rec_rhs_cache.get(&key) {
                return cached;
            }
            let sub = self
                .exprs
                .subst_levels(&mut self.levels, raw_rhs, lparams, us);
            self.rec_rhs_cache.insert(key, sub);
            sub
        } else {
            self.exprs
                .subst_levels(&mut self.levels, raw_rhs, lparams, us)
        }
    }

    fn inst_const_ty(
        &mut self,
        cname: NameId,
        sl: BankSlice<LevelId>,
    ) -> Result<ExprId, KernelError> {
        let info = self.visible_const(cname).ok_or_else(|| {
            KernelError::new(
                None,
                format!("unknown constant `{}`", self.env.names.display(cname)),
            )
        })?;
        if sl.len() != info.level_params.len() {
            return Err(KernelError::new(None, "constant universe arity mismatch"));
        }
        if info.level_params.is_empty() {
            return Ok(info.ty);
        }
        let key = (cname, sl.start_raw(), sl.len() as u32);
        if let Some(&cached) = self.const_ty_cache.get(&key) {
            return Ok(cached);
        }
        let us: Vec<LevelId> = self.exprs.level_slice(sl).to_vec();
        let sub = self
            .exprs
            .subst_levels(&mut self.levels, info.ty, &info.level_params, &us);
        self.const_ty_cache.insert(key, sub);
        Ok(sub)
    }

    fn expand_str_lit_raw(&mut self, sid: u32) -> Option<ExprId> {
        if !self.env.nat_verified
            || self.visible_const(self.env.wk.list_cons).is_none()
            || self.visible_const(self.env.wk.list_nil).is_none()
            || self.visible_const(self.env.wk.char_ty).is_none()
            || self.visible_const(self.env.wk.char_of_nat).is_none()
        {
            return None;
        }
        let wrap_fn = if self.visible_const(self.env.wk.string_of_list).is_some() {
            self.exprs
                .mk_const(&self.levels, self.env.wk.string_of_list, &[])
        } else if let Some(mk_info) = self.visible_const(self.env.wk.string_mk)
            && matches!(mk_info.kind, DeclKind::Constructor { num_fields: 1, .. })
        {
            self.exprs
                .mk_const(&self.levels, self.env.wk.string_mk, &[])
        } else {
            return None;
        };
        let s = self.exprs.string(sid).to_owned();
        let char_ty = self.exprs.mk_const(&self.levels, self.env.wk.char_ty, &[]);
        let char_of_nat = self
            .exprs
            .mk_const(&self.levels, self.env.wk.char_of_nat, &[]);
        let nil = self
            .exprs
            .mk_const(&self.levels, self.env.wk.list_nil, &[LevelArena::ZERO]);
        let cons = self
            .exprs
            .mk_const(&self.levels, self.env.wk.list_cons, &[LevelArena::ZERO]);
        let cons_char = self.exprs.mk_app(cons, char_ty);

        let mut list = self.exprs.mk_app(nil, char_ty);
        for ch in s.chars().rev() {
            let code = self.exprs.intern_nat(NatLit::Small(ch as u64));
            let c_expr = self.exprs.mk_app(char_of_nat, code);
            let step = self.exprs.mk_app(cons_char, c_expr);
            list = self.exprs.mk_app(step, list);
        }
        Some(self.exprs.mk_app(wrap_fn, list))
    }

    /// Infers the principal type [`ExprId`] of `BVar`-closed `root` on an explicit heap stack.
    pub fn infer_type(&mut self, root: ExprId) -> Result<ExprId, KernelError> {
        if self.exprs.loose_bvar_range(root) != 0 {
            return Err(KernelError::new(None, "loose bvar in infer_type"));
        }
        let mut frames: Vec<InferFrame> = Vec::with_capacity(32);
        let mut out: Vec<ExprId> = Vec::with_capacity(32);
        frames.push(InferFrame::Eval(root));

        while let Some(frame) = frames.pop() {
            match frame {
                InferFrame::Eval(e) => {
                    if self.exprs.loose_bvar_range(e) != 0 {
                        return Err(KernelError::new(None, "loose bvar in infer_type"));
                    }
                    let is_closed = !self.exprs.has_fvar(e);
                    if is_closed {
                        if let Some(&(ty, dep)) = self.closed_infer.get(&e)
                            && dep <= self.order_ceiling
                        {
                            self.max_dep_order = self.max_dep_order.max(dep);
                            out.push(ty);
                            continue;
                        }
                    } else if let Some(&ty) = self.open_infer.get(&e) {
                        out.push(ty);
                        continue;
                    }

                    let prev_dep = self.max_dep_order;
                    self.max_dep_order = 0;
                    self.tick_spec_fuel()?;
                    frames.push(InferFrame::StoreCache {
                        e,
                        prev_dep,
                        is_closed,
                    });

                    let (node, node_env): (ExprId, EnvId) = match self.exprs.kind(e) {
                        ExprKind::Subst(inner, env_id) => (inner, env_id),
                        _ => (e, EMPTY_ENV),
                    };

                    match self.exprs.kind(node) {
                        ExprKind::BVar(_) | ExprKind::Subst(_, _) => {
                            return Err(KernelError::new(
                                None,
                                "invalid open/nested node in infer_type",
                            ));
                        }
                        ExprKind::FVar(fv) => out.push(self.local_decl(fv).ty),
                        ExprKind::Sort(u) => {
                            let su = self.levels.mk_succ(u);
                            out.push(self.exprs.mk_sort(&self.levels, su));
                        }
                        ExprKind::Const(cname, sl) => {
                            let ty = self.inst_const_ty(cname, sl)?;
                            out.push(ty);
                        }
                        ExprKind::NatVal(_) => {
                            if self.visible_const(self.env.wk.nat).is_none() {
                                return Err(KernelError::new(None, "Nat not in environment"));
                            }
                            out.push(self.exprs.mk_const(&self.levels, self.env.wk.nat, &[]));
                        }
                        ExprKind::StrVal(_) => {
                            if self.visible_const(self.env.wk.string_ty).is_none() {
                                return Err(KernelError::new(None, "String not in environment"));
                            }
                            out.push(
                                self.exprs
                                    .mk_const(&self.levels, self.env.wk.string_ty, &[]),
                            );
                        }
                        ExprKind::Proj(struct_name, idx, raw_s) => {
                            let s_expr = self.exprs.mk_subst_sub(raw_s, node, node_env);
                            frames.push(InferFrame::ProjAfterStruct {
                                struct_name,
                                idx,
                                s_expr,
                            });
                            frames.push(InferFrame::Eval(s_expr));
                        }
                        ExprKind::App(_, _) => {
                            let mut args = Vec::new();
                            let head = self.exprs.unfold_apps(e, &mut args);
                            if self.exprs.is_lam(head) {
                                let (outer_lam, _, mut cur_body, outer_env) =
                                    self.exprs.as_lam(head).expect("lam");
                                let ExprKind::Lam(_, _, rd0, _) = self.exprs.kind(outer_lam) else {
                                    unreachable!()
                                };
                                let mut doms = vec![rd0];
                                while doms.len() < args.len() {
                                    if let ExprKind::Lam(_, _, rd, nb) = self.exprs.kind(cur_body) {
                                        doms.push(rd);
                                        cur_body = nb;
                                    } else {
                                        break;
                                    }
                                }
                                if doms.len() == args.len() {
                                    while let ExprKind::App(rf, ra) = self.exprs.kind(cur_body) {
                                        if self.exprs.loose_bvar_range(ra) == 0
                                            && let ExprKind::Lam(_, _, rd, nb) = self.exprs.kind(rf)
                                            && self.exprs.loose_bvar_range(rd) == 0
                                        {
                                            doms.push(rd);
                                            args.push(ra);
                                            cur_body = nb;
                                        } else {
                                            break;
                                        }
                                    }
                                }
                                let peel = doms.len();
                                frames.push(InferFrame::RedexStep {
                                    doms,
                                    lam_body: cur_body,
                                    args,
                                    idx: 0,
                                    peel,
                                    opaque_env: ActiveEnv::from_subst(outer_lam, outer_env, 0),
                                    applied_env: ActiveEnv::from_subst(outer_lam, outer_env, 1),
                                    fv_ids: Vec::with_capacity(peel),
                                });
                            } else {
                                frames.push(InferFrame::AppAfterHead { args, idx: 0 });
                                frames.push(InferFrame::Eval(head));
                            }
                        }
                        ExprKind::Lam(_, _, _, _) => {
                            let mut rem = Vec::new();
                            let mut cur = node;
                            while let ExprKind::Lam(_, _, rd, nb) = self.exprs.kind(cur) {
                                rem.push(rd);
                                cur = nb;
                            }
                            rem.reverse();
                            let cap = rem.len();
                            frames.push(InferFrame::LamOpen {
                                rem,
                                body: cur,
                                cur_env: ActiveEnv::from_subst(node, node_env, 0),
                                doms: Vec::with_capacity(cap),
                                fv_ids: Vec::with_capacity(cap),
                            });
                        }
                        ExprKind::Pi(_, _, _, _) => {
                            let mut rem = Vec::new();
                            let mut cur = node;
                            while let ExprKind::Pi(_, _, rd, nb) = self.exprs.kind(cur) {
                                rem.push(rd);
                                cur = nb;
                            }
                            rem.reverse();
                            let cap = rem.len();
                            frames.push(InferFrame::PiOpen {
                                rem,
                                body: cur,
                                cur_env: ActiveEnv::from_subst(node, node_env, 0),
                                sorts: Vec::with_capacity(cap),
                            });
                        }
                        ExprKind::Let(_, _, _, _) => {
                            let mut rem = Vec::new();
                            let mut cur = node;
                            while let ExprKind::Let(_, rt, rv, nb) = self.exprs.kind(cur) {
                                rem.push((rt, rv));
                                cur = nb;
                            }
                            rem.reverse();
                            let cap = rem.len();
                            frames.push(InferFrame::LetOpen {
                                rem,
                                body: cur,
                                cur_env: ActiveEnv::from_subst(node, node_env, 0),
                                let_fvs: Vec::with_capacity(cap),
                                let_vals: Vec::with_capacity(cap),
                            });
                        }
                    }
                }

                InferFrame::StoreCache {
                    e,
                    prev_dep,
                    is_closed,
                } => {
                    let used = self.max_dep_order;
                    self.max_dep_order = prev_dep.max(used);
                    let ty = *out.last().expect("inferred ty");
                    if is_closed && !self.exprs.has_fvar(ty) {
                        self.closed_infer.insert(e, (ty, used));
                    } else {
                        if self.open_infer.len() >= 262_144 {
                            self.open_infer.clear();
                        }
                        self.open_infer.insert(e, ty);
                    }
                }
                InferFrame::RedexStep {
                    doms,
                    lam_body,
                    args,
                    idx,
                    peel,
                    opaque_env,
                    applied_env,
                    fv_ids,
                } => {
                    if idx < peel {
                        let raw_dom = doms[idx];
                        let dom_opaque =
                            self.exprs
                                .mk_subst_active(raw_dom, opaque_env, &self.active_bank);
                        frames.push(InferFrame::RedexAfterDom {
                            raw_dom,
                            doms,
                            lam_body,
                            args,
                            idx,
                            peel,
                            opaque_env,
                            applied_env,
                            fv_ids,
                        });
                        frames.push(InferFrame::Eval(dom_opaque));
                    } else {
                        let opened_body =
                            self.exprs
                                .mk_subst_active(lam_body, opaque_env, &self.active_bank);
                        frames.push(InferFrame::RedexFinishBody { args, peel, fv_ids });
                        frames.push(InferFrame::Eval(opened_body));
                    }
                }
                InferFrame::RedexAfterDom {
                    raw_dom,
                    doms,
                    lam_body,
                    args,
                    idx,
                    peel,
                    opaque_env,
                    applied_env,
                    fv_ids,
                } => {
                    let dom_ty = out.pop().expect("redex dom ty");
                    let _ = self.ensure_sort_of_ty(dom_ty)?;
                    let arg_e = args[idx];
                    frames.push(InferFrame::RedexAfterArg {
                        raw_dom,
                        doms,
                        lam_body,
                        args,
                        idx,
                        peel,
                        opaque_env,
                        applied_env,
                        fv_ids,
                    });
                    frames.push(InferFrame::Eval(arg_e));
                }
                InferFrame::RedexAfterArg {
                    raw_dom,
                    doms,
                    lam_body,
                    args,
                    idx,
                    peel,
                    mut opaque_env,
                    mut applied_env,
                    mut fv_ids,
                } => {
                    let arg_ty = out.pop().expect("redex arg ty");
                    let dom_applied =
                        self.exprs
                            .mk_subst_active(raw_dom, applied_env, &self.active_bank);
                    if !self.is_def_eq_typed(arg_ty, dom_applied)? {
                        return Err(KernelError::new(None, "application argument type mismatch"));
                    }
                    let dom_opaque =
                        self.exprs
                            .mk_subst_active(raw_dom, opaque_env, &self.active_bank);
                    let (fv, fv_e) = self.push_local_with_id(dom_opaque, None);
                    fv_ids.push(fv);
                    opaque_env = self.active_bank.push(opaque_env, fv_e);
                    applied_env = self.active_bank.push(applied_env, args[idx]);
                    frames.push(InferFrame::RedexStep {
                        doms,
                        lam_body,
                        args,
                        idx: idx + 1,
                        peel,
                        opaque_env,
                        applied_env,
                        fv_ids,
                    });
                }
                InferFrame::RedexFinishBody { args, peel, fv_ids } => {
                    let body_ty = out.pop().expect("redex body ty");
                    let inst_ty =
                        self.exprs
                            .replace_fvars_transitive(body_ty, &fv_ids, &args[..peel]);
                    if peel < args.len() {
                        let next_arg = args[peel];
                        frames.push(InferFrame::AppAfterArg {
                            args,
                            idx: peel,
                            f_ty: inst_ty,
                        });
                        frames.push(InferFrame::Eval(next_arg));
                    } else {
                        out.push(inst_ty);
                    }
                }
                InferFrame::AppAfterHead { args, idx } => {
                    let f_ty = out.pop().expect("app head ty");
                    let first_arg = args[idx];
                    frames.push(InferFrame::AppAfterArg { args, idx, f_ty });
                    frames.push(InferFrame::Eval(first_arg));
                }
                InferFrame::AppAfterArg { args, idx, f_ty } => {
                    let arg_ty = out.pop().expect("app arg ty");
                    let w = self.whnf(f_ty)?;
                    let Some((pi_inner, dom, raw_body, pi_env)) = self.exprs.as_pi(w) else {
                        return Err(KernelError::new(None, "function expected in application"));
                    };
                    if !self.is_def_eq_typed(arg_ty, dom)? {
                        return Err(KernelError::new(None, "application argument type mismatch"));
                    }
                    let next_f_ty =
                        self.exprs
                            .mk_subst_peeled(raw_body, pi_inner, pi_env, &[args[idx]]);
                    if idx + 1 < args.len() {
                        let next_arg = args[idx + 1];
                        frames.push(InferFrame::AppAfterArg {
                            args,
                            idx: idx + 1,
                            f_ty: next_f_ty,
                        });
                        frames.push(InferFrame::Eval(next_arg));
                    } else {
                        out.push(next_f_ty);
                    }
                }
                InferFrame::LamOpen {
                    mut rem,
                    body,
                    cur_env,
                    doms,
                    fv_ids,
                } => {
                    if let Some(raw_dom) = rem.pop() {
                        let dom_sub =
                            self.exprs
                                .mk_subst_active(raw_dom, cur_env, &self.active_bank);
                        frames.push(InferFrame::LamAfterDom {
                            dom_sub,
                            rem,
                            body,
                            cur_env,
                            doms,
                            fv_ids,
                        });
                        frames.push(InferFrame::Eval(dom_sub));
                    } else {
                        let opened_body =
                            self.exprs.mk_subst_active(body, cur_env, &self.active_bank);
                        frames.push(InferFrame::LamFinish { doms, fv_ids });
                        frames.push(InferFrame::Eval(opened_body));
                    }
                }
                InferFrame::LamAfterDom {
                    dom_sub,
                    rem,
                    body,
                    mut cur_env,
                    mut doms,
                    mut fv_ids,
                } => {
                    let dom_ty = out.pop().expect("lam dom ty");
                    let _ = self.ensure_sort_of_ty(dom_ty)?;
                    let (fv, fv_e) = self.push_local_with_id(dom_sub, None);
                    doms.push(dom_sub);
                    fv_ids.push(fv);
                    cur_env = self.active_bank.push(cur_env, fv_e);
                    frames.push(InferFrame::LamOpen {
                        rem,
                        body,
                        cur_env,
                        doms,
                        fv_ids,
                    });
                }
                InferFrame::LamFinish { doms, fv_ids } => {
                    let body_ty = out.pop().expect("lam body ty");
                    let mut cur_ty = self.exprs.abstract_fvars(body_ty, &fv_ids);
                    for i in (0..doms.len()).rev() {
                        let abs_dom = if i > 0 {
                            self.exprs.abstract_fvars(doms[i], &fv_ids[..i])
                        } else {
                            doms[0]
                        };
                        cur_ty = self.exprs.mk_pi(0, BinderInfo::Default, abs_dom, cur_ty);
                    }
                    out.push(cur_ty);
                }
                InferFrame::PiOpen {
                    mut rem,
                    body,
                    cur_env,
                    sorts,
                } => {
                    if let Some(raw_dom) = rem.pop() {
                        let dom_sub =
                            self.exprs
                                .mk_subst_active(raw_dom, cur_env, &self.active_bank);
                        frames.push(InferFrame::PiAfterDom {
                            dom_sub,
                            rem,
                            body,
                            cur_env,
                            sorts,
                        });
                        frames.push(InferFrame::Eval(dom_sub));
                    } else {
                        let opened_body =
                            self.exprs.mk_subst_active(body, cur_env, &self.active_bank);
                        frames.push(InferFrame::PiFinish { sorts });
                        frames.push(InferFrame::Eval(opened_body));
                    }
                }
                InferFrame::PiAfterDom {
                    dom_sub,
                    rem,
                    body,
                    mut cur_env,
                    mut sorts,
                } => {
                    let dom_ty = out.pop().expect("pi dom ty");
                    let u = self.ensure_sort_of_ty(dom_ty)?;
                    sorts.push(u);
                    let fv_e = self.push_local(dom_sub, None);
                    cur_env = self.active_bank.push(cur_env, fv_e);
                    frames.push(InferFrame::PiOpen {
                        rem,
                        body,
                        cur_env,
                        sorts,
                    });
                }
                InferFrame::PiFinish { sorts } => {
                    let body_ty = out.pop().expect("pi body ty");
                    let mut v = self.ensure_sort_of_ty(body_ty)?;
                    for &u in sorts.iter().rev() {
                        v = self.levels.mk_imax(u, v);
                    }
                    out.push(self.exprs.mk_sort(&self.levels, v));
                }
                InferFrame::LetOpen {
                    mut rem,
                    body,
                    cur_env,
                    let_fvs,
                    let_vals,
                } => {
                    if let Some((raw_ty, raw_val)) = rem.pop() {
                        let ty_sub = self
                            .exprs
                            .mk_subst_active(raw_ty, cur_env, &self.active_bank);
                        let val_sub =
                            self.exprs
                                .mk_subst_active(raw_val, cur_env, &self.active_bank);
                        frames.push(InferFrame::LetAfterTy {
                            ty_sub,
                            val_sub,
                            rem,
                            body,
                            cur_env,
                            let_fvs,
                            let_vals,
                        });
                        frames.push(InferFrame::Eval(ty_sub));
                    } else {
                        let opened_body =
                            self.exprs.mk_subst_active(body, cur_env, &self.active_bank);
                        frames.push(InferFrame::LetFinish { let_fvs, let_vals });
                        frames.push(InferFrame::Eval(opened_body));
                    }
                }
                InferFrame::LetAfterTy {
                    ty_sub,
                    val_sub,
                    rem,
                    body,
                    cur_env,
                    let_fvs,
                    let_vals,
                } => {
                    let ty_of_ty = out.pop().expect("let ty sort");
                    let _ = self.ensure_sort_of_ty(ty_of_ty)?;
                    frames.push(InferFrame::LetAfterVal {
                        ty_sub,
                        val_sub,
                        rem,
                        body,
                        cur_env,
                        let_fvs,
                        let_vals,
                    });
                    frames.push(InferFrame::Eval(val_sub));
                }
                InferFrame::LetAfterVal {
                    ty_sub,
                    val_sub,
                    rem,
                    body,
                    mut cur_env,
                    mut let_fvs,
                    mut let_vals,
                } => {
                    let val_ty = out.pop().expect("let val ty");
                    if !self.is_def_eq_typed(val_ty, ty_sub)? {
                        return Err(KernelError::new(None, "let value type mismatch"));
                    }
                    if val_ty == ty_sub {
                        cur_env = self.active_bank.push(cur_env, val_sub);
                    } else {
                        let (fv, fv_e) = self.push_local_with_id(ty_sub, Some(val_sub));
                        let_fvs.push(fv);
                        let_vals.push(val_sub);
                        cur_env = self.active_bank.push(cur_env, fv_e);
                    }
                    frames.push(InferFrame::LetOpen {
                        rem,
                        body,
                        cur_env,
                        let_fvs,
                        let_vals,
                    });
                }
                InferFrame::LetFinish { let_fvs, let_vals } => {
                    let body_ty = out.pop().expect("let body ty");
                    let clean_ty = if let_fvs.is_empty() {
                        body_ty
                    } else {
                        self.exprs
                            .replace_fvars_transitive(body_ty, &let_fvs, &let_vals)
                    };
                    out.push(clean_ty);
                }
                InferFrame::ProjAfterStruct {
                    struct_name,
                    idx,
                    s_expr,
                } => {
                    let s_ty = out.pop().expect("proj struct ty");
                    let res_ty = self.infer_proj(struct_name, idx, s_expr, s_ty, true)?;
                    out.push(res_ty);
                }
            }
        }
        debug_assert_eq!(out.len(), 1);
        Ok(out.pop().expect("infer_type root"))
    }

    fn infer_proj(
        &mut self,
        struct_name: NameId,
        idx: u32,
        s_expr: ExprId,
        s_ty: ExprId,
        check_prop_rule: bool,
    ) -> Result<ExprId, KernelError> {
        let s_ty_w = self.whnf(s_ty)?;
        let mut params = Vec::new();
        let head = self.exprs.unfold_apps(s_ty_w, &mut params);
        let ExprKind::Const(ind_name, ind_us_sl) = self.exprs.kind(head) else {
            return Err(KernelError::new(
                None,
                "projection target does not have inductive structure type",
            ));
        };
        if ind_name != struct_name {
            return Err(KernelError::new(None, "projection structure name mismatch"));
        }
        let Some(ind_info) = self.visible_const(struct_name) else {
            return Err(KernelError::new(None, "unknown structure in projection"));
        };
        let DeclKind::Inductive {
            num_params,
            num_indices,
            ref ctors,
            ..
        } = ind_info.kind
        else {
            return Err(KernelError::new(
                None,
                "projection constant is not an inductive",
            ));
        };
        if ctors.len() != 1 || num_indices != 0 || params.len() != num_params as usize {
            return Err(KernelError::new(
                None,
                "projections require single-constructor zero-index structures",
            ));
        }
        let ctor_name = ctors[0];
        let ctor_info = self
            .visible_const(ctor_name)
            .ok_or_else(|| KernelError::new(None, "missing structure constructor"))?;
        let DeclKind::Constructor { num_fields, .. } = ctor_info.kind else {
            return Err(KernelError::new(None, "invalid constructor info"));
        };
        if idx >= num_fields {
            return Err(KernelError::new(
                None,
                "projection field index out of bounds",
            ));
        }

        let mut ctor_ty = self.inst_const_ty(ctor_name, ind_us_sl)?;
        for param in params {
            let w = self.whnf(ctor_ty)?;
            let Some((_, next_ty)) = self.exprs.open_pi_body(w, param) else {
                return Err(KernelError::new(
                    None,
                    "malformed constructor parameter telescope",
                ));
            };
            ctor_ty = next_ty;
        }

        let maybe_prop_struct = if check_prop_rule {
            let s_sort_ty = self.infer_type_fast(s_ty_w)?;
            let struct_sort = self.ensure_sort_of_ty(s_sort_ty)?;
            !self.levels.is_always_nonzero(struct_sort)
        } else {
            false
        };
        let dummy_zero = self.exprs.mk_sort(&self.levels, LevelArena::ZERO);

        for j in 0..=idx {
            let w = self.whnf(ctor_ty)?;
            let Some((pi_inner, dom, raw_body, pi_env)) = self.exprs.as_pi(w) else {
                return Err(KernelError::new(
                    None,
                    "malformed constructor field telescope",
                ));
            };
            let body_depends = self.exprs.has_loose_bvar(raw_body, 0);
            if maybe_prop_struct && (j == idx || body_depends) {
                let dom_ty = self.infer_type_fast(dom)?;
                let dom_sort = self.ensure_sort_of_ty(dom_ty)?;
                if !self.levels.is_zero(dom_sort) {
                    return Err(KernelError::new(
                        None,
                        "invalid projection of non-Prop field from potentially-Prop structure",
                    ));
                }
            }
            if j == idx {
                return Ok(dom);
            }
            let pj = if body_depends {
                self.exprs.mk_proj(struct_name, j, s_expr)
            } else {
                dummy_zero
            };
            ctor_ty = self
                .exprs
                .mk_subst_peeled(raw_body, pi_inner, pi_env, &[pj]);
        }
        unreachable!()
    }

    /// Fast O(arity) iterative type synthesis for already-well-typed expressions.
    pub(crate) fn infer_type_fast(&mut self, root: ExprId) -> Result<ExprId, KernelError> {
        enum FastFrame {
            Eval(ExprId),
            Store {
                e: ExprId,
                prev_dep: u32,
                is_closed: bool,
            },
            PeelArgs(Vec<ExprId>),
            FinishProj {
                sn: NameId,
                idx: u32,
                s_expr: ExprId,
            },
            FinishLam {
                dom: ExprId,
                fv: FVarId,
            },
            PiAfterDom {
                open_body: ExprId,
            },
            PiFinish {
                u: LevelId,
            },
        }

        let mut tasks: Vec<FastFrame> = vec![FastFrame::Eval(root)];
        let mut out: Vec<ExprId> = Vec::with_capacity(16);

        while let Some(task) = tasks.pop() {
            match task {
                FastFrame::Eval(mut e) => {
                    loop {
                        match self.exprs.kind(e) {
                            ExprKind::Let(_, _, val, body) => {
                                self.tick_spec_fuel()?;
                                e = self.exprs.mk_subst_peeled(body, e, EMPTY_ENV, &[val]);
                            }
                            ExprKind::Subst(inner, env_id) => {
                                if let ExprKind::Let(_, _, rv, rb) = self.exprs.kind(inner) {
                                    self.tick_spec_fuel()?;
                                    let vs = self.exprs.mk_subst_sub(rv, inner, env_id);
                                    e = self.exprs.mk_subst_peeled(rb, inner, env_id, &[vs]);
                                } else {
                                    break;
                                }
                            }
                            _ => break,
                        }
                    }

                    let is_closed = !self.exprs.has_fvar(e);
                    if is_closed {
                        if let Some(&(ty, dep)) = self
                            .closed_infer
                            .get(&e)
                            .or_else(|| self.fast_closed_ty.get(&e))
                            && dep <= self.order_ceiling
                        {
                            self.max_dep_order = self.max_dep_order.max(dep);
                            out.push(ty);
                            continue;
                        }
                    } else if let Some(&ty) = self
                        .open_infer
                        .get(&e)
                        .or_else(|| self.fast_open_ty.get(&e))
                    {
                        out.push(ty);
                        continue;
                    }

                    let prev_dep = self.max_dep_order;
                    self.max_dep_order = 0;
                    self.tick_spec_fuel()?;
                    tasks.push(FastFrame::Store {
                        e,
                        prev_dep,
                        is_closed,
                    });

                    let (node, node_env) = match self.exprs.kind(e) {
                        ExprKind::Subst(i, env) => (i, env),
                        _ => (e, EMPTY_ENV),
                    };
                    match self.exprs.kind(node) {
                        ExprKind::FVar(fv) => out.push(self.local_decl(fv).ty),
                        ExprKind::Sort(u) => {
                            let su = self.levels.mk_succ(u);
                            out.push(self.exprs.mk_sort(&self.levels, su));
                        }
                        ExprKind::Const(cname, sl) => out.push(self.inst_const_ty(cname, sl)?),
                        ExprKind::NatVal(_) => {
                            out.push(self.exprs.mk_const(&self.levels, self.env.wk.nat, &[]));
                        }
                        ExprKind::StrVal(_) => {
                            out.push(
                                self.exprs
                                    .mk_const(&self.levels, self.env.wk.string_ty, &[]),
                            );
                        }
                        ExprKind::App(_, _) => {
                            let mut args = Vec::new();
                            let head = self.exprs.unfold_apps(e, &mut args);
                            if let Some((outer_lam, _, mut cur_body, outer_env)) =
                                self.exprs.as_lam(head)
                            {
                                let mut k = 1usize;
                                while k < args.len() {
                                    if let ExprKind::Lam(_, _, _, nb) = self.exprs.kind(cur_body) {
                                        cur_body = nb;
                                        k += 1;
                                    } else {
                                        break;
                                    }
                                }
                                let peeled = self.peel_interleaved_chain(
                                    cur_body,
                                    outer_lam,
                                    outer_env,
                                    &args[..k],
                                )?;
                                let reduced = self.exprs.mk_app_many(peeled, &args[k..]);
                                tasks.push(FastFrame::Eval(reduced));
                            } else {
                                tasks.push(FastFrame::PeelArgs(args));
                                tasks.push(FastFrame::Eval(head));
                            }
                        }
                        ExprKind::Proj(sn, idx, raw_s) => {
                            let s_expr = self.exprs.mk_subst_sub(raw_s, node, node_env);
                            tasks.push(FastFrame::FinishProj { sn, idx, s_expr });
                            tasks.push(FastFrame::Eval(s_expr));
                        }
                        ExprKind::Lam(_, _, _, _) => {
                            let (lam_inner, dom, raw_b, lenv) = self.exprs.as_lam(e).expect("lam");
                            let (fv, fv_e) = self.push_local_with_id(dom, None);
                            let open_b =
                                self.exprs.mk_subst_peeled(raw_b, lam_inner, lenv, &[fv_e]);
                            tasks.push(FastFrame::FinishLam { dom, fv });
                            tasks.push(FastFrame::Eval(open_b));
                        }
                        ExprKind::Pi(_, _, _, _) => {
                            let (pi_inner, dom, raw_b, penv) = self.exprs.as_pi(e).expect("pi");
                            let fv_e = self.push_local(dom, None);
                            let open_b = self.exprs.mk_subst_peeled(raw_b, pi_inner, penv, &[fv_e]);
                            tasks.push(FastFrame::PiAfterDom { open_body: open_b });
                            tasks.push(FastFrame::Eval(dom));
                        }
                        ExprKind::BVar(_) | ExprKind::Let(_, _, _, _) | ExprKind::Subst(_, _) => {
                            return Err(KernelError::new(
                                None,
                                "unexpected node in infer_type_fast",
                            ));
                        }
                    }
                }
                FastFrame::Store {
                    e,
                    prev_dep,
                    is_closed,
                } => {
                    let used = self.max_dep_order;
                    self.max_dep_order = prev_dep.max(used);
                    let ty = *out.last().expect("fast ty");
                    if is_closed && !self.exprs.has_fvar(ty) {
                        self.fast_closed_ty.insert(e, (ty, used));
                    } else {
                        if self.fast_open_ty.len() >= 262_144 {
                            self.fast_open_ty.clear();
                        }
                        self.fast_open_ty.insert(e, ty);
                    }
                }
                FastFrame::PeelArgs(args) => {
                    let mut fn_ty = out.pop().expect("fn ty");
                    for a in args {
                        let w = self.whnf(fn_ty)?;
                        let Some((_, next_ty)) = self.exprs.open_pi_body(w, a) else {
                            return Err(KernelError::new(None, "function expected in fast peel"));
                        };
                        fn_ty = next_ty;
                    }
                    out.push(fn_ty);
                }
                FastFrame::FinishProj { sn, idx, s_expr } => {
                    let s_ty = out.pop().expect("proj s_ty");
                    out.push(self.infer_proj(sn, idx, s_expr, s_ty, false)?);
                }
                FastFrame::FinishLam { dom, fv } => {
                    let body_ty = out.pop().expect("lam body ty");
                    let abs_b = self.exprs.abstract_fvars(body_ty, &[fv]);
                    out.push(self.exprs.mk_pi(0, BinderInfo::Default, dom, abs_b));
                }
                FastFrame::PiAfterDom { open_body } => {
                    let dom_ty = out.pop().expect("pi dom ty");
                    let u = self.ensure_sort_of_ty(dom_ty)?;
                    tasks.push(FastFrame::PiFinish { u });
                    tasks.push(FastFrame::Eval(open_body));
                }
                FastFrame::PiFinish { u } => {
                    let body_ty = out.pop().expect("pi body ty");
                    let v = self.ensure_sort_of_ty(body_ty)?;
                    let imax = self.levels.mk_imax(u, v);
                    out.push(self.exprs.mk_sort(&self.levels, imax));
                }
            }
        }
        debug_assert_eq!(out.len(), 1);
        Ok(out.pop().expect("infer_type_fast"))
    }

    fn check_k_reduction(
        &mut self,
        ctor_name: NameId,
        us: &[LevelId],
        params: &[ExprId],
        major: ExprId,
    ) -> Result<bool, KernelError> {
        let major_ty = self.infer_type_fast(major)?;
        let major_ty_w = self.whnf(major_ty)?;
        let (m_head, _) = self.exprs.app_head_and_arity(major_ty_w);
        let ExprKind::Const(m_ind, _) = self.exprs.kind(m_head) else {
            return Ok(false);
        };
        let Some(ctor_info) = self.visible_const(ctor_name) else {
            return Ok(false);
        };
        let DeclKind::Constructor { induct, .. } = ctor_info.kind else {
            return Ok(false);
        };
        if m_ind != induct {
            return Ok(false);
        }
        let ctor_lp_len = ctor_info.level_params.len();
        let ctor_us = if us.len() == ctor_lp_len + 1 {
            &us[1..]
        } else {
            us
        };
        let mut expected_ty = if ctor_info.level_params.is_empty() {
            ctor_info.ty
        } else {
            self.exprs.subst_levels(
                &mut self.levels,
                ctor_info.ty,
                &ctor_info.level_params,
                ctor_us,
            )
        };
        for &pv in params {
            let w = self.whnf(expected_ty)?;
            let Some((_, next_ty)) = self.exprs.open_pi_body(w, pv) else {
                return Ok(false);
            };
            expected_ty = next_ty;
        }
        self.is_def_eq_typed(major_ty_w, expected_ty)
    }

    fn check_struct_projs_prop_rule(
        &mut self,
        struct_name: NameId,
        ctor_name: NameId,
        s_ty_w: ExprId,
        num_fields: u32,
        s_expr: ExprId,
    ) -> Result<bool, KernelError> {
        let s_sort_ty = self.infer_type_fast(s_ty_w)?;
        let struct_sort = self.ensure_sort_of_ty(s_sort_ty)?;
        if self.levels.is_always_nonzero(struct_sort) {
            return Ok(true);
        }
        let mut params = Vec::new();
        let head = self.exprs.unfold_apps(s_ty_w, &mut params);
        let ExprKind::Const(_, ind_us_sl) = self.exprs.kind(head) else {
            return Ok(false);
        };
        let mut ctor_ty = self.inst_const_ty(ctor_name, ind_us_sl)?;
        for param in params {
            let w = self.whnf(ctor_ty)?;
            let Some((_, next_ty)) = self.exprs.open_pi_body(w, param) else {
                return Ok(false);
            };
            ctor_ty = next_ty;
        }
        let dummy_zero = self.exprs.mk_sort(&self.levels, LevelArena::ZERO);
        for j in 0..num_fields {
            let w = self.whnf(ctor_ty)?;
            let Some((pi_inner, dom, raw_body, pi_env)) = self.exprs.as_pi(w) else {
                return Ok(false);
            };
            let dom_ty = self.infer_type_fast(dom)?;
            let dom_sort = self.ensure_sort_of_ty(dom_ty)?;
            if !self.levels.is_zero(dom_sort) {
                return Ok(false);
            }
            if j + 1 < num_fields {
                let pj = if self.exprs.has_loose_bvar(raw_body, 0) {
                    self.exprs.mk_proj(struct_name, j, s_expr)
                } else {
                    dummy_zero
                };
                ctor_ty = self
                    .exprs
                    .mk_subst_peeled(raw_body, pi_inner, pi_env, &[pj]);
            }
        }
        Ok(true)
    }

    fn as_struct_ctor_app(&mut self, e: ExprId) -> Option<(NameId, NameId, u32, u32)> {
        let (head, arity) = self.exprs.app_head_and_arity(e);
        let ExprKind::Const(ctor_name, _) = self.exprs.kind(head) else {
            return None;
        };
        let ctor_info = self.visible_const(ctor_name)?;
        let DeclKind::Constructor {
            induct,
            num_params,
            num_fields,
            ..
        } = ctor_info.kind
        else {
            return None;
        };
        if arity != (num_params + num_fields) as usize {
            return None;
        }
        let ind_info = self.visible_const(induct)?;
        let DeclKind::Inductive {
            num_params: ip,
            num_indices: 0,
            ref ctors,
            is_rec: false,
            ..
        } = ind_info.kind
        else {
            return None;
        };
        if ip == num_params && ctors.len() == 1 && ctors[0] == ctor_name {
            Some((induct, ctor_name, num_params, num_fields))
        } else {
            None
        }
    }

    fn try_eta_struct_fields(
        &mut self,
        expected_ctor: NameId,
        expected_nfields: u32,
        major_w: ExprId,
    ) -> Result<Option<Vec<ExprId>>, KernelError> {
        let (mh, _) = self.exprs.app_head_and_arity(major_w);
        if let ExprKind::Const(cname, _) = self.exprs.kind(mh)
            && let Some(ci) = self.visible_const(cname)
            && matches!(ci.kind, DeclKind::Constructor { .. })
        {
            return Ok(None);
        }
        let m_ty = self.infer_type_fast(major_w)?;
        let m_ty_w = self.whnf(m_ty)?;
        let (th, t_arity) = self.exprs.app_head_and_arity(m_ty_w);
        let ExprKind::Const(ind_name, _) = self.exprs.kind(th) else {
            return Ok(None);
        };
        let Some(ind_info) = self.visible_const(ind_name) else {
            return Ok(None);
        };
        let DeclKind::Inductive {
            num_params,
            num_indices,
            ref ctors,
            is_rec,
            ..
        } = ind_info.kind
        else {
            return Ok(None);
        };
        if is_rec
            || num_indices != 0
            || ctors.len() != 1
            || ctors[0] != expected_ctor
            || t_arity != num_params as usize
        {
            return Ok(None);
        }
        if self.is_prop_type(m_ty_w)? {
            return Ok(None);
        }
        if expected_nfields > 0 {
            match self.check_struct_projs_prop_rule(
                ind_name,
                expected_ctor,
                m_ty_w,
                expected_nfields,
                major_w,
            ) {
                Ok(true) => {}
                Ok(false) => return Ok(None),
                Err(err) if self.spec_exhausted => return Err(err),
                Err(_) => return Ok(None),
            }
        }
        let mut projs = Vec::with_capacity(expected_nfields as usize);
        for i in 0..expected_nfields {
            projs.push(self.exprs.mk_proj(ind_name, i, major_w));
        }
        Ok(Some(projs))
    }

    /// Decides definitional equality on verified well-typed terms (`isDefEq`).
    #[inline]
    pub fn is_def_eq(&mut self, root_t: ExprId, root_s: ExprId) -> Result<bool, KernelError> {
        self.is_def_eq_typed(root_t, root_s)
    }

    /// Typed definitional equality (`u, v` both well-typed): enables proof irrelevance
    /// (`Sort 0` O(1) short-circuit and `irrelevance-refutes` O(1) refutation).
    #[inline]
    pub fn is_def_eq_typed(&mut self, root_t: ExprId, root_s: ExprId) -> Result<bool, KernelError> {
        self.is_def_eq_entry(root_t, root_s, true)
    }

    /// Raw structural/computational definitional equality without proof irrelevance:
    /// required for unverified recursor/inductive signature schemas (`rec-type-proof-irrel`).
    #[inline]
    pub fn is_def_eq_raw(&mut self, root_t: ExprId, root_s: ExprId) -> Result<bool, KernelError> {
        self.is_def_eq_entry(root_t, root_s, false)
    }

    #[inline]
    fn equiv_cached(&mut self, a: ExprId, b: ExprId, typed_mode: bool) -> bool {
        let pair = if a <= b { (a, b) } else { (b, a) };
        if self.exprs.has_fvar(a) || self.exprs.has_fvar(b) {
            self.open_raw_equiv.contains(&pair)
                || (typed_mode && self.open_typed_equiv.contains(&pair))
        } else {
            if let Some(&dep) = self.closed_raw_equiv.get(&pair)
                && dep <= self.order_ceiling
            {
                self.max_dep_order = self.max_dep_order.max(dep);
                return true;
            }
            if typed_mode
                && let Some(&dep) = self.closed_typed_equiv.get(&pair)
                && dep <= self.order_ceiling
            {
                self.max_dep_order = self.max_dep_order.max(dep);
                return true;
            }
            false
        }
    }

    #[inline]
    fn record_equiv(&mut self, a: ExprId, b: ExprId, typed_mode: bool, used_dep: u32) {
        if a == b {
            return;
        }
        let pair = if a <= b { (a, b) } else { (b, a) };
        if self.exprs.has_fvar(a) || self.exprs.has_fvar(b) {
            if typed_mode {
                if self.open_typed_equiv.len() >= 262_144 {
                    self.open_typed_equiv.clear();
                }
                self.open_typed_equiv.insert(pair);
            } else {
                if self.open_raw_equiv.len() >= 262_144 {
                    self.open_raw_equiv.clear();
                }
                self.open_raw_equiv.insert(pair);
            }
        } else if typed_mode {
            self.closed_typed_equiv.insert(pair, used_dep);
        } else {
            self.closed_raw_equiv.insert(pair, used_dep);
        }
    }

    #[inline]
    fn inequiv_cached(&mut self, a: ExprId, b: ExprId, typed_mode: bool) -> bool {
        if !typed_mode {
            return false;
        }
        let pair = if a <= b { (a, b) } else { (b, a) };
        if self.exprs.has_fvar(a) || self.exprs.has_fvar(b) {
            self.open_inequiv.contains(&pair)
        } else if let Some(&dep) = self.closed_inequiv.get(&pair)
            && dep <= self.order_ceiling
        {
            self.max_dep_order = self.max_dep_order.max(dep);
            true
        } else {
            false
        }
    }

    #[inline]
    fn record_inequiv(&mut self, a: ExprId, b: ExprId, typed_mode: bool, used_dep: u32) {
        if !typed_mode || self.spec_exhausted || self.spec_fuel.is_some() {
            return;
        }
        let pair = if a <= b { (a, b) } else { (b, a) };
        if self.exprs.has_fvar(a) || self.exprs.has_fvar(b) {
            if self.open_inequiv.len() >= 262_144 {
                self.open_inequiv.clear();
            }
            self.open_inequiv.insert(pair);
        } else {
            self.closed_inequiv.insert(pair, used_dep);
        }
    }

    fn is_def_eq_entry(
        &mut self,
        root_t: ExprId,
        root_s: ExprId,
        typed_mode: bool,
    ) -> Result<bool, KernelError> {
        if root_t == root_s || self.equiv_cached(root_t, root_s, typed_mode) {
            return Ok(true);
        }
        if self.inequiv_cached(root_t, root_s, typed_mode) {
            return Ok(false);
        }
        if self.cross_depth >= MAX_CROSS_DEPTH {
            if self.spec_fuel.is_some() {
                self.spec_exhausted = true;
                return Err(KernelError::new(None, "__spec_budget__"));
            }
            return Err(KernelError::new(
                None,
                "maximum kernel definitional equality nesting depth exceeded",
            ));
        }
        let prev_dep = self.max_dep_order;
        self.max_dep_order = 0;
        self.cross_depth += 1;
        let res = self.is_def_eq_worklist(root_t, root_s, typed_mode);
        self.cross_depth -= 1;
        let used_dep = self.max_dep_order;
        self.max_dep_order = prev_dep.max(used_dep);
        match res {
            Ok(true) => self.record_equiv(root_t, root_s, typed_mode, used_dep),
            Ok(false) => self.record_inequiv(root_t, root_s, typed_mode, used_dep),
            Err(_) => {}
        }
        res
    }

    fn is_bool_true_expr(&self, e: ExprId) -> bool {
        self.env.bool_verified
            && matches!(self.exprs.kind(e), ExprKind::Const(c, sl) if c == self.env.wk.bool_true && sl.is_empty())
    }

    fn is_def_eq_worklist(
        &mut self,
        root_t: ExprId,
        root_s: ExprId,
        typed_mode: bool,
    ) -> Result<bool, KernelError> {
        let mut todo: Vec<(ExprId, ExprId)> = vec![(root_t, root_s)];
        let mut memo_frames: Vec<(usize, ExprId, ExprId, u32)> = Vec::new();
        loop {
            while let Some(&(target_len, mt, ms, prev_dep)) = memo_frames.last() {
                if todo.len() == target_len {
                    memo_frames.pop();
                    let used = self.max_dep_order;
                    self.max_dep_order = prev_dep.max(used);
                    self.record_equiv(mt, ms, typed_mode, used);
                } else {
                    break;
                }
            }
            let Some((t, s)) = todo.pop() else {
                break;
            };
            self.tick_spec_fuel()?;
            if t == s || self.equiv_cached(t, s, typed_mode) {
                continue;
            }
            if self.inequiv_cached(t, s, typed_mode) {
                return Ok(false);
            }
            if self.spec_fuel.is_none() && self.env.bool_verified {
                if self.is_bool_true_expr(s) && !self.exprs.has_fvar(t) {
                    let pd = self.max_dep_order;
                    self.max_dep_order = 0;
                    let tw = self.whnf(t)?;
                    let used = self.max_dep_order;
                    self.max_dep_order = pd.max(used);
                    if self.is_bool_true_expr(tw) {
                        self.record_equiv(t, s, typed_mode, used);
                        continue;
                    }
                }
                if self.is_bool_true_expr(t) && !self.exprs.has_fvar(s) {
                    let pd = self.max_dep_order;
                    self.max_dep_order = 0;
                    let sw = self.whnf(s)?;
                    let used = self.max_dep_order;
                    self.max_dep_order = pd.max(used);
                    if self.is_bool_true_expr(sw) {
                        self.record_equiv(t, s, typed_mode, used);
                        continue;
                    }
                }
            }
            if typed_mode {
                let pd = self.max_dep_order;
                self.max_dep_order = 0;
                let pi = self.check_proof_irrel(t, s)?;
                let used = self.max_dep_order;
                self.max_dep_order = pd.max(used);
                match pi {
                    Some(true) => {
                        self.record_equiv(t, s, true, used);
                        continue;
                    }
                    Some(false) => {
                        self.record_inequiv(t, s, true, used);
                        return Ok(false);
                    }
                    None => {}
                }
            }
            let base_len = todo.len();
            let pd = self.max_dep_order;
            self.max_dep_order = 0;
            if !self.is_def_eq_step(t, s, typed_mode, &mut todo)? {
                let used = self.max_dep_order;
                self.max_dep_order = pd.max(used);
                self.record_inequiv(t, s, typed_mode, used);
                return Ok(false);
            }
            if todo.len() == base_len {
                let used = self.max_dep_order;
                self.max_dep_order = pd.max(used);
                self.record_equiv(t, s, typed_mode, used);
            } else {
                memo_frames.push((base_len, t, s, pd));
            }
        }
        Ok(true)
    }

    fn sig_statically_not_proof(&self, mut cur_ty: ExprId, nargs: usize) -> bool {
        for _ in 0..nargs {
            let ExprKind::Pi(_, _, _, body) = self.exprs.kind(cur_ty) else {
                return false;
            };
            cur_ty = body;
        }
        if matches!(self.exprs.kind(cur_ty), ExprKind::Sort(_)) {
            return true;
        }
        let (t_head, t_nargs) = self.exprs.app_head_and_arity(cur_ty);
        if let ExprKind::Const(tn, _) = self.exprs.kind(t_head)
            && let Some(tinfo) = self.env.get_visible(tn, self.order_ceiling)
        {
            let mut sort_ty = tinfo.ty;
            for _ in 0..t_nargs {
                let ExprKind::Pi(_, _, _, body) = self.exprs.kind(sort_ty) else {
                    return false;
                };
                sort_ty = body;
            }
            if let ExprKind::Sort(u) = self.exprs.kind(sort_ty) {
                return self.levels.is_always_nonzero(u);
            }
        }
        false
    }

    fn statically_not_proof(&self, e: ExprId) -> bool {
        let (raw_e, _) = match self.exprs.kind(e) {
            ExprKind::Subst(inner, env_id) => (inner, env_id),
            _ => (e, EMPTY_ENV),
        };
        let (head, nargs) = self.exprs.app_head_and_arity(raw_e);
        match self.exprs.kind(head) {
            ExprKind::Sort(_)
            | ExprKind::Pi(_, _, _, _)
            | ExprKind::NatVal(_)
            | ExprKind::StrVal(_) => nargs == 0,
            ExprKind::Const(cname, _) => self
                .env
                .get_visible(cname, self.order_ceiling)
                .is_some_and(|info| self.sig_statically_not_proof(info.ty, nargs)),
            ExprKind::FVar(fv) => self.sig_statically_not_proof(self.local_decl(fv).ty, nargs),
            _ => false,
        }
    }

    /// Returns `Some(true)` if `t, s` inhabit equivalent `Prop`s, `Some(false)` if one inhabits
    /// a `Prop` that is definitionally distinct from the other's type (`irrelevance-refutes`),
    /// or `None` if neither is a `Prop` proof.
    fn check_proof_irrel(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        let t_not_proof = self.statically_not_proof(t);
        let s_not_proof = self.statically_not_proof(s);
        if t_not_proof && s_not_proof {
            return Ok(None);
        }
        if !t_not_proof {
            let ty_t = self.infer_type_fast(t)?;
            if self.is_prop_type(ty_t)? {
                if s_not_proof {
                    return Ok(Some(false));
                }
                let ty_s = self.infer_type_fast(s)?;
                return Ok(Some(self.is_def_eq_typed(ty_t, ty_s)?));
            }
            if !s_not_proof {
                let ty_s = self.infer_type_fast(s)?;
                if self.is_prop_type(ty_s)? {
                    return Ok(Some(false));
                }
            }
            return Ok(None);
        }
        let ty_s = self.infer_type_fast(s)?;
        if self.is_prop_type(ty_s)? {
            return Ok(Some(false));
        }
        Ok(None)
    }

    fn is_nat_val_or_ctor(&self, e: ExprId) -> bool {
        match self.exprs.kind(e) {
            ExprKind::NatVal(_) => true,
            ExprKind::Const(cn, sl) => cn == self.env.wk.nat_zero && sl.is_empty(),
            ExprKind::App(f, _) => {
                matches!(self.exprs.kind(f), ExprKind::Const(cn, sl) if cn == self.env.wk.nat_succ && sl.is_empty())
            }
            _ => false,
        }
    }

    fn def_height(&self, e: ExprId) -> Option<(bool, u32, bool)> {
        let raw = match self.exprs.kind(e) {
            ExprKind::Subst(inner, _) => inner,
            _ => e,
        };
        let (head, arity) = self.exprs.app_head_and_arity(raw);
        let ExprKind::Const(cname, _) = self.exprs.kind(head) else {
            return None;
        };
        let info = self.env.get_visible(cname, self.order_ceiling)?;
        let DeclKind::Def {
            value: Some(_),
            reducibility,
        } = info.kind
        else {
            return None;
        };
        let wk = &self.env.wk;
        let is_nat_op = self.env.nat_verified
            && arity == 2
            && (self.is_nat_arith_bin(cname) || cname == wk.nat_beq || cname == wk.nat_ble);
        match reducibility {
            Reducibility::Abbrev => Some((false, u32::MAX, is_nat_op)),
            Reducibility::Regular(h) => Some((true, h.saturating_add(1), is_nat_op)),
            Reducibility::Opaque => Some((true, 0, is_nat_op)),
        }
    }

    fn unfold_definition_once(&mut self, e: ExprId) -> Result<Option<ExprId>, KernelError> {
        self.tick_spec_fuel()?;
        let mut args = Vec::new();
        let head = self.exprs.unfold_apps(e, &mut args);
        let ExprKind::Const(cname, sl) = self.exprs.kind(head) else {
            return Ok(None);
        };
        let Some(def_body) = self.inst_const_def_body(cname, sl) else {
            return Ok(None);
        };
        let applied = self.exprs.mk_app_beta(def_body, &args);
        Ok(Some(self.whnf_core(applied)?))
    }

    fn is_eliminator_head(&self, e: ExprId) -> bool {
        let raw = match self.exprs.kind(e) {
            ExprKind::Subst(inner, _) => inner,
            _ => e,
        };
        let (head, arity) = self.exprs.app_head_and_arity(raw);
        if arity == 0 {
            return false;
        }
        if let ExprKind::Const(cname, _) = self.exprs.kind(head)
            && let Some(info) = self.env.get_visible(cname, self.order_ceiling)
        {
            matches!(
                info.kind,
                DeclKind::Recursor { .. } | DeclKind::Quot(QuotKind::Lift | QuotKind::Ind)
            )
        } else {
            false
        }
    }

    fn is_def_eq_step(
        &mut self,
        mut t: ExprId,
        mut s: ExprId,
        typed_mode: bool,
        todo: &mut Vec<(ExprId, ExprId)>,
    ) -> Result<bool, KernelError> {
        let orig_t = t;
        let orig_s = s;
        if self.is_eliminator_head(t)
            && self.is_eliminator_head(s)
            && self.try_same_const_congr(t, s, typed_mode, Some(256))?
        {
            let d = self.max_dep_order;
            self.record_equiv(orig_t, orig_s, typed_mode, d);
            return Ok(true);
        }

        let mut past: Vec<(bool, ExprId, ExprId)> = Vec::new();
        let mut delta_steps = 0u32;

        loop {
            self.tick_spec_fuel()?;
            if t == s || self.equiv_cached(t, s, typed_mode) {
                let d = self.max_dep_order;
                self.record_equiv(orig_t, orig_s, typed_mode, d);
                return Ok(true);
            }
            if self.same_subst_raw_equiv(t, s) {
                let d = self.max_dep_order;
                self.record_equiv(t, s, false, d);
                self.record_equiv(orig_t, orig_s, typed_mode, d);
                return Ok(true);
            }
            t = self.whnf_core(t)?;
            s = self.whnf_core(s)?;
            if t == s || self.equiv_cached(t, s, typed_mode) {
                let d = self.max_dep_order;
                self.record_equiv(orig_t, orig_s, typed_mode, d);
                return Ok(true);
            }
            if self.same_subst_raw_equiv(t, s) {
                let d = self.max_dep_order;
                self.record_equiv(t, s, false, d);
                self.record_equiv(orig_t, orig_s, typed_mode, d);
                return Ok(true);
            }
            if !past.is_empty() && self.met_past(t, s, typed_mode, &past)? {
                let d = self.max_dep_order;
                self.record_equiv(orig_t, orig_s, typed_mode, d);
                return Ok(true);
            }

            if let (ExprKind::Sort(u), ExprKind::Sort(v)) = (self.exprs.kind(t), self.exprs.kind(s))
            {
                return Ok(self.levels.eq_level(u, v));
            }
            if self.exprs.is_pi(t) && self.exprs.is_pi(s) {
                let (p1, d1, b1, e1) = self.exprs.as_pi(t).expect("pi");
                let (p2, d2, b2, e2) = self.exprs.as_pi(s).expect("pi");
                let fv_e = self.push_local(d1, None);
                let ob1 = self.exprs.mk_subst_peeled(b1, p1, e1, &[fv_e]);
                let ob2 = self.exprs.mk_subst_peeled(b2, p2, e2, &[fv_e]);
                todo.push((ob1, ob2));
                todo.push((d1, d2));
                return Ok(true);
            }
            if self.exprs.is_lam(t) && self.exprs.is_lam(s) {
                let (l1, d1, b1, e1) = self.exprs.as_lam(t).expect("lam");
                let (l2, d2, b2, e2) = self.exprs.as_lam(s).expect("lam");
                let fv_e = self.push_local(d1, None);
                let ob1 = self.exprs.mk_subst_peeled(b1, l1, e1, &[fv_e]);
                let ob2 = self.exprs.mk_subst_peeled(b2, l2, e2, &[fv_e]);
                todo.push((ob1, ob2));
                todo.push((d1, d2));
                return Ok(true);
            }

            if let Some(eq_lit) = self.try_lit_def_eq(t, s, todo)? {
                return Ok(eq_lit);
            }

            let ht = self.def_height(t);
            let hs = self.def_height(s);
            let try_congr = match (ht, hs) {
                (Some((true, h1, _)), Some((true, h2, _))) if h1 == h2 => Some(4096u32),
                (Some((false, _, _)), Some((false, _, _)))
                    if self.exprs.app_head_and_arity(t).1 <= 3 || self.is_small_head_def(t) =>
                {
                    Some(2048u32)
                }
                _ => None,
            };
            if let Some(budget) = try_congr
                && self.try_same_const_congr(t, s, typed_mode, Some(budget))?
            {
                let d = self.max_dep_order;
                self.record_equiv(t, s, typed_mode, d);
                self.record_equiv(orig_t, orig_s, typed_mode, d);
                return Ok(true);
            }
            if self.env.nat_verified && !self.exprs.has_fvar(t) && !self.exprs.has_fvar(s) {
                let t_nat_side = matches!(ht, Some((_, _, true))) || self.is_nat_val_or_ctor(t);
                let s_nat_side = matches!(hs, Some((_, _, true))) || self.is_nat_val_or_ctor(s);
                let ctor_vs_def = self.is_nat_val_or_ctor(t) != self.is_nat_val_or_ctor(s);
                let deep_nat =
                    delta_steps >= NAT_LAZY_DELTA_BUDGET || (ctor_vs_def && delta_steps >= 1);
                if ((t_nat_side
                    && s_nat_side
                    && (matches!(ht, Some((_, _, true))) || matches!(hs, Some((_, _, true)))))
                    || ((t_nat_side || s_nat_side) && deep_nat))
                    && let (Some(nt), Some(ns)) = (
                        self.eval_nat_val(t, deep_nat),
                        self.eval_nat_val(s, deep_nat),
                    )
                {
                    return Ok(nt == ns);
                }
            }
            if ht.is_some() || hs.is_some() {
                let mut progressed = false;
                match (ht, hs) {
                    (Some((_, h1, t_nat)), Some((_, h2, s_nat))) => {
                        if t_nat && !s_nat {
                            if let Some(ns) = self.unfold_definition_once(s)? {
                                Self::push_past(&mut past, true, s, t);
                                s = ns;
                                progressed = true;
                            }
                        } else if (s_nat && !t_nat) || h1 > h2 {
                            if let Some(nt) = self.unfold_definition_once(t)? {
                                Self::push_past(&mut past, false, t, s);
                                t = nt;
                                progressed = true;
                            }
                        } else if h2 > h1 {
                            if let Some(ns) = self.unfold_definition_once(s)? {
                                Self::push_past(&mut past, true, s, t);
                                s = ns;
                                progressed = true;
                            }
                        } else {
                            let old_t = t;
                            let old_s = s;
                            if let Some(nt) = self.unfold_definition_once(t)? {
                                Self::push_past(&mut past, false, old_t, old_s);
                                t = nt;
                                progressed = true;
                            }
                            if let Some(ns) = self.unfold_definition_once(s)? {
                                Self::push_past(&mut past, true, old_s, old_t);
                                s = ns;
                                progressed = true;
                            }
                        }
                    }
                    (Some(_), None) => {
                        if let Some(nt) = self.unfold_definition_once(t)? {
                            Self::push_past(&mut past, false, t, s);
                            t = nt;
                            progressed = true;
                        }
                    }
                    (None, Some(_)) => {
                        if let Some(ns) = self.unfold_definition_once(s)? {
                            Self::push_past(&mut past, true, s, t);
                            s = ns;
                            progressed = true;
                        }
                    }
                    (None, None) => unreachable!(),
                }
                if progressed {
                    delta_steps += 1;
                    continue;
                }
            }

            if self.try_rigid_congr(t, s, todo) {
                return Ok(true);
            }
            if self.exprs.is_lam(t) && !self.exprs.is_lam(s) {
                return self.try_fun_eta(t, s, todo);
            }
            if !self.exprs.is_lam(t) && self.exprs.is_lam(s) {
                return self.try_fun_eta(s, t, todo);
            }
            if self.try_struct_eta(t, s, typed_mode, todo)? {
                return Ok(true);
            }
            return Ok(false);
        }
    }

    fn try_lit_def_eq(
        &mut self,
        t: ExprId,
        s: ExprId,
        todo: &mut Vec<(ExprId, ExprId)>,
    ) -> Result<Option<bool>, KernelError> {
        match (self.exprs.kind(t), self.exprs.kind(s)) {
            (ExprKind::NatVal(a), ExprKind::NatVal(b)) => {
                return Ok(Some(a == b || self.exprs.nat(a) == self.exprs.nat(b)));
            }
            (ExprKind::StrVal(a), ExprKind::StrVal(b)) => {
                return Ok(Some(a == b || self.exprs.string(a) == self.exprs.string(b)));
            }
            (ExprKind::NatVal(a), _) => {
                let na = self.exprs.nat(a).clone();
                if let Some(eq) = self.match_nat_lit_ctor(&na, s, todo) {
                    return Ok(Some(eq));
                }
            }
            (_, ExprKind::NatVal(b)) => {
                let nb = self.exprs.nat(b).clone();
                if let Some(eq) = self.match_nat_lit_ctor(&nb, t, todo) {
                    return Ok(Some(eq));
                }
            }
            _ => {}
        }
        if let ExprKind::StrVal(sid) = self.exprs.kind(t)
            && self.def_height(s).is_none()
            && let Some(te) = self.expand_str_lit_raw(sid)
        {
            todo.push((te, s));
            return Ok(Some(true));
        }
        if let ExprKind::StrVal(sid) = self.exprs.kind(s)
            && self.def_height(t).is_none()
            && let Some(se) = self.expand_str_lit_raw(sid)
        {
            todo.push((t, se));
            return Ok(Some(true));
        }
        Ok(None)
    }

    fn match_nat_lit_ctor(
        &mut self,
        n: &NatLit,
        other: ExprId,
        todo: &mut Vec<(ExprId, ExprId)>,
    ) -> Option<bool> {
        if !self.env.nat_verified {
            return None;
        }
        let mut args = Vec::new();
        let head = self.exprs.unfold_apps(other, &mut args);
        let ExprKind::Const(cname, sl) = self.exprs.kind(head) else {
            return None;
        };
        if !sl.is_empty() {
            return None;
        }
        if cname == self.env.wk.nat_zero && args.is_empty() {
            return Some(n.is_zero());
        }
        if cname == self.env.wk.nat_succ && args.len() == 1 {
            if let Some(pred) = n.pred_checked() {
                let pv = self.exprs.intern_nat(pred);
                todo.push((pv, args[0]));
                return Some(true);
            }
            return Some(false);
        }
        None
    }

    #[inline]
    fn push_past(past: &mut Vec<(bool, ExprId, ExprId)>, was_rhs: bool, v: ExprId, other: ExprId) {
        if past.len() >= 16 {
            past.remove(0);
        }
        past.push((was_rhs, v, other));
    }

    fn same_const_head_arity(&self, a: ExprId, b: ExprId) -> bool {
        let (h1, k1) = self.exprs.app_head_and_arity(a);
        let (h2, k2) = self.exprs.app_head_and_arity(b);
        if k1 == 0 || k1 != k2 {
            return false;
        }
        matches!(
            (self.exprs.kind(h1), self.exprs.kind(h2)),
            (ExprKind::Const(c1, _), ExprKind::Const(c2, _)) if c1 == c2
        )
    }

    fn met_past(
        &mut self,
        t: ExprId,
        s: ExprId,
        typed_mode: bool,
        past: &[(bool, ExprId, ExprId)],
    ) -> Result<bool, KernelError> {
        for &(was_rhs, prev, other_at_push) in past.iter().rev() {
            let cur = if was_rhs { t } else { s };
            if cur == other_at_push {
                continue;
            }
            if cur == prev
                || (self.spec_depth == 0
                    && self.same_const_head_arity(cur, prev)
                    && self.try_same_const_congr(cur, prev, typed_mode, Some(16384))?)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn is_small_head_def(&self, e: ExprId) -> bool {
        let raw = match self.exprs.kind(e) {
            ExprKind::Subst(inner, _) => inner,
            _ => e,
        };
        let (head, arity) = self.exprs.app_head_and_arity(raw);
        arity > 0
            && matches!(self.exprs.kind(head), ExprKind::Const(cn, _) if self.small_delta_body(cn, arity))
    }

    fn small_delta_body(&self, cname: NameId, nargs: usize) -> bool {
        let Some(info) = self.env.get_visible(cname, self.order_ceiling) else {
            return false;
        };
        let DeclKind::Def {
            value: Some(mut body),
            ..
        } = info.kind
        else {
            return false;
        };
        for _ in 0..nargs {
            let ExprKind::Lam(_, _, _, next) = self.exprs.kind(body) else {
                break;
            };
            body = next;
        }
        let mut head = body;
        while let ExprKind::App(f, _) | ExprKind::Proj(_, _, f) = self.exprs.kind(head) {
            head = f;
        }
        if !matches!(self.exprs.kind(head), ExprKind::BVar(_)) {
            return false;
        }
        let mut budget = 8usize;
        let mut stack = vec![body];
        while let Some(cur) = stack.pop() {
            if budget == 0 {
                return false;
            }
            budget -= 1;
            match self.exprs.kind(cur) {
                ExprKind::App(f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                ExprKind::Proj(_, _, inner) => stack.push(inner),
                ExprKind::Lam(_, _, _, _)
                | ExprKind::Pi(_, _, _, _)
                | ExprKind::Let(_, _, _, _) => {
                    return false;
                }
                _ => {}
            }
        }
        true
    }

    fn relevant_arg_mask(&mut self, cname: NameId, count: usize) -> Vec<bool> {
        let key = (cname, count as u32);
        if let Some(m) = self.arg_mask_cache.get(&key) {
            return m.clone();
        }
        let mut mask = vec![true; count];
        let wk = &self.env.wk;
        let is_nat_prim = cname == wk.nat_succ
            || self.is_nat_arith_bin(cname)
            || cname == wk.nat_beq
            || cname == wk.nat_ble;
        if !is_nat_prim
            && let Some(info) = self.env.get_visible(cname, self.order_ceiling)
            && let DeclKind::Def {
                value: Some(mut body),
                ..
            } = info.kind
        {
            let mut consumed = 0usize;
            while consumed < count {
                if let ExprKind::Lam(_, _, _, next) = self.exprs.kind(body) {
                    body = next;
                    consumed += 1;
                } else {
                    break;
                }
            }
            for (i, slot) in mask.iter_mut().take(consumed).enumerate() {
                *slot = self.exprs.has_loose_bvar(body, (consumed - 1 - i) as u32);
            }
        }
        self.arg_mask_cache.insert(key, mask.clone());
        mask
    }

    fn levels_eq_slices(&mut self, sl1: BankSlice<LevelId>, sl2: BankSlice<LevelId>) -> bool {
        if sl1 == sl2 {
            return true;
        }
        let us1 = self.exprs.level_slice(sl1);
        let us2 = self.exprs.level_slice(sl2);
        if us1.len() != us2.len() {
            return false;
        }
        let v1: Vec<LevelId> = us1.to_vec();
        let v2: Vec<LevelId> = us2.to_vec();
        v1.into_iter()
            .zip(v2)
            .all(|(a, b)| self.levels.eq_level(a, b))
    }

    #[inline]
    fn same_subst_raw_equiv(&mut self, t: ExprId, s: ExprId) -> bool {
        let (ExprKind::Subst(i1, e1), ExprKind::Subst(i2, e2)) =
            (self.exprs.kind(t), self.exprs.kind(s))
        else {
            return false;
        };
        if i1 != i2 {
            return false;
        }
        if e1 == e2 {
            return true;
        }
        let s1: Vec<ExprId> = self.exprs.env_slice(e1).to_vec();
        let s2: Vec<ExprId> = self.exprs.env_slice(e2).to_vec();
        s1.len() == s2.len()
            && s1
                .into_iter()
                .zip(s2)
                .all(|(v1, v2)| v1 == v2 || self.equiv_cached(v1, v2, false))
    }

    fn try_same_const_congr(
        &mut self,
        t: ExprId,
        s: ExprId,
        typed_mode: bool,
        pass2_fuel: Option<u32>,
    ) -> Result<bool, KernelError> {
        let outer_fuel = self.spec_fuel;
        if self.spec_depth >= MAX_SPEC_DEPTH {
            return Ok(false);
        }
        let pair = if t <= s { (t, s) } else { (s, t) };
        if self.probe_fail_cache.contains(&pair) {
            return Ok(false);
        }
        let mut at = Vec::new();
        let mut as_ = Vec::new();
        let ht = self.exprs.unfold_apps(t, &mut at);
        let hs = self.exprs.unfold_apps(s, &mut as_);
        if at.is_empty() || at.len() != as_.len() {
            return Ok(false);
        }
        let (ExprKind::Const(n1, sl1), ExprKind::Const(n2, sl2)) =
            (self.exprs.kind(ht), self.exprs.kind(hs))
        else {
            return Ok(false);
        };
        if n1 != n2 || !self.levels_eq_slices(sl1, sl2) {
            return Ok(false);
        }

        let mask = self.relevant_arg_mask(n1, at.len());
        let is_small = self.small_delta_body(n1, at.len());
        let mut done = vec![false; at.len()];
        for (i, (&a1, &a2)) in at.iter().zip(as_.iter()).enumerate() {
            if !mask[i] || a1 == a2 || self.equiv_cached(a1, a2, typed_mode) {
                done[i] = true;
            } else if self.inequiv_cached(a1, a2, typed_mode) {
                if self.probe_fail_cache.len() >= 262_144 {
                    self.probe_fail_cache.clear();
                }
                self.probe_fail_cache.insert(pair);
                return Ok(false);
            }
        }

        let unsettled = done.iter().filter(|&&d| !d).count();
        if unsettled == 0 {
            return Ok(true);
        }
        if outer_fuel.is_some() && self.spec_depth >= 3 && unsettled > 1 {
            return Ok(false);
        }

        if outer_fuel.is_none() {
            let need_sweep = is_small || unsettled > 1;
            if need_sweep {
                self.spec_depth += 1;
                for (i, (&a1, &a2)) in at.iter().zip(as_.iter()).enumerate() {
                    if done[i] {
                        continue;
                    }
                    self.spec_fuel = Some(48);
                    self.spec_exhausted = false;
                    let r = self.is_def_eq_entry(a1, a2, typed_mode);
                    let exhausted = self.spec_exhausted;
                    self.spec_fuel = None;
                    self.spec_exhausted = false;
                    match r {
                        Ok(true) => done[i] = true,
                        Ok(false) => {
                            self.spec_depth -= 1;
                            if self.probe_fail_cache.len() >= 262_144 {
                                self.probe_fail_cache.clear();
                            }
                            self.probe_fail_cache.insert(pair);
                            return Ok(false);
                        }
                        Err(_) if exhausted => {}
                        Err(e) => {
                            self.spec_depth -= 1;
                            return Err(e);
                        }
                    }
                }
                self.spec_depth -= 1;
                if is_small && done.iter().any(|&d| !d) {
                    if self.probe_fail_cache.len() >= 262_144 {
                        self.probe_fail_cache.clear();
                    }
                    self.probe_fail_cache.insert(pair);
                    return Ok(false);
                }
            }
        }

        self.spec_depth += 1;
        let mut all_eq = true;
        let mut fatal_err: Option<KernelError> = None;
        for (i, (&a1, &a2)) in at.iter().zip(as_.iter()).enumerate() {
            if done[i] {
                continue;
            }
            if outer_fuel.is_none() {
                self.spec_fuel = pass2_fuel;
                self.spec_exhausted = false;
            }
            match self.is_def_eq_entry(a1, a2, typed_mode) {
                Ok(true) => {}
                Ok(false) => {
                    all_eq = false;
                    break;
                }
                Err(_) if self.spec_exhausted => {
                    all_eq = false;
                    break;
                }
                Err(e) => {
                    fatal_err = Some(e);
                    break;
                }
            }
        }
        let child_exhausted = self.spec_exhausted;
        if outer_fuel.is_none() {
            self.spec_fuel = None;
            self.spec_exhausted = false;
        }
        self.spec_depth -= 1;
        if let Some(e) = fatal_err {
            return Err(e);
        }
        if !all_eq {
            if self.probe_fail_cache.len() >= 262_144 {
                self.probe_fail_cache.clear();
            }
            self.probe_fail_cache.insert(pair);
            if outer_fuel.is_some() && child_exhausted {
                return Err(KernelError::new(None, "speculative fuel exhausted"));
            }
            return Ok(false);
        }
        Ok(true)
    }

    fn try_rigid_congr(&mut self, t: ExprId, s: ExprId, todo: &mut Vec<(ExprId, ExprId)>) -> bool {
        let mut at = Vec::new();
        let mut as_ = Vec::new();
        let ht = self.exprs.unfold_apps(t, &mut at);
        let hs = self.exprs.unfold_apps(s, &mut as_);
        if at.len() != as_.len() {
            return false;
        }
        match (self.exprs.kind(ht), self.exprs.kind(hs)) {
            (ExprKind::FVar(f1), ExprKind::FVar(f2)) if f1 == f2 => {
                todo.extend(at.into_iter().zip(as_).rev());
                true
            }
            (ExprKind::Const(n1, sl1), ExprKind::Const(n2, sl2))
                if n1 == n2 && self.levels_eq_slices(sl1, sl2) =>
            {
                todo.extend(at.into_iter().zip(as_).rev());
                true
            }
            (ExprKind::Proj(sn1, i1, in1), ExprKind::Proj(sn2, i2, in2))
                if sn1 == sn2 && i1 == i2 =>
            {
                todo.extend(at.into_iter().zip(as_).rev());
                todo.push((in1, in2));
                true
            }
            _ => false,
        }
    }

    fn try_fun_eta(
        &mut self,
        lam: ExprId,
        other: ExprId,
        todo: &mut Vec<(ExprId, ExprId)>,
    ) -> Result<bool, KernelError> {
        let Some((lam_inner, dom, raw_body, lenv)) = self.exprs.as_lam(lam) else {
            return Ok(false);
        };
        let other_ty = self.infer_type_fast(other)?;
        let other_ty_w = self.whnf(other_ty)?;
        let Some((_, other_dom, _, _)) = self.exprs.as_pi(other_ty_w) else {
            return Ok(false);
        };
        let fv_e = self.push_local(dom, None);
        let lhs = self
            .exprs
            .mk_subst_peeled(raw_body, lam_inner, lenv, &[fv_e]);
        let rhs = self.exprs.mk_app(other, fv_e);
        todo.push((lhs, rhs));
        todo.push((dom, other_dom));
        Ok(true)
    }

    fn try_struct_eta(
        &mut self,
        t: ExprId,
        s: ExprId,
        typed_mode: bool,
        todo: &mut Vec<(ExprId, ExprId)>,
    ) -> Result<bool, KernelError> {
        let c_t = self.as_struct_ctor_app(t);
        let c_s = self.as_struct_ctor_app(s);
        if let Some((sname, ctor_name, num_params, num_fields)) = c_s.or(c_t) {
            let (other, other_first, ctor_e) = if c_s.is_some() {
                (t, true, s)
            } else {
                (s, false, t)
            };
            let ty_t = self.infer_type_fast(t)?;
            let ty_s = self.infer_type_fast(s)?;
            let wt = self.whnf(ty_t)?;
            let ws = self.whnf(ty_s)?;
            let (ht, arity_t) = self.exprs.app_head_and_arity(wt);
            let (hs, arity_s) = self.exprs.app_head_and_arity(ws);
            let (ExprKind::Const(n1, _), ExprKind::Const(n2, _)) =
                (self.exprs.kind(ht), self.exprs.kind(hs))
            else {
                return Ok(false);
            };
            if n1 != sname
                || n2 != sname
                || arity_t != num_params as usize
                || arity_s != num_params as usize
            {
                return Ok(false);
            }
            if !typed_mode && self.is_prop_type(wt)? {
                return Ok(false);
            }
            let other_wt = if other_first { wt } else { ws };
            if num_fields > 0 {
                match self
                    .check_struct_projs_prop_rule(sname, ctor_name, other_wt, num_fields, other)
                {
                    Ok(true) => {}
                    Ok(false) => return Ok(false),
                    Err(err) if self.spec_exhausted => return Err(err),
                    Err(_) => return Ok(false),
                }
            }
            if !self.is_def_eq_typed(wt, ws)? {
                return Ok(false);
            }
            let mut c_args = Vec::new();
            self.exprs.unfold_apps(ctor_e, &mut c_args);
            if c_args.len() != (num_params + num_fields) as usize {
                return Ok(false);
            }
            for i in (0..num_fields).rev() {
                let proj_e = self.exprs.mk_proj(sname, i, other);
                let field_e = c_args[(num_params + i) as usize];
                todo.push(if other_first {
                    (proj_e, field_e)
                } else {
                    (field_e, proj_e)
                });
            }
            return Ok(true);
        }

        // Neither side is a constructor application: only 0-field unit-like structures qualify (`is_def_eq_unit_like`).
        let ty_t = self.infer_type_fast(t)?;
        let wt = self.whnf(ty_t)?;
        let (ht, arity_t) = self.exprs.app_head_and_arity(wt);
        let ExprKind::Const(sname, _) = self.exprs.kind(ht) else {
            return Ok(false);
        };
        let Some(ind_info) = self.visible_const(sname) else {
            return Ok(false);
        };
        let DeclKind::Inductive {
            num_params,
            num_indices: 0,
            ref ctors,
            is_rec: false,
            ..
        } = ind_info.kind
        else {
            return Ok(false);
        };
        if ctors.len() != 1 || arity_t != num_params as usize {
            return Ok(false);
        }
        let Some(ctor_info) = self.visible_const(ctors[0]) else {
            return Ok(false);
        };
        if !matches!(ctor_info.kind, DeclKind::Constructor { num_fields: 0, .. }) {
            return Ok(false);
        }
        if !typed_mode && self.is_prop_type(wt)? {
            return Ok(false);
        }
        let ty_s = self.infer_type_fast(s)?;
        let ws = self.whnf(ty_s)?;
        let (hs, arity_s) = self.exprs.app_head_and_arity(ws);
        if !matches!(self.exprs.kind(hs), ExprKind::Const(n2, _) if n2 == sname)
            || arity_s != num_params as usize
        {
            return Ok(false);
        }
        self.is_def_eq_typed(wt, ws)
    }
}
