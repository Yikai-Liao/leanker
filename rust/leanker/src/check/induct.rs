// SPDX-License-Identifier: BSD-2-Clause

//! Mutual and nested inductive declaration staging, deferred parallel verification, and admission.

use stria::{FlatMap, FlatSet};

pub use crate::check::admission::check_and_add_quot;
use crate::check::checker::WorkerTcSession;
use crate::check::induct_nested::{AuxNameSlot, Expansion, auxiliary_slots, restore_nested_rec};
use crate::check::recursor::{
    check_ind_headers_in_tc, compare_recursors, open_binders, synth_recursors_in_tc,
};
use crate::syntax::expr::{ExprId, FVarId};
use crate::syntax::theory::{
    ConstantInfo, DeclKind, Environment, KernelError, RecRule, Safety, WfCache,
};
use crate::syntax::{NameId, intern_name_str};

/// Raw inductive type record parsed from an export stream.
#[derive(Clone, Debug, Default)]
pub struct RawIndType {
    /// Type name.
    pub name: NameId,
    /// Universe parameter names.
    pub level_params: Vec<NameId>,
    /// Declared type expression.
    pub ty: ExprId,
    /// Uniform parameter count.
    pub num_params: u32,
    /// Index parameter count.
    pub num_indices: u32,
    /// Mutual family type names.
    pub all: Vec<NameId>,
    /// Constructor names in declaration order.
    pub ctors: Vec<NameId>,
    /// Number of nested inductive containers eliminated.
    pub num_nested: u32,
    /// Declared recursive flag.
    pub is_rec: bool,
    /// Declared reflexive flag.
    pub is_reflexive: bool,
    /// Declared unsafe flag.
    pub unsafe_decl: bool,
}

/// Raw constructor record parsed from an export stream.
#[derive(Clone, Debug, Default)]
pub struct RawCtor {
    /// Constructor name.
    pub name: NameId,
    /// Universe parameter names.
    pub level_params: Vec<NameId>,
    /// Declared constructor type expression.
    pub ty: ExprId,
    /// Owning inductive type name.
    pub induct: NameId,
    /// Constructor index `0..ctors.len()`.
    pub cidx: u32,
    /// Uniform parameter count.
    pub num_params: u32,
    /// Constructor field count.
    pub num_fields: u32,
    /// Declared unsafe flag.
    pub unsafe_decl: bool,
}

/// Raw recursor record parsed from an export stream.
#[derive(Clone, Debug, Default)]
pub struct RawRec {
    /// Recursor name.
    pub name: NameId,
    /// Universe parameter names (may prepend motive elimination universe).
    pub level_params: Vec<NameId>,
    /// Declared recursor type expression.
    pub ty: ExprId,
    /// Mutual family type names.
    pub all: Vec<NameId>,
    /// Uniform parameter count.
    pub num_params: u32,
    /// Index count for this inductive type.
    pub num_indices: u32,
    /// Number of motives (`types.len() + num_nested_aux`).
    pub num_motives: u32,
    /// Number of minor premises.
    pub num_minors: u32,
    /// Iota reduction rules.
    pub rules: Vec<RecRule>,
    /// K-like reduction flag.
    pub k: bool,
    /// Declared unsafe flag.
    pub unsafe_decl: bool,
}

/// Returns `true` if `names` contains any duplicate [`NameId`].
pub fn has_dup_names(names: &[NameId]) -> bool {
    let mut seen = FlatSet::with_capacity(names.len());
    names.iter().any(|&n| !seen.insert(n))
}

#[derive(Clone, Copy)]
pub(super) struct LocalVar {
    pub(super) fvar: FVarId,
    pub(super) expr: ExprId,
    pub(super) ty: ExprId,
}

/// Verifies a user-defined inductive or structure declaration block, synthesizes its
/// canonical recursor(s), and inserts its types, constructors, and recursors into `env`.
pub fn declare_inductive(
    env: &mut Environment,
    types: Vec<RawIndType>,
    ctors: Vec<RawCtor>,
) -> Result<(), KernelError> {
    add_inductive_impl(env, types, ctors, None)
}

/// Verifies a mutual or nested inductive declaration block and inserts its types,
/// constructors, and recursors into `env`.
pub fn check_and_add_inductive(
    env: &mut Environment,
    types: Vec<RawIndType>,
    ctors: Vec<RawCtor>,
    recs: Vec<RawRec>,
) -> Result<(), KernelError> {
    add_inductive_impl(env, types, ctors, (!recs.is_empty()).then_some(recs))
}

pub(super) type Check<T = ()> = Result<T, KernelError>;

pub(super) fn err(message: impl Into<String>) -> KernelError {
    KernelError::new(None, message)
}
pub(super) fn derr(name: &str, message: impl Into<String>) -> KernelError {
    KernelError::new(Some(name.to_owned()), message)
}

pub(super) fn require(ok: bool, message: &str) -> Check {
    if ok { Ok(()) } else { Err(err(message)) }
}

fn constant(
    name: NameId,
    level_params: &[NameId],
    ty: ExprId,
    unsafe_decl: bool,
    kind: DeclKind,
) -> ConstantInfo {
    ConstantInfo {
        name,
        level_params: level_params.to_vec(),
        ty,
        safety: if unsafe_decl {
            Safety::Unsafe
        } else {
            Safety::Safe
        },
        order_id: 0,
        kind,
    }
}
impl RawIndType {
    pub(super) fn info(&self) -> ConstantInfo {
        constant(
            self.name,
            &self.level_params,
            self.ty,
            self.unsafe_decl,
            DeclKind::Inductive {
                num_params: self.num_params,
                num_indices: self.num_indices,
                ctors: self.ctors.clone(),
                all: self.all.clone(),
                is_rec: self.is_rec,
                is_reflexive: self.is_reflexive,
            },
        )
    }
}
impl RawCtor {
    pub(super) fn info(&self) -> ConstantInfo {
        constant(
            self.name,
            &self.level_params,
            self.ty,
            self.unsafe_decl,
            DeclKind::Constructor {
                induct: self.induct,
                cidx: self.cidx,
                num_params: self.num_params,
                num_fields: self.num_fields,
            },
        )
    }
}
impl RawRec {
    pub(super) fn info(&self) -> ConstantInfo {
        constant(
            self.name,
            &self.level_params,
            self.ty,
            self.unsafe_decl,
            DeclKind::Recursor {
                all: self.all.clone(),
                num_params: self.num_params,
                num_indices: self.num_indices,
                num_motives: self.num_motives,
                num_minors: self.num_minors,
                rules: self.rules.clone(),
                k: self.k,
            },
        )
    }
}

fn prepare_block(
    env: &mut Environment,
    types: Vec<RawIndType>,
    ctors: Vec<RawCtor>,
    recs: Vec<RawRec>,
) -> Check<DeferredInductive> {
    require(!types.is_empty(), "empty inductive declaration")?;
    let lparams = types[0].level_params.clone();
    let unsafe_decl = types[0].unsafe_decl;
    let safety = if unsafe_decl {
        Safety::Unsafe
    } else {
        Safety::Safe
    };
    require(!has_dup_names(&lparams), "duplicate inductive levelParams")?;
    require(
        types.iter().all(|t| t.unsafe_decl == unsafe_decl)
            && ctors.iter().all(|c| c.unsafe_decl == unsafe_decl)
            && recs.iter().all(|r| r.unsafe_decl == unsafe_decl),
        "inconsistent inductive safety flags",
    )?;
    let all: Vec<_> = types.iter().map(|t| t.name).collect();
    let names: Vec<_> = all
        .iter()
        .copied()
        .chain(ctors.iter().map(|c| c.name))
        .chain(recs.iter().map(|r| r.name))
        .collect();
    require(
        !has_dup_names(&names) && names.iter().all(|&n| !env.contains(n)),
        "duplicate declaration name inside inductive block",
    )?;
    require(
        recs.iter().all(|r| !has_dup_names(&r.level_params)),
        "duplicate recursor or levelParams",
    )?;
    let mut ordered_ctors = Vec::with_capacity(ctors.len());
    for t in &types {
        require(
            t.level_params == lparams && t.num_params == types[0].num_params && t.all == all,
            "inconsistent mutual inductive header",
        )?;
        require(
            !has_dup_names(&t.ctors),
            "duplicate constructor in type.ctors",
        )?;
        // Order constructors strictly according to `types[i].ctors`
        for (idx, &name) in t.ctors.iter().enumerate() {
            let c = ctors
                .iter()
                .find(|c| c.name == name)
                .ok_or_else(|| err("missing declared constructor"))?;
            require(
                c.induct == t.name
                    && c.cidx == idx as u32
                    && c.level_params == lparams
                    && c.num_params == t.num_params,
                "constructor metadata mismatch",
            )?;
            ordered_ctors.push(c.clone());
        }
    }
    require(
        ordered_ctors.len() == ctors.len(),
        "orphan constructor in inductive block",
    )?;
    let rec_names_pre = all
        .iter()
        .map(|&n| intern_name_str(&mut env.names, n, "rec"))
        .collect();
    let hint_elim = recs
        .first()
        .filter(|r| r.level_params.len() == lparams.len() + 1)
        .map(|r| r.level_params[0])
        .filter(|u| !lparams.contains(u));
    let fresh_elim_param = hint_elim.unwrap_or_else(|| {
        let mut fresh = "_rec_u".to_owned();
        loop {
            let n = intern_name_str(&mut env.names, 0, &fresh);
            if !lparams.contains(&n) {
                break n;
            }
            fresh.push('_');
        }
    });
    Ok(DeferredInductive {
        order_ceiling: env.len() as u32,
        types,
        ordered_ctors,
        recs,
        lparams,
        safety,
        rec_names_pre,
        fresh_elim_param,
    })
}

fn stage_block(env: &mut Environment, d: &DeferredInductive, cache: &mut WfCache) -> Check {
    for group in [
        d.types.iter().map(RawIndType::info).collect::<Vec<_>>(),
        d.ordered_ctors.iter().map(RawCtor::info).collect(),
        d.recs.iter().map(RawRec::info).collect(),
    ] {
        let ceiling = env.len() as u32;
        for info in &group {
            env.check_expr_wf_monotonic(
                info.ty,
                &info.level_params,
                d.safety,
                ceiling,
                &[],
                cache,
            )?;
        }
        for info in group {
            env.insert(info)?;
        }
    }
    for r in &d.recs {
        for rule in &r.rules {
            env.check_expr_wf_monotonic(
                rule.rhs,
                &r.level_params,
                d.safety,
                env.len() as u32,
                &[],
                cache,
            )?;
        }
    }
    Ok(())
}

fn discard_block(env: &mut Environment, d: &DeferredInductive, flags: (bool, bool)) {
    for n in d
        .types
        .iter()
        .map(|t| t.name)
        .chain(d.ordered_ctors.iter().map(|c| c.name))
        .chain(d.recs.iter().map(|r| r.name))
    {
        env.remove_constant(n);
    }
    (env.nat_verified, env.bool_verified) = flags;
    env.invalidate_tc_cache();
}

fn add_inductive_impl(
    env: &mut Environment,
    types: Vec<RawIndType>,
    ctors: Vec<RawCtor>,
    recs: Option<Vec<RawRec>>,
) -> Check {
    let d = prepare_block(env, types, ctors, recs.unwrap_or_default())?;
    let flags = (env.nat_verified, env.bool_verified);
    let result = (|| {
        stage_block(env, &d, &mut WfCache::new())?;
        let slots = auxiliary_slots(&mut env.names, &d, |n| {
            env.const_idx
                .get(n as usize)
                .is_some_and(|&i| i != u32::MAX)
        });
        let keep_exported_recs = !d.recs.is_empty();
        let prev_bulk = env.exprs.is_bulk_import();
        let scope = keep_exported_recs.then(|| env.exprs.begin_transient_scope());
        let mut worker = Some(WorkerTcSession::new(env));
        let core_res = verify_inductive_core(env, worker.as_mut().unwrap(), &d, &slots);
        if let Some(sc) = scope {
            drop(worker.take());
            env.exprs.end_transient_scope(sc);
        }
        let (recs, detected_rec, detected_refl) = core_res?;
        if let Some(mut w) = worker {
            discard_block(env, &d, flags);
            let mut exprs = w.take_exprs_and_merge_levels(&mut env.levels);
            exprs.set_bulk_import(prev_bulk);
            env.exprs = exprs;
        } else {
            discard_block(env, &d, flags);
        }
        for mut t in d.types.clone() {
            t.is_rec = detected_rec;
            t.is_reflexive = detected_refl;
            env.insert(t.info())?;
        }
        for c in &d.ordered_ctors {
            env.insert(c.info())?;
        }
        for r in &recs {
            env.insert(r.info())?;
        }
        Ok(())
    })();
    if result.is_err() {
        discard_block(env, &d, flags);
    }
    result
}

/// Pre-admitted non-nested inductive block queued for lock-free parallel verification.
#[derive(Clone, Debug)]
pub struct DeferredInductive {
    /// Causal environment visibility ceiling prior to admitting this inductive block.
    pub order_ceiling: u32,
    /// Primary inductive family types.
    pub types: Vec<RawIndType>,
    /// Constructors ordered according to `types[i].ctors`.
    pub ordered_ctors: Vec<RawCtor>,
    /// Exported recursors to match against synthesized canonical recursors.
    pub recs: Vec<RawRec>,
    /// Shared universe parameter list.
    pub lparams: Vec<NameId>,
    /// Block safety level.
    pub safety: Safety,
    /// Pre-interned `<Type>.rec` names.
    pub rec_names_pre: Vec<NameId>,
    /// Pre-interned fresh elimination universe parameter name.
    pub fresh_elim_param: NameId,
}

impl DeferredInductive {
    pub(crate) fn collect_cone_members(&self, names: &mut Vec<NameId>, exprs: &mut Vec<ExprId>) {
        for t in &self.types {
            names.push(t.name);
            exprs.push(t.ty);
        }
        for c in &self.ordered_ctors {
            names.push(c.name);
            exprs.push(c.ty);
        }
        for r in &self.recs {
            names.push(r.name);
            exprs.push(r.ty);
            for rl in &r.rules {
                exprs.push(rl.rhs);
            }
        }
        names.extend_from_slice(&self.rec_names_pre);
    }
}

/// Validates structural/WF headers and speculatively admits a non-nested inductive block
/// (when `recs` is provided and neither `Nat` nor `Bool` is being defined) for parallel
/// worker verification. Falls back to eager checking for `Nat`, `Bool`, or nested inductives.
pub fn try_admit_inductive_deferred(
    env: &mut Environment,
    types: Vec<RawIndType>,
    ctors: Vec<RawCtor>,
    recs: Vec<RawRec>,
    wf_cache: &mut WfCache,
) -> Result<Option<DeferredInductive>, KernelError> {
    if recs.is_empty()
        || types.is_empty()
        || types
            .iter()
            .any(|t| t.num_nested > 0 || t.name == env.wk.nat || t.name == env.wk.bool_ty)
    {
        check_and_add_inductive(env, types, ctors, recs)?;
        env.sync_wf_cache(wf_cache);
        return Ok(None);
    }
    let d = prepare_block(env, types, ctors, recs)?;
    let flags = (env.nat_verified, env.bool_verified);
    if let Err(e) = stage_block(env, &d, wf_cache) {
        discard_block(env, &d, flags);
        *wf_cache = WfCache::new();
        env.sync_wf_cache(wf_cache);
        return Err(e);
    }
    env.sync_wf_cache(wf_cache);
    Ok(Some(d))
}

/// Verifies a speculatively admitted non-nested inductive block lock-free on a parallel worker.
pub fn verify_inductive_deferred(
    env: &Environment,
    worker: &mut WorkerTcSession,
    d: &DeferredInductive,
) -> Result<(), KernelError> {
    let r = verify_inductive_core(env, worker, d, &[]).map(|_| ());
    worker.finish_inductive_block();
    r
}

fn verify_inductive_core(
    env: &Environment,
    worker: &mut WorkerTcSession,
    d: &DeferredInductive,
    slots: &[AuxNameSlot],
) -> Check<(Vec<RawRec>, bool, bool)> {
    let np = d.types[0].num_params as usize;
    let mut expansion = Expansion {
        types: d.types.clone(),
        ctors: d.ordered_ctors.clone(),
        aux: Vec::new(),
        slots,
        lparams: &d.lparams,
        next_slot: 0,
    };
    let (_, result_level) = worker.with_tc(env, d.order_ceiling, None, true, |tc| {
        check_ind_headers_in_tc(tc, &mut expansion.types, np)
    })?;
    let mut locals: FlatMap<_, _> = expansion.types.iter().map(|t| (t.name, t.info())).collect();
    if slots.is_empty() {
        worker.with_tc(env, d.order_ceiling, Some(&locals), false, |tc| {
            let (params, _) = open_binders(tc, expansion.types[0].ty, &[], np)?;
            for i in 0..expansion.ctors.len() {
                let ty = expansion.ctors[i].ty;
                expansion.ctors[i].ty = expansion.constructor(tc, &params, ty)?;
            }
            Ok::<_, KernelError>(())
        })?;
    } else {
        let mut cursor = 0;
        while cursor < expansion.ctors.len() {
            let ty = expansion.ctors[cursor].ty;
            let old_len = expansion.types.len();
            let ty = worker.with_tc(env, d.order_ceiling, Some(&locals), false, |tc| {
                let (params, _) = open_binders(tc, expansion.types[0].ty, &[], np)?;
                expansion.constructor(tc, &params, ty)
            })?;
            expansion.ctors[cursor].ty = ty;
            for t in &expansion.types[old_len..] {
                locals.insert(t.name, t.info());
            }
            cursor += 1;
        }
    }
    for t in &d.types {
        require(
            t.num_nested as usize == expansion.aux.len(),
            "numNested does not match actual nested inductive expansion count",
        )?;
    }
    let expanded_all: Vec<_> = expansion.types.iter().map(|t| t.name).collect();
    for t in &mut expansion.types {
        t.all.clone_from(&expanded_all);
        t.is_rec = true;
        locals.insert(t.name, t.info());
    }
    let (mut synth, detected_rec, detected_refl) =
        worker.with_tc(env, d.order_ceiling, Some(&locals), false, |tc| {
            synth_recursors_in_tc(tc, d, &expansion, result_level)
        })?;
    // Step 3: If nested auxiliaries were expanded, restore original container types/constructors
    // across `exp_ctors[..orig_ctors.len()]` and `synth_recs`!
    if !expansion.aux.is_empty() {
        worker.with_tc(env, d.order_ceiling, Some(&locals), false, |tc| {
            for (i, aux) in expansion.aux.iter().enumerate() {
                let r = &mut synth[d.types.len() + i];
                r.name = aux.user_rec;
                for rule in &mut r.rules {
                    if let Some(&(_, orig)) = aux.ctors.iter().find(|&&(a, _)| a == rule.ctor) {
                        rule.ctor = orig;
                    }
                }
            }
            let mut memo = FlatMap::new();
            for r in &mut synth {
                r.ty = restore_nested_rec(tc, r.ty, &expansion, &mut memo)?;
                for rule in &mut r.rules {
                    rule.rhs = restore_nested_rec(tc, rule.rhs, &expansion, &mut memo)?;
                }
            }
            Ok::<_, KernelError>(())
        })?;
    }
    // Step 4: Validate recursion metadata & exported recursors against synthesized recursors!
    if !d.recs.is_empty() {
        require(d.recs.len() == synth.len(), "recursor count mismatch")?;
        for t in &d.types {
            require(t.is_rec == detected_rec, "inductive isRec flag mismatch")?;
            require(
                t.is_reflexive == detected_refl,
                "inductive isReflexive flag mismatch",
            )?;
        }
        for c in &d.ordered_ctors {
            locals.insert(c.name, c.info());
        }
        for r in &synth {
            let mut info = r.info();
            if let DeclKind::Recursor { rules, .. } = &mut info.kind {
                rules.clear();
            }
            locals.insert(r.name, info);
        }
        worker.with_tc(env, d.order_ceiling, Some(&locals), false, |tc| {
            compare_recursors(tc, d, &synth)
        })?;
        Ok((d.recs.clone(), detected_rec, detected_refl))
    } else {
        require(
            synth.iter().all(|r| !env.contains(r.name)),
            "duplicate synthesized recursor name",
        )?;
        Ok((synth, detected_rec, detected_refl))
    }
}
