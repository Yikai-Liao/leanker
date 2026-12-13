// SPDX-License-Identifier: BSD-2-Clause

//! Sound Lean 4 mutual & nested inductive family verifier, canonical recursor
//! synthesizer, and quotient axiom initializer (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).

use stria::{FlatMap, FlatSet};

use crate::env::{
    ConstantInfo, DeclKind, Environment, KernelError, QuotKind, RecRule, Safety, WfCache,
};
use crate::env::{FVarId, OpenExprView, TcExprs};
use crate::syntax::{
    BinderInfo, ExprBank, ExprId, expr_struct_eq, mk_app, mk_app_many, mk_bvar, mk_const, mk_pi,
    mk_sort,
};
use crate::syntax::{
    LEVEL_ZERO, LevelId, NameId, format_name, intern_dotted_name, intern_level_param,
    intern_name_str, level_eq, level_is_always_nonzero, level_is_zero, level_leq,
};
use crate::tc::{TypeChecker, WorkerTcSession};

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

/// Verifies and admits one of Lean 4's four quotient primitives (`type`, `ctor`, `lift`, `ind`).
pub fn check_and_add_quot(
    env: &mut Environment,
    name: NameId,
    lparams: Vec<NameId>,
    ty: ExprId,
    kind_str: &str,
) -> Result<(), KernelError> {
    let dname = format_name(&env.names, name);
    if has_dup_names(&lparams) {
        return Err(derr(&dname, "duplicate universe parameters in quot"));
    }
    env.check_expr_wf(ty, &lparams, Safety::Safe)
        .map_err(|e| derr(&dname, e.message))?;

    let (qkind, expected_name, expected_arity) = [
        ("type", QuotKind::Type, env.wk.quot, 1),
        ("ctor", QuotKind::Mk, env.wk.quot_mk, 1),
        ("lift", QuotKind::Lift, env.wk.quot_lift, 2),
        ("ind", QuotKind::Ind, env.wk.quot_ind, 1),
    ]
    .into_iter()
    .find(|(kind, _, _, _)| *kind == kind_str)
    .map(|(_, kind, name, arity)| (kind, name, arity))
    .ok_or_else(|| derr(&dname, format!("unknown quotient kind `{kind_str}`")))?;
    if name != expected_name || lparams.len() != expected_arity {
        return Err(derr(&dname, "invalid quotient name or universe arity"));
    }
    if qkind != QuotKind::Type && !env.quot_initialized {
        return Err(derr(&dname, "quotient primitive before Quot type"));
    }

    let u = intern_level_param(&mut env.levels, lparams[0]);
    let sort_u = mk_sort(&mut env.exprs, &env.levels, u);
    let prop = mk_sort(&mut env.exprs, &env.levels, LEVEL_ZERO);
    let [b0, b1, b2, b3, b4] = [0, 1, 2, 3, 4].map(|i| mk_bvar(&mut env.exprs, i));

    use BinderInfo::{Default as D, Implicit as I};
    let relation = mk_pis(&mut env.exprs, &[(D, b0), (D, b1)], prop);
    let quot = mk_const(&mut env.exprs, &env.levels, env.wk.quot, &[u]);
    let mut binders = vec![(I, sort_u), (I, relation)];
    let ret = match qkind {
        QuotKind::Type => {
            binders[1].0 = D;
            sort_u
        }
        QuotKind::Mk => {
            binders[1].0 = D;
            binders.push((D, b1));
            mk_app_many(&mut env.exprs, quot, &[b2, b1])
        }
        QuotKind::Lift => {
            let eq_name = intern_dotted_name(&mut env.names, "Eq");
            let eq = env
                .get(eq_name)
                .ok_or_else(|| derr(&dname, "Quot.lift requires Eq"))?;
            if eq.safety != Safety::Safe || eq.level_params.len() != 1 {
                return Err(derr(&dname, "invalid Eq for Quot.lift"));
            }
            let v = intern_level_param(&mut env.levels, lparams[1]);
            let sort_v = mk_sort(&mut env.exprs, &env.levels, v);
            let f_ty = mk_pis(&mut env.exprs, &[(D, b2)], b1);
            let rab = mk_app_many(&mut env.exprs, b4, &[b1, b0]);
            let eq = mk_const(&mut env.exprs, &env.levels, eq_name, &[v]);
            let fa = mk_app(&mut env.exprs, b3, b2);
            let fb = mk_app(&mut env.exprs, b3, b1);
            let eq = mk_app_many(&mut env.exprs, eq, &[b4, fa, fb]);
            let respects = mk_pis(&mut env.exprs, &[(D, b3), (D, b4), (D, rab)], eq);
            let domain = mk_app_many(&mut env.exprs, quot, &[b4, b3]);
            binders.extend([(I, sort_v), (D, f_ty), (D, respects), (D, domain)]);
            b3
        }
        QuotKind::Ind => {
            if !env.contains(env.wk.quot_mk) {
                return Err(derr(&dname, "Quot.ind requires Quot.mk"));
            }
            let domain = mk_app_many(&mut env.exprs, quot, &[b1, b0]);
            let motive = mk_pis(&mut env.exprs, &[(D, domain)], prop);
            let mk = mk_const(&mut env.exprs, &env.levels, env.wk.quot_mk, &[u]);
            let mk = mk_app_many(&mut env.exprs, mk, &[b3, b2, b0]);
            let step = mk_app(&mut env.exprs, b1, mk);
            let step = mk_pis(&mut env.exprs, &[(D, b2)], step);
            let domain = mk_app_many(&mut env.exprs, quot, &[b3, b2]);
            binders.extend([(I, motive), (D, step), (D, domain)]);
            mk_app(&mut env.exprs, b2, b0)
        }
    };
    let expected_ty = mk_pis(&mut env.exprs, &binders, ret);

    if !expr_struct_eq(&env.exprs, ty, expected_ty) {
        return Err(derr(&dname, "quotient primitive type mismatch"));
    }
    env.insert(ConstantInfo {
        name,
        level_params: lparams,
        ty,
        safety: Safety::Safe,
        order_id: 0,
        kind: DeclKind::Quot(qkind),
    })?;
    if qkind == QuotKind::Type {
        env.quot_initialized = true;
    }
    Ok(())
}

// Domains are already expressed under all preceding binders.
fn mk_pis(exprs: &mut ExprBank, binders: &[(BinderInfo, ExprId)], ret: ExprId) -> ExprId {
    binders
        .iter()
        .rev()
        .fold(ret, |body, &(bi, dom)| mk_pi(exprs, 0, bi, dom, body))
}

#[derive(Clone, Copy)]
struct LocalVar {
    fvar: FVarId,
    expr: ExprId,
    ty: ExprId,
}

struct CtorShape {
    ctor: RawCtor,
    fields: Vec<LocalVar>,
    indices: Vec<ExprId>,
    owner: usize,
    rec_fields: Vec<Option<RecFieldInfo>>,
}

struct NestedAux {
    aux_ind: NameId,
    aux_rec: NameId,
    user_rec: NameId,
    container_app: ExprId,
    ctors: Vec<(NameId, NameId)>, // (aux_ctor, orig_ctor)
}

#[derive(Clone)]
struct AuxNameSlot {
    aux_ind: NameId,
    aux_rec: NameId,
    user_rec: NameId,
    ctor_names: Vec<NameId>,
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

type Check<T = ()> = Result<T, KernelError>;

fn err(message: impl Into<String>) -> KernelError {
    KernelError::new(None, message)
}
fn derr(name: &str, message: impl Into<String>) -> KernelError {
    KernelError::new(Some(name.to_owned()), message)
}

fn require(ok: bool, message: &str) -> Check {
    if ok { Ok(()) } else { Err(err(message)) }
}

fn constant(
    (name, ty, unsafe_decl): (NameId, ExprId, bool),
    lp: &[NameId],
    kind: DeclKind,
) -> ConstantInfo {
    let safety = if unsafe_decl {
        Safety::Unsafe
    } else {
        Safety::Safe
    };
    ConstantInfo {
        name,
        level_params: lp.to_vec(),
        ty,
        safety,
        order_id: 0,
        kind,
    }
}
impl RawIndType {
    fn info(&self) -> ConstantInfo {
        let (num_params, num_indices, is_rec, is_reflexive) = (
            self.num_params,
            self.num_indices,
            self.is_rec,
            self.is_reflexive,
        );
        let kind = DeclKind::Inductive {
            num_params,
            num_indices,
            ctors: self.ctors.clone(),
            all: self.all.clone(),
            is_rec,
            is_reflexive,
        };
        constant(
            (self.name, self.ty, self.unsafe_decl),
            &self.level_params,
            kind,
        )
    }
}
impl RawCtor {
    fn info(&self) -> ConstantInfo {
        let kind = DeclKind::Constructor {
            induct: self.induct,
            cidx: self.cidx,
            num_params: self.num_params,
            num_fields: self.num_fields,
        };
        constant(
            (self.name, self.ty, self.unsafe_decl),
            &self.level_params,
            kind,
        )
    }
}
impl RawRec {
    fn info(&self) -> ConstantInfo {
        let (num_params, num_indices, num_motives, num_minors) = (
            self.num_params,
            self.num_indices,
            self.num_motives,
            self.num_minors,
        );
        let kind = DeclKind::Recursor {
            all: self.all.clone(),
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules: self.rules.clone(),
            k: self.k,
        };
        constant(
            (self.name, self.ty, self.unsafe_decl),
            &self.level_params,
            kind,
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
    let (lparams, unsafe_decl) = (types[0].level_params.clone(), types[0].unsafe_decl);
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
        for (idx, &name) in t.ctors.iter().enumerate() {
            let c = ctors
                .iter()
                .find(|c| c.name == name)
                .ok_or_else(|| err("missing constructor"))?;
            let ok = (c.induct, c.cidx, c.num_params) == (t.name, idx as u32, t.num_params);
            require(
                ok && c.level_params == lparams,
                "constructor metadata mismatch",
            )?;
            ordered_ctors.push(c.clone());
        }
    }
    require(
        ordered_ctors.len() == ctors.len(),
        "orphan constructor in block",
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
        let ceil = env.len() as u32;
        for info in &group {
            env.check_expr_wf_monotonic(info.ty, &info.level_params, d.safety, ceil, &[], cache)?;
        }
        for info in group {
            env.insert(info)?;
        }
    }
    let ceil = env.len() as u32;
    for r in &d.recs {
        for rule in &r.rules {
            env.check_expr_wf_monotonic(rule.rhs, &r.level_params, d.safety, ceil, &[], cache)?;
        }
    }
    Ok(())
}

fn discard_block(env: &mut Environment, d: &DeferredInductive, flags: (bool, bool)) {
    let cnames = d
        .ordered_ctors
        .iter()
        .map(|c| c.name)
        .chain(d.recs.iter().map(|r| r.name));
    for n in d.types.iter().map(|t| t.name).chain(cnames) {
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
        let slots = auxiliary_slots(env, &d);
        let mut worker = WorkerTcSession::new(env);
        let (mut recs, detected_rec, detected_refl) =
            verify_inductive_core(env, &mut worker, &d, &slots)?;
        discard_block(env, &d, flags);
        if d.recs.is_empty() {
            worker.commit_recs_and_levels(&mut env.exprs, &mut env.levels, &mut recs);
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

fn auxiliary_slots(env: &mut Environment, d: &DeferredInductive) -> Vec<AuxNameSlot> {
    let (mut reserved, mut probe, t0) = (
        d.rec_names_pre.iter().copied().collect::<FlatSet<_>>(),
        0,
        d.types[0].name,
    );
    (0..d.types[0].num_nested)
        .map(|i| {
            let user_rec = intern_name_str(&mut env.names, t0, &format!("rec_{}", i + 1));
            loop {
                probe += 1;
                let aux_ind = intern_name_str(&mut env.names, t0, &format!("_nested_{probe}"));
                let aux_rec = intern_name_str(&mut env.names, aux_ind, "rec");
                let ctor_names: Vec<_> = (0..32)
                    .map(|j| intern_name_str(&mut env.names, aux_ind, &format!("ctor_{j}")))
                    .collect();
                if [aux_ind, aux_rec]
                    .into_iter()
                    .chain(ctor_names.iter().copied())
                    .any(|n| env.contains(n) || reserved.contains(&n))
                {
                    continue;
                }
                for &n in [aux_ind, aux_rec].iter().chain(&ctor_names) {
                    reserved.insert(n);
                }
                break AuxNameSlot {
                    aux_ind,
                    aux_rec,
                    user_rec,
                    ctor_names,
                };
            }
        })
        .collect()
}

fn verify_inductive_core(
    env: &Environment,
    worker: &mut WorkerTcSession,
    d: &DeferredInductive,
    slots: &[AuxNameSlot],
) -> Check<(Vec<RawRec>, bool, bool)> {
    let np = d.types[0].num_params as usize;
    let (types, ctors, lparams) = (d.types.clone(), d.ordered_ctors.clone(), &d.lparams[..]);
    let mut expansion = Expansion {
        types,
        ctors,
        aux: Vec::new(),
        slots,
        lparams,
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
            "numNested count mismatch",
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
                "inductive isReflexive mismatch",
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
            "duplicate recursor name",
        )?;
        Ok((synth, detected_rec, detected_refl))
    }
}

fn compare_recursors(tc: &mut TypeChecker<'_>, d: &DeferredInductive, synth: &[RawRec]) -> Check {
    for sr in synth {
        let er = d
            .recs
            .iter()
            .find(|r| r.name == sr.name)
            .ok_or_else(|| err("missing or misnamed recursor"))?;
        let hdr = |r: &RawRec| {
            (
                r.num_params,
                r.num_indices,
                r.num_motives,
                r.num_minors,
                r.k,
                r.rules.len(),
            )
        };
        require(
            er.all == sr.all && hdr(er) == hdr(sr),
            "recursor header metadata mismatch",
        )?;
        require(
            er.level_params.len() == sr.level_params.len(),
            "recursor level count mismatch",
        )?;
        let tail_lp = &er.level_params[sr.level_params.len() - d.lparams.len()..];
        require(
            tail_lp == d.lparams,
            "recursor trailing universe parameters mismatch",
        )?;
        let us = universes(tc, &er.level_params);
        let mut pairs = vec![(er.ty, sr.ty)];
        for (e, s) in er.rules.iter().zip(&sr.rules) {
            require(
                (e.ctor, e.nfields) == (s.ctor, s.nfields),
                "recursor rule header mismatch",
            )?;
            pairs.push((e.rhs, s.rhs));
        }
        let same_lvls = sr.level_params == er.level_params;
        for (actual, expected) in pairs {
            let expected = if same_lvls {
                expected
            } else {
                tc.subst_expr_levels(expected, &sr.level_params, &us)
            };
            if tc.exprs.struct_eq(actual, expected) {
                continue;
            }
            let stripped = strip_gadgets_rec(tc, actual, &mut FlatMap::new())?;
            if !tc.exprs.struct_eq(stripped, expected) {
                tc.mark_tainted();
                require(
                    tc.check_def_eq_with_types(actual, expected)?,
                    "recursor rule/type mismatch",
                )?;
            }
        }
    }
    Ok(())
}
fn unfold(exprs: &TcExprs<'_>, e: ExprId) -> (OpenExprView, Vec<ExprId>) {
    let mut args = Vec::new();
    let head = exprs.unfold_apps(e, &mut args);
    (exprs.view(head), args)
}
fn universes(tc: &mut TypeChecker<'_>, names: &[NameId]) -> Vec<LevelId> {
    names
        .iter()
        .map(|&p| intern_level_param(&mut tc.levels_mut(), p))
        .collect()
}
fn strip_gadget(env: &Environment, tc: &mut TypeChecker<'_>, dom: ExprId) -> Check<ExprId> {
    let (head, args) = unfold(&tc.exprs, dom);
    let OpenExprView::Const(cname, _) = head else {
        return Ok(dom);
    };
    let is_gadget = ((cname == env.wk.out_param || cname == env.wk.semi_out_param)
        && args.len() == 1)
        || ((cname == env.wk.opt_param || cname == env.wk.auto_param) && args.len() == 2);
    if is_gadget && tc.is_def_eq(dom, args[0])? {
        return Ok(args[0]);
    }
    Ok(dom)
}

fn push_var(tc: &mut TypeChecker<'_>, ty: ExprId) -> LocalVar {
    let (fvar, expr) = tc.push_local_with_id(ty, None);
    LocalVar { fvar, expr, ty }
}

fn close_binders(tc: &mut TypeChecker<'_>, vars: &[LocalVar], body: ExprId, is_pi: bool) -> ExprId {
    if vars.is_empty() {
        return body;
    }
    let fvars: Vec<FVarId> = vars.iter().map(|v| v.fvar).collect();
    let mut acc = tc.exprs.abstract_fvars(body, &fvars);
    for (i, v) in vars.iter().enumerate().rev() {
        let dom = tc.exprs.abstract_fvars(v.ty, &fvars[..i]);
        let bi = BinderInfo::Default;
        acc = if is_pi {
            tc.exprs.mk_pi(0, bi, dom, acc)
        } else {
            tc.exprs.mk_lam(0, bi, dom, acc)
        };
    }
    acc
}

fn walk_expr(tc: &TypeChecker<'_>, root: ExprId, mut visit: impl FnMut(OpenExprView)) {
    let mut visited = FlatSet::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let kind = tc.exprs.view(cur);
        visit(kind);
        match kind {
            OpenExprView::App(a, b)
            | OpenExprView::Lam(_, _, a, b)
            | OpenExprView::Pi(_, _, a, b) => stack.extend([a, b]),
            OpenExprView::Let(_, d, v, b) => stack.extend([d, v, b]),
            OpenExprView::Proj(_, _, s) => stack.push(s),
            _ => {}
        }
    }
}

fn expr_mentions_any_const(tc: &TypeChecker<'_>, root: ExprId, targets: &[NameId]) -> bool {
    let mut found = false;
    walk_expr(tc, root, |kind| {
        if let OpenExprView::Const(n, _) = kind {
            found |= targets.contains(&n);
        }
    });
    found
}

fn collect_fvars(tc: &TypeChecker<'_>, root: ExprId, out: &mut FlatSet<FVarId>) {
    if !tc.exprs.has_fvar(root) {
        return;
    }
    walk_expr(tc, root, |kind| {
        if let OpenExprView::FVar(fv) = kind {
            out.insert(fv);
        }
    });
}

fn peel_pi_raw(tc: &mut TypeChecker<'_>, ty: ExprId) -> Check<(ExprId, ExprId)> {
    let w = if tc.exprs.is_pi(ty) { ty } else { tc.whnf(ty)? };
    let OpenExprView::Pi(_, _, dom, body) = tc.exprs.view(w) else {
        return Err(err("expected Pi telescope"));
    };
    Ok((dom, body))
}

fn pi(tc: &mut TypeChecker<'_>, ty: ExprId) -> Check<(ExprId, ExprId)> {
    let (dom, body) = peel_pi_raw(tc, ty)?;
    Ok((strip_gadget(tc.env, tc, dom)?, body))
}

fn open_binders(
    tc: &mut TypeChecker<'_>,
    mut ty: ExprId,
    shared: &[LocalVar],
    count: usize,
) -> Check<(Vec<LocalVar>, ExprId)> {
    let (mut vars, mut pending) = (Vec::with_capacity(count), Vec::with_capacity(count));
    for i in 0..count {
        if !tc.exprs.is_pi(ty) {
            ty = tc.exprs.instantiate_rev(ty, &pending);
            pending.clear();
        }
        let (raw_dom, body) = peel_pi_raw(tc, ty)?;
        let dom_inst = tc.exprs.instantiate_rev(raw_dom, &pending);
        let dom = strip_gadget(tc.env, tc, dom_inst)?;
        let var = match shared.get(i) {
            Some(&v) => {
                if dom != v.ty {
                    require(
                        tc.is_def_eq(dom, v.ty)?,
                        "telescope parameter domain mismatch",
                    )?;
                }
                v
            }
            None => push_var(tc, dom),
        };
        vars.push(var);
        pending.push(var.expr);
        ty = body;
    }
    Ok((vars, tc.exprs.instantiate_rev(ty, &pending)))
}

fn instantiate_pi_params(
    tc: &mut TypeChecker<'_>,
    mut ty: ExprId,
    args: &[ExprId],
) -> Check<ExprId> {
    let mut pending = Vec::with_capacity(args.len());
    for &arg in args {
        if !tc.exprs.is_pi(ty) {
            ty = tc.exprs.instantiate_rev(ty, &pending);
            pending.clear();
        }
        let (_, body) = peel_pi_raw(tc, ty)?;
        pending.push(arg);
        ty = body;
    }
    Ok(tc.exprs.instantiate_rev(ty, &pending))
}
fn app_vars(tc: &mut TypeChecker<'_>, head: ExprId, vars: &[LocalVar]) -> ExprId {
    vars.iter()
        .fold(head, |head, var| tc.exprs.mk_app(head, var.expr))
}

fn check_ind_headers_in_tc(
    tc: &mut TypeChecker<'_>,
    types: &mut [RawIndType],
    np: usize,
) -> Check<(Vec<LocalVar>, LevelId)> {
    let mut params: Vec<LocalVar> = Vec::with_capacity(np);
    let mut level = LEVEL_ZERO;
    for (i, t) in types.iter_mut().enumerate() {
        tc.ensure_type_sort(t.ty)?;
        let (opened, cur) = open_binders(tc, t.ty, &params, np)?;
        params = opened;
        let (indices, cur) = open_binders(tc, cur, &[], t.num_indices as usize)?;
        let w = tc.whnf(cur)?;
        let OpenExprView::Sort(l) = tc.exprs.view(w) else {
            return Err(err("inductive arity does not end in Sort"));
        };
        if i == 0 {
            level = l;
        }
        let (b, sc) = tc.levels_mut();
        require(
            level_eq(b, sc, level, l),
            "mutual inductive resultant Sort mismatch",
        )?;
        let sort = tc.mk_sort(l);
        let tail = close_binders(tc, &indices, sort, true);
        t.ty = close_binders(tc, &params, tail, true);
    }
    Ok((params, level))
}
fn synth_recursors_in_tc(
    tc: &mut TypeChecker<'_>,
    d: &DeferredInductive,
    exp: &Expansion<'_>,
    result_level: LevelId,
) -> Check<(Vec<RawRec>, bool, bool)> {
    let (exp_types, exp_ctors, expanded_all) = (&exp.types, &exp.ctors, &exp.types[0].all);
    let (orig_type_names, lparams, safety) = (&d.types[0].all, &d.lparams, d.safety);
    let (num_params, fresh_elim_param) = (d.types[0].num_params as usize, d.fresh_elim_param);
    let rec_names_pre: Vec<_> = d
        .rec_names_pre
        .iter()
        .copied()
        .chain(exp.aux.iter().map(|a| a.aux_rec))
        .collect();
    let ind_us = universes(tc, lparams);
    let mut params = Vec::with_capacity(num_params);
    let mut all_indices: Vec<Vec<LocalVar>> = Vec::with_capacity(exp_types.len());

    for t in exp_types {
        let (opened, cur) = open_binders(tc, t.ty, &params, num_params)?;
        params = opened;
        all_indices.push(open_binders(tc, cur, &[], t.num_indices as usize)?.0);
    }

    let (b, sc) = tc.levels_mut();
    let is_prop_ind = level_is_zero(b, sc, result_level);
    let mut shapes: Vec<CtorShape> = Vec::with_capacity(exp_ctors.len());
    let mut any_rec = false;
    let mut any_refl = false;

    for (owner_idx, t) in exp_types.iter().enumerate() {
        for &cname in &t.ctors {
            let c = exp_ctors
                .iter()
                .find(|x| x.name == cname)
                .cloned()
                .ok_or_else(|| err("missing ctor"))?;
            if owner_idx >= d.types.len() {
                let _ = tc.ensure_type_sort(c.ty)?;
            }
            let (_, mut cur) = open_binders(tc, c.ty, &params, num_params)?;

            let cerr = |tc: &TypeChecker<'_>, msg: &str| {
                Err(derr(&format_name(&tc.env.names, c.name), msg))
            };
            let mut fields = Vec::with_capacity(c.num_fields as usize);
            let mut rec_fields = Vec::with_capacity(c.num_fields as usize);
            let mut pending_f = Vec::with_capacity(c.num_fields as usize);
            while let OpenExprView::Pi(_, _, raw_dom, body) = tc.exprs.view(cur) {
                let dom = tc.exprs.instantiate_rev(raw_dom, &pending_f);
                let field_sort = tc.infer_sort_unchecked(dom)?;
                let (b, sc) = tc.levels_mut();
                if !is_prop_ind && !level_leq(b, sc, field_sort, result_level) {
                    return cerr(tc, "field universe exceeds inductive resultant Sort");
                }
                let clean_dom = strip_gadget(tc.env, tc, dom)?;
                let has_ind = expr_mentions_any_const(tc, clean_dom, expanded_all);
                any_rec |= has_ind;
                let rec = analyze_rec_field(
                    tc,
                    clean_dom,
                    (exp_types, expanded_all, &ind_us, &params),
                    safety,
                )?;
                any_refl |= rec.as_ref().is_some_and(|(xs, _, _)| !xs.is_empty());
                rec_fields.push(rec);
                let fv = push_var(tc, clean_dom);
                fields.push(fv);
                pending_f.push(fv.expr);
                cur = body;
            }
            cur = tc.exprs.instantiate_rev(cur, &pending_f);
            if fields.len() != c.num_fields as usize {
                return cerr(tc, "constructor numFields mismatch");
            }
            let Some((ret_owner, ret_indices)) =
                match_ind_app(tc, cur, exp_types, expanded_all, &ind_us, &params)
            else {
                return cerr(tc, "invalid constructor return type application");
            };
            if ret_owner != owner_idx {
                return cerr(tc, "constructor returns wrong mutual inductive type");
            }
            let (ctor, indices, owner) = (c, ret_indices, owner_idx);
            shapes.push(CtorShape {
                ctor,
                fields,
                indices,
                owner,
                rec_fields,
            });
        }
    }

    let single_zero_fields = shapes.len() == 1 && {
        let (s0, mut ok) = (&shapes[0], true);
        for fld in &s0.fields {
            let fs = tc.infer_sort_unchecked(fld.ty)?;
            let (b, sc) = tc.levels_mut();
            ok &= level_is_zero(b, sc, fs) || s0.indices.contains(&fld.expr);
        }
        ok
    };
    let large_elim = level_is_always_nonzero(&tc.levels(), result_level)
        || (exp_types.len() == 1 && (shapes.is_empty() || single_zero_fields));
    let is_k =
        is_prop_ind && exp_types.len() == 1 && shapes.len() == 1 && shapes[0].fields.is_empty();

    let mut rec_lparams = lparams.to_vec();
    let motive_lvl = if large_elim {
        rec_lparams.insert(0, fresh_elim_param);
        intern_level_param(&mut tc.levels_mut(), fresh_elim_param)
    } else {
        LEVEL_ZERO
    };
    let motive_sort = tc.mk_sort(motive_lvl);
    let rec_us = universes(tc, &rec_lparams);

    let mut motives = Vec::with_capacity(exp_types.len());
    let mut majors = Vec::with_capacity(exp_types.len());
    for (ti, t) in exp_types.iter().enumerate() {
        let ind_c = tc.mk_const(t.name, &ind_us);
        let p_app = app_vars(tc, ind_c, &params);
        let full_app = app_vars(tc, p_app, &all_indices[ti]);
        let major = push_var(tc, full_app);
        let m_body = close_binders(tc, &[major], motive_sort, true);
        let m_ty = close_binders(tc, &all_indices[ti], m_body, true);
        motives.push(push_var(tc, m_ty));
        majors.push(major);
    }

    let mut minors = Vec::with_capacity(shapes.len());
    for shape in &shapes {
        let ctor_c = tc.mk_const(shape.ctor.name, &ind_us);
        let p_app = app_vars(tc, ctor_c, &params);
        let ctor_app = app_vars(tc, p_app, &shape.fields);
        let m_idx = tc
            .exprs
            .mk_app_many(motives[shape.owner].expr, &shape.indices);
        let concl = tc.exprs.mk_app(m_idx, ctor_app);
        let mut ih_vars = Vec::new();
        for (fld, rec) in shape.fields.iter().zip(&shape.rec_fields) {
            if let Some((xs, to, tidxs)) = rec {
                let af = app_vars(tc, fld.expr, xs);
                let m_app = tc.exprs.mk_app_many(motives[*to].expr, tidxs);
                let ih_body = tc.exprs.mk_app(m_app, af);
                let ih_ty = close_binders(tc, xs, ih_body, true);
                ih_vars.push(push_var(tc, ih_ty));
            }
        }
        let inner_pi = close_binders(tc, &ih_vars, concl, true);
        let minor_ty = close_binders(tc, &shape.fields, inner_pi, true);
        minors.push(push_var(tc, minor_ty));
    }

    let prefix_vars: Vec<_> = params
        .iter()
        .chain(&motives)
        .chain(&minors)
        .copied()
        .collect();
    let prefix_exprs: Vec<ExprId> = prefix_vars.iter().map(|v| v.expr).collect();

    let mut generated_recs = Vec::with_capacity(exp_types.len());
    for (owner_idx, t) in exp_types.iter().enumerate() {
        let idx_app = app_vars(tc, motives[owner_idx].expr, &all_indices[owner_idx]);
        let ret_app = tc.exprs.mk_app(idx_app, majors[owner_idx].expr);
        let mut tail_vars = all_indices[owner_idx].clone();
        tail_vars.push(majors[owner_idx]);
        let rec_tail = close_binders(tc, &tail_vars, ret_app, true);
        let rec_ty = close_binders(tc, &prefix_vars, rec_tail, true);

        let mut rules = Vec::new();
        for (minor_idx, shape) in shapes.iter().enumerate() {
            if shape.owner != owner_idx {
                continue;
            }
            let mut ih_terms = Vec::new();
            for (fld, rec) in shape.fields.iter().zip(&shape.rec_fields) {
                if let Some((xs, to, tidxs)) = rec {
                    let rec_c = tc.mk_const(rec_names_pre[*to], &rec_us);
                    let c0 = tc.exprs.mk_app_many(rec_c, &prefix_exprs);
                    let c1 = tc.exprs.mk_app_many(c0, tidxs);
                    let af = app_vars(tc, fld.expr, xs);
                    let call = tc.exprs.mk_app(c1, af);
                    ih_terms.push(close_binders(tc, xs, call, false));
                }
            }
            let m_app = app_vars(tc, minors[minor_idx].expr, &shape.fields);
            let rhs_body = tc.exprs.mk_app_many(m_app, &ih_terms);
            let rhs_f = close_binders(tc, &shape.fields, rhs_body, false);
            let rhs = close_binders(tc, &prefix_vars, rhs_f, false);
            rules.push(RecRule {
                ctor: shape.ctor.name,
                nfields: shape.fields.len() as u32,
                rhs,
            });
        }

        generated_recs.push(RawRec {
            name: rec_names_pre[owner_idx],
            level_params: rec_lparams.clone(),
            ty: rec_ty,
            all: orig_type_names.to_vec(),
            num_params: num_params as u32,
            num_indices: t.num_indices,
            num_motives: exp_types.len() as u32,
            num_minors: shapes.len() as u32,
            rules,
            k: is_k,
            unsafe_decl: safety == Safety::Unsafe,
        });
    }

    Ok((generated_recs, any_rec, any_refl))
}

fn map_children(
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    mut visit: impl FnMut(&mut TypeChecker<'_>, ExprId) -> Check<ExprId>,
) -> Check<ExprId> {
    Ok(match tc.exprs.view(e) {
        OpenExprView::App(f, a) => {
            let (f, a) = (visit(tc, f)?, visit(tc, a)?);
            tc.exprs.mk_app(f, a)
        }
        OpenExprView::Pi(n, bi, d, b) => {
            let (d, b) = (visit(tc, d)?, visit(tc, b)?);
            tc.exprs.mk_pi(n, bi, d, b)
        }
        OpenExprView::Lam(n, bi, d, b) => {
            let (d, b) = (visit(tc, d)?, visit(tc, b)?);
            tc.exprs.mk_lam(n, bi, d, b)
        }
        OpenExprView::Let(n, d, v, b) => {
            let (d, v, b) = (visit(tc, d)?, visit(tc, v)?, visit(tc, b)?);
            tc.exprs.mk_let(n, d, v, b)
        }
        OpenExprView::Proj(n, i, s) => {
            let s = visit(tc, s)?;
            tc.exprs.mk_proj(n, i, s)
        }
        _ => e,
    })
}
fn strip_gadgets_rec(
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    memo: &mut FlatMap<ExprId, ExprId>,
) -> Check<ExprId> {
    if let Some(&r) = memo.get(&e) {
        return Ok(r);
    }
    let (head, args) = unfold(&tc.exprs, e);
    let gadget = matches!(head, OpenExprView::Const(n, _) if ((n == tc.env.wk.out_param || n == tc.env.wk.semi_out_param) && args.len() == 1) || ((n == tc.env.wk.opt_param || n == tc.env.wk.auto_param) && args.len() == 2));
    let r = if gadget {
        strip_gadgets_rec(tc, args[0], memo)?
    } else {
        map_children(tc, e, |tc, e| strip_gadgets_rec(tc, e, memo))?
    };
    memo.insert(e, r);
    Ok(r)
}
fn match_ind_app(
    tc: &TypeChecker<'_>,
    e: ExprId,
    exp_types: &[RawIndType],
    all_names: &[NameId],
    ind_us: &[LevelId],
    params: &[LocalVar],
) -> Option<(usize, Vec<ExprId>)> {
    let (OpenExprView::Const(cname, sl), args) = unfold(&tc.exprs, e) else {
        return None;
    };
    let owner = exp_types.iter().position(|t| t.name == cname)?;
    let (np, ni) = (params.len(), exp_types[owner].num_indices as usize);
    if tc.exprs.level_slice(sl) != ind_us
        || args.len() != np + ni
        || args[..np].iter().zip(params).any(|(&a, p)| a != p.expr)
        || args[np..]
            .iter()
            .any(|&i| expr_mentions_any_const(tc, i, all_names))
    {
        return None;
    }
    Some((owner, args[np..].to_vec()))
}

type RecFieldInfo = (Vec<LocalVar>, usize, Vec<ExprId>);
fn analyze_rec_field(
    tc: &mut TypeChecker<'_>,
    ty: ExprId,
    (types, all, us, params): (&[RawIndType], &[NameId], &[LevelId], &[LocalVar]),
    safety: Safety,
) -> Check<Option<RecFieldInfo>> {
    if !expr_mentions_any_const(tc, ty, all) {
        return Ok(None);
    }
    let mut cur = ty;
    let mut xs = Vec::new();
    loop {
        let w = tc.whnf(cur)?;
        if let OpenExprView::Pi(..) = tc.exprs.view(w) {
            let (dom, body) = pi(tc, w)?;
            let v = push_var(tc, dom);
            let rest = tc.exprs.instantiate1(body, v.expr);
            require(
                safety == Safety::Unsafe || !expr_mentions_any_const(tc, v.ty, all),
                "non-positive occurrence of inductive type in constructor field domain",
            )?;
            xs.push(v);
            cur = rest;
        } else {
            let matched = match_ind_app(tc, w, types, all, us, params);
            require(
                safety == Safety::Unsafe
                    || matched.is_some()
                    || !expr_mentions_any_const(tc, w, all),
                "invalid non-strictly-positive recursive occurrence of inductive type",
            )?;
            return Ok(matched.map(|(owner, idxs)| (xs, owner, idxs)));
        }
    }
}

struct Expansion<'a> {
    types: Vec<RawIndType>,
    ctors: Vec<RawCtor>,
    aux: Vec<NestedAux>,
    slots: &'a [AuxNameSlot],
    lparams: &'a [NameId],
    next_slot: usize,
}
impl Expansion<'_> {
    fn constructor(
        &mut self,
        tc: &mut TypeChecker<'_>,
        params: &[LocalVar],
        ty: ExprId,
    ) -> Check<ExprId> {
        tc.ensure_type_sort(ty)?;
        let np = self.types[0].num_params as usize;
        let (_, body) = open_binders(tc, ty, params, np)?;
        let all: Vec<_> = self.types.iter().map(|t| t.name).collect();
        let us = universes(tc, self.lparams);
        let rewritten = self.rewrite(tc, body, params, &all, &us)?;
        if rewritten == body {
            Ok(ty)
        } else {
            Ok(close_binders(tc, params, rewritten, true))
        }
    }
    fn rewrite(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: ExprId,
        p_vars: &[LocalVar],
        active_inds: &[NameId],
        u_args: &[LevelId],
    ) -> Check<ExprId> {
        if !expr_mentions_any_const(tc, e, active_inds) {
            return Ok(e);
        }
        let (head, args) = unfold(&tc.exprs, e);
        if let OpenExprView::Const(cname, sl) = head
            && !active_inds.contains(&cname)
            && let Some(c_info) = tc.lookup_const(cname)
            && let DeclKind::Inductive {
                num_params: c_np,
                ref all,
                ..
            } = c_info.kind
            && args.len() >= c_np as usize
            && args[..c_np as usize]
                .iter()
                .any(|&a| expr_mentions_any_const(tc, a, active_inds))
        {
            let (cnp, c_params) = (c_np as usize, &args[..c_np as usize]);
            let mut fvs = FlatSet::new();
            for &a in c_params {
                collect_fvars(tc, a, &mut fvs);
            }
            let ok_p = c_params.iter().all(|&a| tc.exprs.loose_bvar_range(a) == 0)
                && fvs.iter().all(|&fv| p_vars.iter().any(|p| p.fvar == fv));
            require(
                ok_p,
                "nested inductive parameter depends on constructor-local binder",
            )?;
            let (c_us, fvars): (Vec<_>, Vec<_>) = (
                tc.exprs.level_slice(sl).to_vec(),
                p_vars.iter().map(|p| p.fvar).collect(),
            );
            let abs_app = |tc: &mut TypeChecker<'_>, nm: NameId| {
                let h = tc.mk_const(nm, &c_us);
                let a = tc.exprs.mk_app_many(h, c_params);
                tc.exprs.abstract_fvars(a, &fvars)
            };
            let spec_ty = |tc: &mut TypeChecker<'_>, ty: ExprId, lp: &[NameId]| -> Check<ExprId> {
                let sub = tc.subst_expr_levels(ty, lp, &c_us);
                let sp = instantiate_pi_params(tc, sub, c_params)?;
                Ok(close_binders(tc, p_vars, sp, true))
            };
            let container_app = abs_app(tc, cname);
            let aux_ind = match self
                .aux
                .iter()
                .find(|a| tc.exprs.struct_eq(a.container_app, container_app))
            {
                Some(ex) => ex.aux_ind,
                None => {
                    let (members, mut matched) = (all.clone(), None);
                    for member in members {
                        let m_info = tc
                            .lookup_const(member)
                            .cloned()
                            .ok_or_else(|| err("missing nested container member"))?;
                        let DeclKind::Inductive {
                            num_indices: m_ni,
                            ctors: m_ctors,
                            ..
                        } = m_info.kind
                        else {
                            return Err(err("invalid nested container member"));
                        };
                        require(
                            m_info.level_params.len() == c_us.len(),
                            "nested container universe mismatch",
                        )?;
                        require(
                            self.next_slot < self.slots.len() && m_ctors.len() <= 32,
                            "nested inductive exceeds declared numNested budget",
                        )?;
                        let slot = self.slots[self.next_slot].clone();
                        self.next_slot += 1;
                        let aux_ty = spec_ty(tc, m_info.ty, &m_info.level_params)?;
                        let (mut aux_cnames, mut paired) = (
                            Vec::with_capacity(m_ctors.len()),
                            Vec::with_capacity(m_ctors.len()),
                        );
                        for (ci, &orig_c) in m_ctors.iter().enumerate() {
                            let oc = tc
                                .lookup_const(orig_c)
                                .cloned()
                                .ok_or_else(|| err("missing nested container constructor"))?;
                            let DeclKind::Constructor {
                                num_fields: oc_nf, ..
                            } = oc.kind
                            else {
                                return Err(err("invalid nested container constructor"));
                            };
                            let aux_cty = spec_ty(tc, oc.ty, &oc.level_params)?;
                            let aux_c = slot.ctor_names[ci];
                            self.ctors.push(RawCtor {
                                name: aux_c,
                                level_params: self.lparams.to_vec(),
                                ty: aux_cty,
                                induct: slot.aux_ind,
                                cidx: ci as u32,
                                num_params: p_vars.len() as u32,
                                num_fields: oc_nf,
                                ..RawCtor::default()
                            });
                            aux_cnames.push(aux_c);
                            paired.push((aux_c, orig_c));
                        }
                        self.types.push(RawIndType {
                            name: slot.aux_ind,
                            level_params: self.lparams.to_vec(),
                            ty: aux_ty,
                            num_params: p_vars.len() as u32,
                            num_indices: m_ni,
                            ctors: aux_cnames,
                            ..RawIndType::default()
                        });
                        let member_app = abs_app(tc, member);
                        self.aux.push(NestedAux {
                            aux_ind: slot.aux_ind,
                            aux_rec: slot.aux_rec,
                            user_rec: slot.user_rec,
                            container_app: member_app,
                            ctors: paired,
                        });
                        if member == cname {
                            matched = Some(slot.aux_ind);
                        }
                    }
                    matched
                        .ok_or_else(|| err("nested container absent from its own mutual family"))?
                }
            };
            let rest = args[cnp..]
                .iter()
                .map(|&a| self.rewrite(tc, a, p_vars, active_inds, u_args))
                .collect::<Check<Vec<_>>>()?;
            let aux_c = tc.mk_const(aux_ind, u_args);
            let repl = app_vars(tc, aux_c, p_vars);
            return Ok(tc.exprs.mk_app_many(repl, &rest));
        }
        map_children(tc, e, |tc, c| {
            self.rewrite(tc, c, p_vars, active_inds, u_args)
        })
    }
}
fn restore_nested_rec(
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    exp: &Expansion<'_>,
    memo: &mut FlatMap<ExprId, ExprId>,
) -> Check<ExprId> {
    let can_memo = tc.exprs.loose_bvar_range(e) == 0;
    if can_memo && let Some(&cached) = memo.get(&e) {
        return Ok(cached);
    }
    let (head, args) = unfold(&tc.exprs, e);
    let matched = if let OpenExprView::Const(name, levels) = head {
        exp.aux.iter().find_map(|aux| {
            let ctor = aux
                .ctors
                .iter()
                .find_map(|&(n, orig)| (n == name).then_some(orig));
            (name == aux.aux_rec || name == aux.aux_ind || ctor.is_some())
                .then_some((aux, name, levels, ctor))
        })
    } else {
        None
    };
    let result = if let Some((aux, name, levels, ctor)) = matched {
        let np = exp.types[0].num_params as usize;
        require(
            name == aux.aux_rec || args.len() >= np,
            "unsaturated nested auxiliary app",
        )?;
        let us = tc.exprs.level_slice(levels).to_vec();
        let args = args
            .into_iter()
            .map(|arg| restore_nested_rec(tc, arg, exp, memo))
            .collect::<Check<Vec<_>>>()?;
        let (base, tail) = if name == aux.aux_rec {
            (tc.mk_const(aux.user_rec, &us), &args[..])
        } else {
            let app = tc.subst_expr_levels(aux.container_app, exp.lparams, &us);
            // Instantiate the abstracted parameters simultaneously to prevent capture.
            let app = tc.exprs.instantiate_rev(app, &args[..np]);
            let base = if let Some(original) = ctor {
                let (OpenExprView::Const(_, levels), params) = unfold(&tc.exprs, app) else {
                    return Err(err("invalid nested container restoration"));
                };
                let us = tc.exprs.level_slice(levels).to_vec();
                let head = tc.mk_const(original, &us);
                tc.exprs.mk_app_many(head, &params)
            } else {
                app
            };
            (base, &args[np..])
        };
        tc.exprs.mk_app_many(base, tail)
    } else {
        map_children(tc, e, |tc, e| restore_nested_rec(tc, e, exp, memo))?
    };
    if can_memo {
        memo.insert(e, result);
    }
    Ok(result)
}
