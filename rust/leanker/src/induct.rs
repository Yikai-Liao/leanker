// SPDX-License-Identifier: BSD-2-Clause

//! Sound Lean 4 mutual & nested inductive family verifier, canonical recursor
//! synthesizer, and quotient axiom initializer (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).

use stria::{FlatMap, FlatSet};

use crate::env::{
    ConstantInfo, DeclKind, Environment, KernelError, QuotKind, RecRule, Safety, WfCache,
};
use crate::expr::{BinderInfo, ExprId, ExprKind, FVarId};
use crate::level::{LevelArena, LevelId, NameId};
use crate::tc::{TypeChecker, WorkerTcSession};

/// Raw inductive type record parsed from an export stream.
#[derive(Clone, Debug)]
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
#[derive(Clone, Debug)]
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
#[derive(Clone, Debug)]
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
    for &n in names {
        if !seen.insert(n) {
            return true;
        }
    }
    false
}

/// Verifies and admits one of Lean 4's four quotient primitives (`type`, `ctor`, `lift`, `ind`).
pub fn check_and_add_quot(
    env: &mut Environment,
    name: NameId,
    lparams: Vec<NameId>,
    ty: ExprId,
    kind_str: &str,
) -> Result<(), KernelError> {
    let dname = env.names.display(name);
    if has_dup_names(&lparams) {
        return Err(KernelError::new(
            Some(dname),
            "duplicate universe parameters in quot",
        ));
    }
    env.check_expr_wf(ty, &lparams, Safety::Safe)
        .map_err(|e| KernelError::new(Some(dname.clone()), e.message))?;

    let (qkind, expected_name, expected_arity) = match kind_str {
        "type" => (QuotKind::Type, env.wk.quot, 1usize),
        "ctor" => (QuotKind::Mk, env.wk.quot_mk, 1usize),
        "lift" => (QuotKind::Lift, env.wk.quot_lift, 2usize),
        "ind" => (QuotKind::Ind, env.wk.quot_ind, 1usize),
        _ => {
            return Err(KernelError::new(
                Some(dname),
                format!("unknown quotient kind `{kind_str}`"),
            ));
        }
    };
    if name != expected_name || lparams.len() != expected_arity {
        return Err(KernelError::new(
            Some(dname),
            "invalid quotient name or universe arity",
        ));
    }
    if qkind != QuotKind::Type && !env.quot_initialized {
        return Err(KernelError::new(
            Some(dname),
            "quotient primitive before Quot type",
        ));
    }

    let u = env.levels.mk_param(lparams[0]);
    let sort_u = env.exprs.mk_sort(&env.levels, u);
    let prop = env.exprs.mk_sort(&env.levels, LevelArena::ZERO);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let b2 = env.exprs.mk_bvar(2);
    let b3 = env.exprs.mk_bvar(3);
    let b4 = env.exprs.mk_bvar(4);
    let b5 = env.exprs.mk_bvar(5);

    // `r_ty` under `(α : Sort u)` is `α -> α -> Prop` = `Pi(b0, Pi(b1, Prop))`
    let r_inner = env.exprs.mk_pi(0, BinderInfo::Default, b1, prop);
    let r_ty_under_a = env.exprs.mk_pi(0, BinderInfo::Default, b0, r_inner);

    let expected_ty = match qkind {
        QuotKind::Type => {
            // `{α : Sort u} -> (r : α -> α -> Prop) -> Sort u`
            let p1 = env
                .exprs
                .mk_pi(0, BinderInfo::Default, r_ty_under_a, sort_u);
            env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, p1)
        }
        QuotKind::Mk => {
            // `{α : Sort u} -> (r : α -> α -> Prop) -> (a : α) -> @Quot.{u} α r`
            let quot_c = env.exprs.mk_const(&env.levels, env.wk.quot, &[u]);
            let qa = env.exprs.mk_app(quot_c, b2);
            let qar = env.exprs.mk_app(qa, b1);
            let p2 = env.exprs.mk_pi(0, BinderInfo::Default, b1, qar);
            let p1 = env.exprs.mk_pi(0, BinderInfo::Default, r_ty_under_a, p2);
            env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, p1)
        }
        QuotKind::Lift => {
            // `{α : Sort u} -> {r : α -> α -> Prop} -> {β : Sort v} -> (f : α -> β) ->
            //  ((a b : α) -> r a b -> Eq.{v} β (f a) (f b)) -> Quot.{u} α r -> β`
            let v = env.levels.mk_param(lparams[1]);
            let sort_v = env.exprs.mk_sort(&env.levels, v);
            let eq_name = env.names.parse_dotted("Eq");
            let Some(eq_info) = env.get(eq_name) else {
                return Err(KernelError::new(Some(dname), "Quot.lift requires Eq"));
            };
            if eq_info.safety != Safety::Safe || eq_info.level_params.len() != 1 {
                return Err(KernelError::new(Some(dname), "invalid Eq for Quot.lift"));
            }
            // Under α(2), r(1), β(0): f_ty = α -> β = Pi(b2, b1)
            let f_ty = env.exprs.mk_pi(0, BinderInfo::Default, b2, b1);
            // Under α(3), r(2), β(1), f(0):
            //   a : b3, b : b4, h : (b4 b1 b0) => Eq.{v} b4 (b3 b2) (b3 b1)
            let rab = env.exprs.mk_app_many(b4, &[b1, b0]);
            let eq_c = env.exprs.mk_const(&env.levels, eq_name, &[v]);
            let fa = env.exprs.mk_app(b3, b2);
            let fb = env.exprs.mk_app(b3, b1);
            let eq_app = env.exprs.mk_app_many(eq_c, &[b4, fa, fb]);
            let h_pi = env.exprs.mk_pi(0, BinderInfo::Default, rab, eq_app);
            let b_pi = env.exprs.mk_pi(0, BinderInfo::Default, b4, h_pi);
            let a_pi = env.exprs.mk_pi(0, BinderInfo::Default, b3, b_pi);
            // Under α(4), r(3), β(2), f(1), h(0): Quot.{u} b4 b3 -> b3
            let quot_c = env.exprs.mk_const(&env.levels, env.wk.quot, &[u]);
            let qar = env.exprs.mk_app_many(quot_c, &[b4, b3]);
            let q_pi = env.exprs.mk_pi(0, BinderInfo::Default, qar, b3);
            let p4 = env.exprs.mk_pi(0, BinderInfo::Default, a_pi, q_pi);
            let p3 = env.exprs.mk_pi(0, BinderInfo::Default, f_ty, p4);
            let p2 = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_v, p3);
            let p1 = env.exprs.mk_pi(0, BinderInfo::Implicit, r_ty_under_a, p2);
            env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, p1)
        }
        QuotKind::Ind => {
            // `{α : Sort u} -> {r : α -> α -> Prop} -> {β : Quot.{u} α r -> Prop} ->
            //  ((a : α) -> β (Quot.mk.{u} α r a)) -> (q : Quot.{u} α r) -> β q`
            if !env.contains(env.wk.quot_mk) {
                return Err(KernelError::new(Some(dname), "Quot.ind requires Quot.mk"));
            }
            let quot_c = env.exprs.mk_const(&env.levels, env.wk.quot, &[u]);
            // Under α(1), r(0): β_ty = Quot.{u} b1 b0 -> Prop
            let qar_2 = env.exprs.mk_app_many(quot_c, &[b1, b0]);
            let beta_ty = env.exprs.mk_pi(0, BinderInfo::Default, qar_2, prop);
            // Under α(2), r(1), β(0): ((a : b2) -> b1 (Quot.mk.{u} b3 b2 b0))
            let qmk_c = env.exprs.mk_const(&env.levels, env.wk.quot_mk, &[u]);
            let qmk_app = env.exprs.mk_app_many(qmk_c, &[b3, b2, b0]);
            let beta_qmk = env.exprs.mk_app(b1, qmk_app);
            let step_ty = env.exprs.mk_pi(0, BinderInfo::Default, b2, beta_qmk);
            // Under α(3), r(2), β(1), h(0): (q : Quot.{u} b3 b2) -> b2 b0
            let qar_4 = env.exprs.mk_app_many(quot_c, &[b3, b2]);
            let beta_q = env.exprs.mk_app(b2, b0);
            let q_pi = env.exprs.mk_pi(0, BinderInfo::Default, qar_4, beta_q);
            let p3 = env.exprs.mk_pi(0, BinderInfo::Default, step_ty, q_pi);
            let p2 = env.exprs.mk_pi(0, BinderInfo::Implicit, beta_ty, p3);
            let p1 = env.exprs.mk_pi(0, BinderInfo::Implicit, r_ty_under_a, p2);
            let _ = b5;
            env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, p1)
        }
    };

    if ty != expected_ty {
        return Err(KernelError::new(
            Some(dname),
            "quotient primitive type mismatch",
        ));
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
    add_inductive_impl(env, types, ctors, Some(recs))
}

fn add_inductive_impl(
    env: &mut Environment,
    types: Vec<RawIndType>,
    ctors: Vec<RawCtor>,
    recs_opt: Option<Vec<RawRec>>,
) -> Result<(), KernelError> {
    if types.is_empty() {
        return Err(KernelError::new(None, "empty inductive declaration"));
    }
    let first_name_str = env.names.display(types[0].name);
    let block_uflag = types[0].unsafe_decl;
    let safety = if block_uflag {
        Safety::Unsafe
    } else {
        Safety::Safe
    };
    let recs_slice = recs_opt.as_deref().unwrap_or(&[]);

    if types.iter().any(|t| t.unsafe_decl != block_uflag)
        || ctors.iter().any(|c| c.unsafe_decl != block_uflag)
        || recs_slice.iter().any(|r| r.unsafe_decl != block_uflag)
    {
        return Err(KernelError::new(
            Some(first_name_str),
            "inconsistent inductive safety flags",
        ));
    }

    let lparams = types[0].level_params.clone();
    if has_dup_names(&lparams) {
        return Err(KernelError::new(
            Some(first_name_str),
            "duplicate inductive levelParams",
        ));
    }

    let orig_all: Vec<NameId> = types.iter().map(|t| t.name).collect();
    let mut all_decl_names = Vec::with_capacity(types.len() + ctors.len() + recs_slice.len());
    for t in &types {
        if env.contains(t.name) {
            return Err(KernelError::new(
                Some(env.names.display(t.name)),
                "duplicate inductive type name",
            ));
        }
        if t.level_params != lparams || t.num_params != types[0].num_params || t.all != orig_all {
            return Err(KernelError::new(
                Some(env.names.display(t.name)),
                "inconsistent mutual inductive header",
            ));
        }
        env.check_expr_wf(t.ty, &lparams, safety)
            .map_err(|e| KernelError::new(Some(env.names.display(t.name)), e.message))?;
        all_decl_names.push(t.name);
    }
    for c in &ctors {
        if env.contains(c.name) {
            return Err(KernelError::new(
                Some(env.names.display(c.name)),
                "duplicate constructor name",
            ));
        }
        all_decl_names.push(c.name);
    }
    for r in recs_slice {
        if env.contains(r.name) || has_dup_names(&r.level_params) {
            return Err(KernelError::new(
                Some(env.names.display(r.name)),
                "duplicate recursor or levelParams",
            ));
        }
        all_decl_names.push(r.name);
    }
    if has_dup_names(&all_decl_names) {
        return Err(KernelError::new(
            Some(first_name_str),
            "duplicate declaration name inside inductive block",
        ));
    }

    // Order constructors strictly according to `types[i].ctors`
    let mut ordered_ctors = Vec::with_capacity(ctors.len());
    for t in &types {
        if has_dup_names(&t.ctors) {
            return Err(KernelError::new(
                Some(env.names.display(t.name)),
                "duplicate constructor in type.ctors",
            ));
        }
        for (idx, &cname) in t.ctors.iter().enumerate() {
            let Some(c) = ctors.iter().find(|x| x.name == cname) else {
                return Err(KernelError::new(
                    Some(env.names.display(cname)),
                    "missing declared constructor",
                ));
            };
            if c.induct != t.name
                || c.cidx != idx as u32
                || c.level_params != lparams
                || c.num_params != types[0].num_params
            {
                return Err(KernelError::new(
                    Some(env.names.display(cname)),
                    "constructor metadata mismatch",
                ));
            }
            ordered_ctors.push(c.clone());
        }
    }
    if ordered_ctors.len() != ctors.len() {
        return Err(KernelError::new(
            Some(first_name_str),
            "orphan constructor in inductive block",
        ));
    }

    let transient_scope = if recs_opt.is_some() && env.exprs.has_base() {
        Some(env.exprs.begin_transient_scope())
    } else {
        None
    };
    let prev_ceil = env.set_tc_persist_ceiling(env.len() as u32);
    let mut temp_names: Vec<NameId> = Vec::new();
    let res = verify_inductive_core(
        env,
        &types,
        &ordered_ctors,
        recs_opt.as_deref(),
        &lparams,
        safety,
        &mut temp_names,
    );
    env.set_tc_persist_ceiling(prev_ceil);
    if res.is_err() {
        for n in temp_names {
            env.remove_constant(n);
        }
    }
    if let Some(scope) = transient_scope
        && env.exprs.end_transient_scope(scope)
    {
        env.invalidate_tc_cache();
    }
    res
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
        || types.iter().any(|t| {
            t.num_nested > 0 || t.name == env.wk.nat || t.name == env.wk.bool_ty
        })
    {
        check_and_add_inductive(env, types, ctors, recs)?;
        return Ok(None);
    }

    let first_name_str = env.names.display(types[0].name);
    let block_uflag = types[0].unsafe_decl;
    let safety = if block_uflag {
        Safety::Unsafe
    } else {
        Safety::Safe
    };
    if types.iter().any(|t| t.unsafe_decl != block_uflag)
        || ctors.iter().any(|c| c.unsafe_decl != block_uflag)
        || recs.iter().any(|r| r.unsafe_decl != block_uflag)
    {
        return Err(KernelError::new(
            Some(first_name_str),
            "inconsistent inductive safety flags",
        ));
    }

    let lparams = types[0].level_params.clone();
    if has_dup_names(&lparams) {
        return Err(KernelError::new(
            Some(first_name_str),
            "duplicate inductive levelParams",
        ));
    }

    let orig_all: Vec<NameId> = types.iter().map(|t| t.name).collect();
    let mut all_decl_names = Vec::with_capacity(types.len() + ctors.len() + recs.len());
    let order_ceiling = env.len() as u32;
    for t in &types {
        if env.contains(t.name) {
            return Err(KernelError::new(
                Some(env.names.display(t.name)),
                "duplicate inductive type name",
            ));
        }
        if t.level_params != lparams || t.num_params != types[0].num_params || t.all != orig_all {
            return Err(KernelError::new(
                Some(env.names.display(t.name)),
                "inconsistent mutual inductive header",
            ));
        }
        env.check_expr_wf_monotonic(t.ty, &lparams, safety, order_ceiling, &[], wf_cache)
            .map_err(|e| KernelError::new(Some(env.names.display(t.name)), e.message))?;
        all_decl_names.push(t.name);
    }
    for c in &ctors {
        if env.contains(c.name) {
            return Err(KernelError::new(
                Some(env.names.display(c.name)),
                "duplicate constructor name",
            ));
        }
        all_decl_names.push(c.name);
    }
    for r in &recs {
        if env.contains(r.name) || has_dup_names(&r.level_params) {
            return Err(KernelError::new(
                Some(env.names.display(r.name)),
                "duplicate recursor or levelParams",
            ));
        }
        all_decl_names.push(r.name);
    }
    if has_dup_names(&all_decl_names) {
        return Err(KernelError::new(
            Some(first_name_str),
            "duplicate declaration name inside inductive block",
        ));
    }

    let mut ordered_ctors = Vec::with_capacity(ctors.len());
    for t in &types {
        if has_dup_names(&t.ctors) {
            return Err(KernelError::new(
                Some(env.names.display(t.name)),
                "duplicate constructor in type.ctors",
            ));
        }
        for (idx, &cname) in t.ctors.iter().enumerate() {
            let Some(c) = ctors.iter().find(|x| x.name == cname) else {
                return Err(KernelError::new(
                    Some(env.names.display(cname)),
                    "missing declared constructor",
                ));
            };
            if c.induct != t.name
                || c.cidx != idx as u32
                || c.level_params != lparams
                || c.num_params != types[0].num_params
            {
                return Err(KernelError::new(
                    Some(env.names.display(cname)),
                    "constructor metadata mismatch",
                ));
            }
            ordered_ctors.push(c.clone());
        }
    }
    if ordered_ctors.len() != ctors.len() {
        return Err(KernelError::new(
            Some(first_name_str),
            "orphan constructor in inductive block",
        ));
    }

    let rec_names_pre: Vec<NameId> = types
        .iter()
        .map(|t| env.names.mk_str(t.name, "rec"))
        .collect();
    let fresh_elim_param = {
        let mut s = "_rec_u".to_owned();
        loop {
            let cand = env.names.mk_str(ANON_NAME, &s);
            if !lparams.contains(&cand) {
                break cand;
            }
            s.push('_');
        }
    };

    for t in &types {
        env.insert(ConstantInfo {
            name: t.name,
            level_params: t.level_params.clone(),
            ty: t.ty,
            safety,
            order_id: 0,
            kind: DeclKind::Inductive {
                num_params: t.num_params,
                num_indices: t.num_indices,
                ctors: t.ctors.clone(),
                all: orig_all.clone(),
                is_rec: t.is_rec,
                is_reflexive: t.is_reflexive,
            },
        })?;
    }
    let after_types = env.len() as u32;
    for c in &ordered_ctors {
        env.check_expr_wf_monotonic(c.ty, &lparams, safety, after_types, &[], wf_cache)
            .map_err(|e| KernelError::new(Some(env.names.display(c.name)), e.message))?;
    }
    for c in &ordered_ctors {
        env.insert(ConstantInfo {
            name: c.name,
            level_params: c.level_params.clone(),
            ty: c.ty,
            safety,
            order_id: 0,
            kind: DeclKind::Constructor {
                induct: c.induct,
                cidx: c.cidx,
                num_params: c.num_params,
                num_fields: c.num_fields,
            },
        })?;
    }
    let after_ctors = env.len() as u32;
    for r in &recs {
        env.check_expr_wf_monotonic(r.ty, &r.level_params, safety, after_ctors, &[], wf_cache)
            .map_err(|e| KernelError::new(Some(env.names.display(r.name)), e.message))?;
    }
    for r in &recs {
        env.insert(ConstantInfo {
            name: r.name,
            level_params: r.level_params.clone(),
            ty: r.ty,
            safety,
            order_id: 0,
            kind: DeclKind::Recursor {
                all: r.all.clone(),
                num_params: r.num_params,
                num_indices: r.num_indices,
                num_motives: r.num_motives,
                num_minors: r.num_minors,
                rules: r.rules.clone(),
                k: r.k,
            },
        })?;
    }
    let after_recs = env.len() as u32;
    for r in &recs {
        for erule in &r.rules {
            env.check_expr_wf_monotonic(
                erule.rhs,
                &r.level_params,
                safety,
                after_recs,
                &[],
                wf_cache,
            )
            .map_err(|e| KernelError::new(Some(env.names.display(r.name)), e.message))?;
        }
    }

    Ok(Some(DeferredInductive {
        order_ceiling,
        types,
        ordered_ctors,
        recs,
        lparams,
        safety,
        rec_names_pre,
        fresh_elim_param,
    }))
}

/// Verifies a speculatively admitted non-nested inductive block lock-free on a parallel worker.
pub fn verify_inductive_deferred(
    env: &Environment,
    worker: &mut WorkerTcSession,
    d: &DeferredInductive,
) -> Result<(), KernelError> {
    let num_params = d.types[0].num_params as usize;
    let first_ind_name = d.types[0].name;
    let orig_type_names: Vec<NameId> = d.types.iter().map(|t| t.name).collect();
    let mut exp_types = d.types.clone();
    let mut exp_ctors = d.ordered_ctors.clone();
    let mut nested_aux: Vec<NestedAux> = Vec::new();
    let mut local_consts: FlatMap<NameId, ConstantInfo> =
        FlatMap::with_capacity(d.types.len() + d.ordered_ctors.len() + d.recs.len() + 2);

    let (_params, result_level) = worker.with_tc(
        env,
        d.order_ceiling,
        None,
        true,
        |tc| check_ind_headers_in_tc(tc, &mut exp_types, num_params),
    )?;

    for t in &mut exp_types {
        t.all.clone_from(&orig_type_names);
        local_consts.insert(
            t.name,
            ConstantInfo {
                name: t.name,
                level_params: d.lparams.clone(),
                ty: t.ty,
                safety: d.safety,
                order_id: 0,
                kind: DeclKind::Inductive {
                    num_params: t.num_params,
                    num_indices: t.num_indices,
                    ctors: t.ctors.clone(),
                    all: orig_type_names.clone(),
                    is_rec: true,
                    is_reflexive: t.is_reflexive,
                },
            },
        );
    }

    let mut next_slot_idx = 0usize;
    let mut cursor = 0usize;
    while cursor < exp_ctors.len() {
        let c_ty = exp_ctors[cursor].ty;
        let c_name = exp_ctors[cursor].name;
        let mut new_aux_to_register = Vec::new();
        let rewritten_ty = worker.with_tc(
            env,
            d.order_ceiling,
            Some(&local_consts),
            false,
            |tc| {
                check_and_expand_ctor_in_tc(
                    tc,
                    c_name,
                    c_ty,
                    num_params,
                    &d.lparams,
                    &[],
                    &mut next_slot_idx,
                    &mut exp_types,
                    &mut exp_ctors,
                    &mut nested_aux,
                    &mut new_aux_to_register,
                )
            },
        )?;
        exp_ctors[cursor].ty = rewritten_ty;
        cursor += 1;
    }

    let (synth_recs, detected_rec, detected_refl) = worker.with_tc(
        env,
        d.order_ceiling,
        Some(&local_consts),
        false,
        |tc| {
            synth_recursors_in_tc(
                tc,
                &exp_types,
                &exp_ctors,
                &orig_type_names,
                &orig_type_names,
                &d.lparams,
                num_params,
                result_level,
                d.safety,
                &d.rec_names_pre,
                d.fresh_elim_param,
            )
        },
    )?;

    if d.recs.len() != synth_recs.len() {
        return Err(KernelError::new(
            Some(env.names.display(first_ind_name)),
            format!(
                "recursor count mismatch: expected {}, got {}",
                synth_recs.len(),
                d.recs.len()
            ),
        ));
    }
    for t in &d.types {
        if t.is_rec != detected_rec {
            return Err(KernelError::new(
                Some(env.names.display(t.name)),
                "inductive isRec flag mismatch",
            ));
        }
        if t.is_reflexive != detected_refl {
            return Err(KernelError::new(
                Some(env.names.display(t.name)),
                "inductive isReflexive flag mismatch",
            ));
        }
    }

    for c in &d.ordered_ctors {
        local_consts.insert(
            c.name,
            ConstantInfo {
                name: c.name,
                level_params: c.level_params.clone(),
                ty: c.ty,
                safety: d.safety,
                order_id: 0,
                kind: DeclKind::Constructor {
                    induct: c.induct,
                    cidx: c.cidx,
                    num_params: c.num_params,
                    num_fields: c.num_fields,
                },
            },
        );
    }

    for sr in &synth_recs {
        let Some(er) = d.recs.iter().find(|r| r.name == sr.name) else {
            return Err(KernelError::new(
                Some(env.names.display(sr.name)),
                "missing or misnamed recursor",
            ));
        };
        if er.all != sr.all
            || er.num_params != sr.num_params
            || er.num_indices != sr.num_indices
            || er.num_motives != sr.num_motives
            || er.num_minors != sr.num_minors
            || er.k != sr.k
            || er.rules.len() != sr.rules.len()
        {
            return Err(KernelError::new(
                Some(env.names.display(er.name)),
                "recursor header metadata mismatch",
            ));
        }
        if er.level_params.len() != sr.level_params.len() {
            return Err(KernelError::new(
                Some(env.names.display(er.name)),
                "recursor universe parameter count mismatch (invalid large elimination)",
            ));
        }
        let extra = sr.level_params.len() - d.lparams.len();
        if er.level_params[extra..] != d.lparams {
            return Err(KernelError::new(
                Some(env.names.display(er.name)),
                "recursor trailing universe parameters do not match inductive levelParams",
            ));
        }
        worker.with_tc(env, d.order_ceiling, Some(&local_consts), false, |tc| {
            let er_us: Vec<LevelId> = er
                .level_params
                .iter()
                .map(|&p| tc.levels.mk_param(p))
                .collect();
            let expected_rec_ty =
                tc.exprs
                    .subst_levels(&mut tc.levels, sr.ty, &sr.level_params, &er_us);
            if er.ty != expected_rec_ty {
                let mut memo: FlatMap<ExprId, ExprId> = FlatMap::new();
                let stripped_er_ty = strip_gadgets_rec(tc.env, tc, er.ty, &mut memo)?;
                if stripped_er_ty != expected_rec_ty {
                    return Err(KernelError::new(
                        Some(tc.env.names.display(er.name)),
                        "recursor type does not match canonical synthesized recursor signature",
                    ));
                }
            }
            Ok(())
        })?;
    }

    for sr in &synth_recs {
        local_consts.insert(
            sr.name,
            ConstantInfo {
                name: sr.name,
                level_params: sr.level_params.clone(),
                ty: sr.ty,
                safety: d.safety,
                order_id: 0,
                kind: DeclKind::Recursor {
                    all: sr.all.clone(),
                    num_params: sr.num_params,
                    num_indices: sr.num_indices,
                    num_motives: sr.num_motives,
                    num_minors: sr.num_minors,
                    rules: Vec::new(),
                    k: sr.k,
                },
            },
        );
    }

    worker.with_tc(env, d.order_ceiling, Some(&local_consts), false, |tc| {
        for sr in &synth_recs {
            let er = d
                .recs
                .iter()
                .find(|r| r.name == sr.name)
                .expect("verified recursor");
            let er_us: Vec<LevelId> = er
                .level_params
                .iter()
                .map(|&p| tc.levels.mk_param(p))
                .collect();
            for (srule, erule) in sr.rules.iter().zip(&er.rules) {
                if erule.ctor != srule.ctor || erule.nfields != srule.nfields {
                    return Err(KernelError::new(
                        Some(tc.env.names.display(er.name)),
                        "recursor rule constructor or nfields mismatch",
                    ));
                }
                let expected_rhs =
                    tc.exprs
                        .subst_levels(&mut tc.levels, srule.rhs, &sr.level_params, &er_us);
                if erule.rhs != expected_rhs {
                    let mut memo: FlatMap<ExprId, ExprId> = FlatMap::new();
                    let stripped_rhs = strip_gadgets_rec(tc.env, tc, erule.rhs, &mut memo)?;
                    if stripped_rhs != expected_rhs {
                        return Err(KernelError::new(
                            Some(tc.env.names.display(er.name)),
                            "recursor rule RHS does not match canonical synthesized computation rule",
                        ));
                    }
                }
            }
        }
        Ok(())
    })
}

fn strip_gadget(
    env: &Environment,
    tc: &mut TypeChecker<'_>,
    dom: ExprId,
) -> Result<ExprId, KernelError> {
    let mut args = Vec::new();
    let head = tc.exprs.unfold_apps(dom, &mut args);
    let ExprKind::Const(cname, _) = tc.exprs.kind(head) else {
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
    let expr = tc.push_local(ty, None);
    let fvar = match tc.exprs.kind(expr) {
        ExprKind::FVar(id) => id,
        _ => unreachable!(),
    };
    LocalVar { fvar, expr, ty }
}

fn close_pis(tc: &mut TypeChecker<'_>, vars: &[LocalVar], mut body: ExprId) -> ExprId {
    for v in vars.iter().rev() {
        let abs = tc.exprs.abstract_fvars(body, &[v.fvar]);
        let dom = tc.exprs.abstract_fvars(
            v.ty,
            &vars[..vars.iter().position(|x| x.fvar == v.fvar).unwrap()]
                .iter()
                .map(|x| x.fvar)
                .collect::<Vec<_>>(),
        );
        let _ = dom;
        body = tc.exprs.mk_pi(0, BinderInfo::Default, v.ty, abs);
    }
    // Wait: `v.ty` may contain earlier `vars` as `FVar`s; abstracting one by one from inner to outer abstracts each outer `v_i` across BOTH `v_j.ty` (already embedded in `body`!) and `body`!
    body
}

fn close_lams(tc: &mut TypeChecker<'_>, vars: &[LocalVar], mut body: ExprId) -> ExprId {
    for v in vars.iter().rev() {
        let abs = tc.exprs.abstract_fvars(body, &[v.fvar]);
        body = tc.exprs.mk_lam(0, BinderInfo::Default, v.ty, abs);
    }
    body
}

fn expr_mentions_any_const(tc: &TypeChecker<'_>, root: ExprId, targets: &[NameId]) -> bool {
    let mut visited = FlatSet::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        match tc.exprs.kind(cur) {
            ExprKind::Const(n, _) => {
                if targets.contains(&n) {
                    return true;
                }
            }
            ExprKind::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprKind::Lam(_, _, d, b) | ExprKind::Pi(_, _, d, b) => {
                stack.push(d);
                stack.push(b);
            }
            ExprKind::Let(_, d, v, b) => {
                stack.push(d);
                stack.push(v);
                stack.push(b);
            }
            ExprKind::Proj(_, _, s) => stack.push(s),
            ExprKind::Subst(inner, env_id) => {
                stack.push(inner);
                for &v in tc.exprs.env_slice(env_id) {
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_fvars(tc: &TypeChecker<'_>, root: ExprId, out: &mut FlatSet<FVarId>) {
    if !tc.exprs.has_fvar(root) {
        return;
    }
    let mut visited = FlatSet::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) || !tc.exprs.has_fvar(cur) {
            continue;
        }
        match tc.exprs.kind(cur) {
            ExprKind::FVar(fv) => {
                out.insert(fv);
            }
            ExprKind::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprKind::Lam(_, _, d, b) | ExprKind::Pi(_, _, d, b) => {
                stack.push(d);
                stack.push(b);
            }
            ExprKind::Let(_, d, v, b) => {
                stack.push(d);
                stack.push(v);
                stack.push(b);
            }
            ExprKind::Proj(_, _, s) => stack.push(s),
            ExprKind::Subst(inner, env_id) => {
                stack.push(inner);
                for &v in tc.exprs.env_slice(env_id) {
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
}

fn instantiate_pi_params(
    tc: &mut TypeChecker<'_>,
    mut ty: ExprId,
    args: &[ExprId],
) -> Result<ExprId, KernelError> {
    for &arg in args {
        let w = tc.whnf(ty)?;
        let Some((_, next_ty)) = tc.exprs.open_pi_body(w, arg) else {
            return Err(KernelError::new(
                None,
                "nested container parameter arity mismatch",
            ));
        };
        ty = next_ty;
    }
    Ok(ty)
}

fn check_ind_headers_in_tc(
    tc: &mut TypeChecker<'_>,
    exp_types: &mut [RawIndType],
    num_params: usize,
) -> Result<(Vec<LocalVar>, LevelId), KernelError> {
    let mut params = Vec::with_capacity(num_params);
    let mut res_lvl = LevelArena::ZERO;
    for (ti, t) in exp_types.iter_mut().enumerate() {
        let _ = tc.ensure_type_sort(t.ty)?;
        let mut cur = t.ty;
        let mut clean_params = Vec::with_capacity(num_params);
        for pi in 0..num_params {
            let ExprKind::Pi(_, _, dom, body) = tc.exprs.kind(cur) else {
                let w = tc.whnf(cur)?;
                let Some((pi_inner, dom_w, body_w, penv)) = tc.exprs.as_pi(w) else {
                    return Err(KernelError::new(
                        Some(tc.env.names.display(t.name)),
                        "inductive type has fewer parameters than numParams",
                    ));
                };
                if ti == 0 {
                    let clean_dom = strip_gadget(tc.env, tc, dom_w)?;
                    let lv = push_var(tc, clean_dom);
                    params.push(lv);
                    clean_params.push(lv);
                    cur = tc.exprs.mk_subst_peeled(body_w, pi_inner, penv, &[lv.expr]);
                } else {
                    let clean_dom = strip_gadget(tc.env, tc, dom_w)?;
                    if !tc.is_def_eq(clean_dom, params[pi].ty)? {
                        return Err(KernelError::new(
                            Some(tc.env.names.display(t.name)),
                            "mutual inductive parameter type mismatch",
                        ));
                    }
                    clean_params.push(params[pi]);
                    cur = tc
                        .exprs
                        .mk_subst_peeled(body_w, pi_inner, penv, &[params[pi].expr]);
                }
                continue;
            };
            let clean_dom = strip_gadget(tc.env, tc, dom)?;
            if ti == 0 {
                let lv = push_var(tc, clean_dom);
                params.push(lv);
                clean_params.push(lv);
                cur = tc.exprs.instantiate1(body, lv.expr);
            } else {
                if !tc.is_def_eq(clean_dom, params[pi].ty)? {
                    return Err(KernelError::new(
                        Some(tc.env.names.display(t.name)),
                        "mutual inductive parameter type mismatch",
                    ));
                }
                clean_params.push(params[pi]);
                cur = tc.exprs.instantiate1(body, params[pi].expr);
            }
        }
        let mut idx_vars = Vec::with_capacity(t.num_indices as usize);
        for _ in 0..t.num_indices {
            let w = tc.whnf(cur)?;
            let Some((pi_inner, dom, body, penv)) = tc.exprs.as_pi(w) else {
                return Err(KernelError::new(
                    Some(tc.env.names.display(t.name)),
                    "inductive type has fewer indices than numIndices",
                ));
            };
            let clean_dom = strip_gadget(tc.env, tc, dom)?;
            let lv = push_var(tc, clean_dom);
            idx_vars.push(lv);
            cur = tc.exprs.mk_subst_peeled(body, pi_inner, penv, &[lv.expr]);
        }
        let w = tc.whnf(cur)?;
        let ExprKind::Sort(lvl) = tc.exprs.kind(w) else {
            return Err(KernelError::new(
                Some(tc.env.names.display(t.name)),
                "inductive arity does not end in Sort",
            ));
        };
        if ti == 0 {
            res_lvl = lvl;
        } else if !tc.levels.eq_level(res_lvl, lvl) {
            return Err(KernelError::new(
                Some(tc.env.names.display(t.name)),
                "mutual inductive resultant Sort mismatch",
            ));
        }
        let res_sort = tc.exprs.mk_sort(&tc.levels, lvl);
        let rebuilt_indices = close_pis(tc, &idx_vars, res_sort);
        t.ty = close_pis(tc, &params, rebuilt_indices);
    }
    Ok((params, res_lvl))
}

#[allow(
    clippy::too_many_arguments,
    reason = "checks constructor parameters and expands nested occurrences inside active TC session"
)]
fn check_and_expand_ctor_in_tc(
    tc: &mut TypeChecker<'_>,
    c_name: NameId,
    c_ty: ExprId,
    num_params: usize,
    lparams: &[NameId],
    aux_slots: &[AuxNameSlot],
    next_slot_idx: &mut usize,
    exp_types: &mut Vec<RawIndType>,
    exp_ctors: &mut Vec<RawCtor>,
    nested_aux: &mut Vec<NestedAux>,
    new_aux_to_register: &mut Vec<(NameId, ExprId, Vec<NameId>, u32)>,
) -> Result<ExprId, KernelError> {
    let _ = tc
        .ensure_type_sort(c_ty)
        .map_err(|e| KernelError::new(Some(tc.env.names.display(c_name)), e.message))?;
    let mut p_vars = Vec::with_capacity(num_params);
    let mut cur_p = exp_types[0].ty;
    for _ in 0..num_params {
        let ExprKind::Pi(_, _, dom, body) = tc.exprs.kind(cur_p) else {
            unreachable!()
        };
        let lv = push_var(tc, dom);
        p_vars.push(lv);
        cur_p = tc.exprs.instantiate1(body, lv.expr);
    }

    let mut body = c_ty;
    for p_var in p_vars.iter().take(num_params) {
        let ExprKind::Pi(_, _, dom, rest) = tc.exprs.kind(body) else {
            return Err(KernelError::new(
                Some(tc.env.names.display(c_name)),
                "constructor missing uniform parameter Pi",
            ));
        };
        let clean_dom = strip_gadget(tc.env, tc, dom)?;
        if !tc.is_def_eq(clean_dom, p_var.ty)? {
            return Err(KernelError::new(
                Some(tc.env.names.display(c_name)),
                "constructor parameter domain mismatch",
            ));
        }
        body = tc.exprs.instantiate1(rest, p_var.expr);
    }

    let param_fvar_set: Vec<FVarId> = p_vars.iter().map(|v| v.fvar).collect();
    let all_active_inds: Vec<NameId> = exp_types.iter().map(|t| t.name).collect();
    let u_level_args: Vec<LevelId> = lparams.iter().map(|&p| tc.levels.mk_param(p)).collect();

    let rewritten_body = rewrite_nested_expr(
        tc,
        body,
        &p_vars,
        &param_fvar_set,
        &all_active_inds,
        &u_level_args,
        lparams,
        aux_slots,
        next_slot_idx,
        exp_types,
        exp_ctors,
        nested_aux,
        new_aux_to_register,
    )?;
    Ok(close_pis(tc, &p_vars, rewritten_body))
}

#[allow(
    clippy::too_many_arguments,
    reason = "synthesizes canonical recursors inside active TC session across mutual family tables"
)]
fn synth_recursors_in_tc(
    tc: &mut TypeChecker<'_>,
    exp_types: &[RawIndType],
    exp_ctors: &[RawCtor],
    expanded_all: &[NameId],
    orig_type_names: &[NameId],
    lparams: &[NameId],
    num_params: usize,
    result_level: LevelId,
    safety: Safety,
    rec_names_pre: &[NameId],
    fresh_elim_param: NameId,
) -> Result<(Vec<RawRec>, bool, bool), KernelError> {
    let ind_us: Vec<LevelId> = lparams.iter().map(|&p| tc.levels.mk_param(p)).collect();
    let mut params = Vec::with_capacity(num_params);
    let mut all_indices: Vec<Vec<LocalVar>> = Vec::with_capacity(exp_types.len());

    for (ti, t) in exp_types.iter().enumerate() {
        let mut cur = t.ty;
        for pi in 0..num_params {
            let ExprKind::Pi(_, _, dom, body) = tc.exprs.kind(cur) else {
                return Err(KernelError::new(None, "malformed expanded inductive param"));
            };
            if ti == 0 {
                let lv = push_var(tc, dom);
                params.push(lv);
                cur = tc.exprs.instantiate1(body, lv.expr);
            } else {
                cur = tc.exprs.instantiate1(body, params[pi].expr);
            }
        }
        let mut idxs = Vec::with_capacity(t.num_indices as usize);
        for _ in 0..t.num_indices {
            let w = tc.whnf(cur)?;
            let Some((pi_inner, dom, body, penv)) = tc.exprs.as_pi(w) else {
                return Err(KernelError::new(None, "malformed expanded inductive index"));
            };
            let clean_dom = strip_gadget(tc.env, tc, dom)?;
            let lv = push_var(tc, clean_dom);
            idxs.push(lv);
            cur = tc.exprs.mk_subst_peeled(body, pi_inner, penv, &[lv.expr]);
        }
        all_indices.push(idxs);
    }

    let is_prop_ind = tc.levels.is_zero(result_level);
    let mut shapes: Vec<CtorShape> = Vec::with_capacity(exp_ctors.len());
    let mut any_rec = false;
    let mut any_refl = false;

    for (owner_idx, t) in exp_types.iter().enumerate() {
        for &cname in &t.ctors {
            let c = exp_ctors
                .iter()
                .find(|x| x.name == cname)
                .ok_or_else(|| KernelError::new(None, "missing expanded constructor"))?
                .clone();
            let _ = tc.ensure_type_sort(c.ty)?;
            let mut cur = c.ty;
            for p in &params {
                let ExprKind::Pi(_, _, dom, body) = tc.exprs.kind(cur) else {
                    return Err(KernelError::new(
                        Some(tc.env.names.display(c.name)),
                        "constructor parameter telescope must be syntactic Pi",
                    ));
                };
                let clean_dom = strip_gadget(tc.env, tc, dom)?;
                if !tc.is_def_eq(clean_dom, p.ty)? {
                    return Err(KernelError::new(
                        Some(tc.env.names.display(c.name)),
                        "constructor parameter domain mismatch",
                    ));
                }
                cur = tc.exprs.instantiate1(body, p.expr);
            }

            let mut fields = Vec::with_capacity(c.num_fields as usize);
            while let ExprKind::Pi(_, _, dom, body) = tc.exprs.kind(cur) {
                let field_sort = tc.ensure_type_sort(dom)?;
                if !is_prop_ind && !tc.levels.leq(field_sort, result_level) {
                    return Err(KernelError::new(
                        Some(tc.env.names.display(c.name)),
                        "constructor field universe exceeds inductive resultant Sort",
                    ));
                }
                if safety != Safety::Unsafe {
                    check_strict_positivity(tc, dom, exp_types, expanded_all, &ind_us, &params)
                        .map_err(|e| {
                            KernelError::new(Some(tc.env.names.display(c.name)), e.message)
                        })?;
                }
                let clean_dom = strip_gadget(tc.env, tc, dom)?;
                let has_ind = expr_mentions_any_const(tc, clean_dom, expanded_all);
                any_rec |= has_ind;
                let fv = push_var(tc, clean_dom);
                fields.push(fv);
                cur = tc.exprs.instantiate1(body, fv.expr);
            }
            if fields.len() != c.num_fields as usize {
                return Err(KernelError::new(
                    Some(tc.env.names.display(c.name)),
                    "constructor numFields mismatch (non-Pi return or unreduced type)",
                ));
            }
            let Some((ret_owner, ret_indices)) =
                match_ind_app(tc, cur, exp_types, expanded_all, &ind_us, &params)
            else {
                return Err(KernelError::new(
                    Some(tc.env.names.display(c.name)),
                    "invalid constructor return type application",
                ));
            };
            if ret_owner != owner_idx {
                return Err(KernelError::new(
                    Some(tc.env.names.display(c.name)),
                    "constructor returns wrong mutual inductive type",
                ));
            }
            shapes.push(CtorShape {
                ctor: c,
                fields,
                indices: ret_indices,
                owner: owner_idx,
            });
        }
    }

    let definitely_nonzero = tc.levels.is_always_nonzero(result_level);
    let large_elim = if definitely_nonzero {
        true
    } else if exp_types.len() > 1 {
        false
    } else if shapes.is_empty() {
        true
    } else if shapes.len() > 1 {
        false
    } else {
        let s0 = &shapes[0];
        let mut ok = true;
        for fld in &s0.fields {
            let fs = tc.ensure_type_sort(fld.ty)?;
            if !tc.levels.is_zero(fs) && !s0.indices.contains(&fld.expr) {
                ok = false;
                break;
            }
        }
        ok
    };

    let is_k =
        is_prop_ind && exp_types.len() == 1 && shapes.len() == 1 && shapes[0].fields.is_empty();

    let mut rec_lparams = lparams.to_vec();
    let motive_lvl = if large_elim {
        rec_lparams.insert(0, fresh_elim_param);
        tc.levels.mk_param(fresh_elim_param)
    } else {
        LevelArena::ZERO
    };
    let motive_sort = tc.exprs.mk_sort(&tc.levels, motive_lvl);
    let rec_us: Vec<LevelId> = rec_lparams.iter().map(|&p| tc.levels.mk_param(p)).collect();

    let mut motives = Vec::with_capacity(exp_types.len());
    let mut majors = Vec::with_capacity(exp_types.len());
    for (ti, t) in exp_types.iter().enumerate() {
        let ind_c = tc.exprs.mk_const(&tc.levels, t.name, &ind_us);
        let mut ind_app = tc
            .exprs
            .mk_app_many(ind_c, &params.iter().map(|v| v.expr).collect::<Vec<_>>());
        ind_app = tc.exprs.mk_app_many(
            ind_app,
            &all_indices[ti].iter().map(|v| v.expr).collect::<Vec<_>>(),
        );
        let major = push_var(tc, ind_app);
        let m_body = close_pis(tc, &[major], motive_sort);
        let m_ty = close_pis(tc, &all_indices[ti], m_body);
        let motive = push_var(tc, m_ty);
        motives.push(motive);
        majors.push(major);
    }

    let mut minors = Vec::with_capacity(shapes.len());
    let mut shape_rec_fields: Vec<Vec<Option<RecFieldInfo>>> = Vec::with_capacity(shapes.len());
    for shape in &shapes {
        let ctor_c = tc.exprs.mk_const(&tc.levels, shape.ctor.name, &ind_us);
        let mut ctor_app = tc
            .exprs
            .mk_app_many(ctor_c, &params.iter().map(|v| v.expr).collect::<Vec<_>>());
        ctor_app = tc.exprs.mk_app_many(
            ctor_app,
            &shape.fields.iter().map(|v| v.expr).collect::<Vec<_>>(),
        );
        let mut concl = tc
            .exprs
            .mk_app_many(motives[shape.owner].expr, &shape.indices);
        concl = tc.exprs.mk_app(concl, ctor_app);

        let mut ih_vars = Vec::new();
        let mut rec_infos = Vec::with_capacity(shape.fields.len());
        for fld in &shape.fields {
            if let Some((xs, target_owner, target_indices)) =
                extract_rec_field(tc, fld.ty, exp_types, expanded_all, &ind_us, &params)?
            {
                if !xs.is_empty() {
                    any_refl = true;
                }
                let applied_fld = tc
                    .exprs
                    .mk_app_many(fld.expr, &xs.iter().map(|v| v.expr).collect::<Vec<_>>());
                let mut ih_body = tc
                    .exprs
                    .mk_app_many(motives[target_owner].expr, &target_indices);
                ih_body = tc.exprs.mk_app(ih_body, applied_fld);
                let ih_ty = close_pis(tc, &xs, ih_body);
                ih_vars.push(push_var(tc, ih_ty));
                rec_infos.push(Some((xs, target_owner, target_indices)));
            } else {
                rec_infos.push(None);
            }
        }
        shape_rec_fields.push(rec_infos);
        let inner_pi = close_pis(tc, &ih_vars, concl);
        let minor_ty = close_pis(tc, &shape.fields, inner_pi);
        minors.push(push_var(tc, minor_ty));
    }

    let mut prefix_vars = Vec::with_capacity(params.len() + motives.len() + minors.len());
    prefix_vars.extend_from_slice(&params);
    prefix_vars.extend_from_slice(&motives);
    prefix_vars.extend_from_slice(&minors);
    let prefix_exprs: Vec<ExprId> = prefix_vars.iter().map(|v| v.expr).collect();

    let mut generated_recs = Vec::with_capacity(exp_types.len());
    for (owner_idx, t) in exp_types.iter().enumerate() {
        let mut ret_app = tc.exprs.mk_app_many(
            motives[owner_idx].expr,
            &all_indices[owner_idx]
                .iter()
                .map(|v| v.expr)
                .collect::<Vec<_>>(),
        );
        ret_app = tc.exprs.mk_app(ret_app, majors[owner_idx].expr);
        let mut tail_vars = all_indices[owner_idx].clone();
        tail_vars.push(majors[owner_idx]);
        let rec_tail = close_pis(tc, &tail_vars, ret_app);
        let rec_ty = close_pis(tc, &prefix_vars, rec_tail);

        let mut rules = Vec::new();
        for (minor_idx, shape) in shapes.iter().enumerate() {
            if shape.owner != owner_idx {
                continue;
            }
            let mut ih_terms = Vec::new();
            for (fi, fld) in shape.fields.iter().enumerate() {
                if let Some((ref xs, target_owner, ref target_indices)) =
                    shape_rec_fields[minor_idx][fi]
                {
                    let rec_c = tc
                        .exprs
                        .mk_const(&tc.levels, rec_names_pre[target_owner], &rec_us);
                    let mut call = tc.exprs.mk_app_many(rec_c, &prefix_exprs);
                    call = tc.exprs.mk_app_many(call, target_indices);
                    let applied_fld = tc
                        .exprs
                        .mk_app_many(fld.expr, &xs.iter().map(|v| v.expr).collect::<Vec<_>>());
                    call = tc.exprs.mk_app(call, applied_fld);
                    ih_terms.push(close_lams(tc, xs, call));
                }
            }
            let mut rhs_body = tc.exprs.mk_app_many(
                minors[minor_idx].expr,
                &shape.fields.iter().map(|v| v.expr).collect::<Vec<_>>(),
            );
            rhs_body = tc.exprs.mk_app_many(rhs_body, &ih_terms);
            let rhs_fields = close_lams(tc, &shape.fields, rhs_body);
            let rhs_full = close_lams(tc, &prefix_vars, rhs_fields);
            rules.push(RecRule {
                ctor: shape.ctor.name,
                nfields: shape.fields.len() as u32,
                rhs: rhs_full,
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

#[allow(
    clippy::too_many_arguments,
    reason = "inductive block verification threads cohesive family tables without intermediate heap cloning"
)]
fn verify_inductive_core(
    env: &mut Environment,
    orig_types: &[RawIndType],
    orig_ctors: &[RawCtor],
    exported_recs_opt: Option<&[RawRec]>,
    lparams: &[NameId],
    safety: Safety,
    temp_names: &mut Vec<NameId>,
) -> Result<(), KernelError> {
    let num_params = orig_types[0].num_params as usize;
    let first_ind_name = orig_types[0].name;
    let orig_type_names: Vec<NameId> = orig_types.iter().map(|t| t.name).collect();
    let exported_slice = exported_recs_opt.unwrap_or(&[]);

    let mut reserved_names =
        FlatSet::with_capacity(orig_types.len() + orig_ctors.len() + exported_slice.len() + 16);
    for t in orig_types {
        reserved_names.insert(t.name);
    }
    for c in orig_ctors {
        reserved_names.insert(c.name);
    }
    for r in exported_slice {
        reserved_names.insert(r.name);
    }

    // Step 1: Open uniform parameters on `orig_types[0]`, check all original inductive headers,
    // and pre-insert original inductive types so constructor WF & nested expansion can see them.
    let (
        param_tys_closed,
        result_level,
        mut exp_types,
        mut exp_ctors,
        nested_aux,
        param_fvars_snapshot,
    ) = {
        let mut exp_types: Vec<RawIndType> = orig_types.to_vec();
        let mut exp_ctors: Vec<RawCtor> = orig_ctors.to_vec();
        let mut nested_aux: Vec<NestedAux> = Vec::new();

        // Check headers & open uniform parameters in one `with_tc` session
        let (params, result_level) =
            env.with_tc(|tc| check_ind_headers_in_tc(tc, &mut exp_types, num_params))?;

        // Temporarily insert original inductive types so constructor WF checks pass
        for t in &exp_types {
            env.insert(ConstantInfo {
                name: t.name,
                level_params: lparams.to_vec(),
                ty: t.ty,
                safety,
                order_id: 0,
                kind: DeclKind::Inductive {
                    num_params: t.num_params,
                    num_indices: t.num_indices,
                    ctors: t.ctors.clone(),
                    all: orig_type_names.clone(),
                    is_rec: t.is_rec,
                    is_reflexive: t.is_reflexive,
                },
            })?;
            temp_names.push(t.name);
        }

        // WF-check all original constructors before nested expansion
        for c in &exp_ctors {
            env.check_expr_wf(c.ty, lparams, safety)
                .map_err(|e| KernelError::new(Some(env.names.display(c.name)), e.message))?;
        }

        // Pre-intern collision-free auxiliary name slots only when nested expansion is declared
        let slot_budget = orig_types[0].num_nested as usize;
        let mut aux_slots: Vec<AuxNameSlot> = Vec::with_capacity(slot_budget);
        let mut probe_id = 0usize;
        for slot_i in 0..slot_budget {
            let user_rec = env
                .names
                .mk_str(first_ind_name, &format!("rec_{}", slot_i + 1));
            let (aux_ind, aux_rec, ctor_names) = loop {
                probe_id += 1;
                let cand = env
                    .names
                    .mk_str(first_ind_name, &format!("_nested_{probe_id}"));
                let crec = env.names.mk_str(cand, "rec");
                if env.contains(cand)
                    || reserved_names.contains(&cand)
                    || env.contains(crec)
                    || reserved_names.contains(&crec)
                {
                    continue;
                }
                let mut cnames = Vec::with_capacity(32);
                let mut collision = false;
                for ci in 0..32 {
                    let cn = env.names.mk_str(cand, &format!("ctor_{ci}"));
                    if env.contains(cn) || reserved_names.contains(&cn) {
                        collision = true;
                        break;
                    }
                    cnames.push(cn);
                }
                if !collision {
                    reserved_names.insert(cand);
                    reserved_names.insert(crec);
                    for &cn in &cnames {
                        reserved_names.insert(cn);
                    }
                    break (cand, crec, cnames);
                }
            };
            aux_slots.push(AuxNameSlot {
                aux_ind,
                aux_rec,
                user_rec,
                ctor_names,
            });
        }

        // Expand nested inductive occurrences (if any) across constructors
        let mut next_slot_idx = 0usize;
        let mut cursor = 0usize;
        while cursor < exp_ctors.len() {
            let c_ty = exp_ctors[cursor].ty;
            let c_name = exp_ctors[cursor].name;
            let mut new_aux_to_register: Vec<(NameId, ExprId, Vec<NameId>, u32)> = Vec::new();
            let rewritten_ty = env.with_tc(|tc| {
                check_and_expand_ctor_in_tc(
                    tc,
                    c_name,
                    c_ty,
                    num_params,
                    lparams,
                    &aux_slots,
                    &mut next_slot_idx,
                    &mut exp_types,
                    &mut exp_ctors,
                    &mut nested_aux,
                    &mut new_aux_to_register,
                )
            })?;
            exp_ctors[cursor].ty = rewritten_ty;

            for (aux_name, aux_ty, aux_ctors, aux_nindices) in new_aux_to_register {
                // Allocate collision-free names inside `env.names` already handled via `new_aux`
                env.insert(ConstantInfo {
                    name: aux_name,
                    level_params: lparams.to_vec(),
                    ty: aux_ty,
                    safety,
                    order_id: 0,
                    kind: DeclKind::Inductive {
                        num_params: num_params as u32,
                        num_indices: aux_nindices,
                        ctors: aux_ctors,
                        all: vec![aux_name],
                        is_rec: false,
                        is_reflexive: false,
                    },
                })?;
                temp_names.push(aux_name);
            }
            cursor += 1;
        }

        for t in orig_types {
            if t.num_nested as usize != nested_aux.len() {
                return Err(KernelError::new(
                    Some(env.names.display(t.name)),
                    "numNested does not match actual nested inductive expansion count",
                ));
            }
        }

        (
            params,
            result_level,
            exp_types,
            exp_ctors,
            nested_aux,
            num_params,
        )
    };
    let _ = (param_tys_closed, param_fvars_snapshot);

    // Update `all` across all expanded types so mutual positivity covers auxiliary nested types too
    let expanded_all: Vec<NameId> = exp_types.iter().map(|t| t.name).collect();
    for &tname in &expanded_all {
        env.remove_constant(tname);
    }
    temp_names.clear();
    for t in &mut exp_types {
        t.all.clone_from(&expanded_all);
        env.insert(ConstantInfo {
            name: t.name,
            level_params: lparams.to_vec(),
            ty: t.ty,
            safety,
            order_id: 0,
            kind: DeclKind::Inductive {
                num_params: t.num_params,
                num_indices: t.num_indices,
                ctors: t.ctors.clone(),
                all: expanded_all.clone(),
                is_rec: true,
                is_reflexive: t.is_reflexive,
            },
        })?;
        temp_names.push(t.name);
    }

    // Step 2: Check constructor shapes, field universe bounds, strict positivity,
    // elimination level, and synthesize canonical recursors in one `TypeChecker` session.
    let rec_names_pre: Vec<NameId> = exp_types
        .iter()
        .map(|t| env.names.mk_str(t.name, "rec"))
        .collect();
    let fresh_elim_param = {
        let mut s = "_rec_u".to_owned();
        loop {
            let cand = env.names.mk_str(ANON_NAME, &s);
            if !lparams.contains(&cand) {
                break cand;
            }
            s.push('_');
        }
    };

    let (mut synth_recs, detected_rec, detected_refl) = env.with_tc(|tc| {
        synth_recursors_in_tc(
            tc,
            &exp_types,
            &exp_ctors,
            &expanded_all,
            &orig_type_names,
            lparams,
            num_params,
            result_level,
            safety,
            &rec_names_pre,
            fresh_elim_param,
        )
    })?;

    // Step 3: If nested auxiliaries were expanded, restore original container types/constructors
    // across `exp_ctors[..orig_ctors.len()]` and `synth_recs`!
    if !nested_aux.is_empty() {
        let mut param_vars_restore = Vec::with_capacity(num_params);
        let mut cur_t0 = orig_types[0].ty;
        for pi in 0..num_params {
            let ExprKind::Pi(_, _, dom, body) = env.exprs.kind(cur_t0) else {
                // Fallback if gadget-stripped `exp_types[0].ty` was already canonicalized
                let ExprKind::Pi(_, _, dom2, body2) = env.exprs.kind(exp_types[0].ty) else {
                    unreachable!()
                };
                let _ = (dom2, body2, pi);
                break;
            };
            let fv = env.exprs.mk_fvar(pi as FVarId);
            param_vars_restore.push(pi as FVarId);
            cur_t0 = env.exprs.instantiate1(body, fv);
            let _ = dom;
        }
        // Always use `0..num_params` `FVarId`s matching `rewrite_nested_expr`'s `p_vars`!
        let p_fvars: Vec<FVarId> = (0..num_params as FVarId).collect();

        for (aux_i, aux) in nested_aux.iter().enumerate() {
            let rec_idx = orig_types.len() + aux_i;
            synth_recs[rec_idx].name = aux.user_rec;
            for rule in &mut synth_recs[rec_idx].rules {
                if let Some(&(_, orig_c)) = aux.ctors.iter().find(|&&(ac, _)| ac == rule.ctor) {
                    rule.ctor = orig_c;
                }
            }
        }
        for c in exp_ctors.iter_mut().take(orig_ctors.len()) {
            c.ty = restore_nested_expr(env, c.ty, lparams, &p_fvars, &nested_aux)?;
        }
        for r in &mut synth_recs {
            r.ty = restore_nested_expr(env, r.ty, lparams, &p_fvars, &nested_aux)?;
            r.all.clone_from(&orig_type_names);
            for rule in &mut r.rules {
                rule.rhs = restore_nested_expr(env, rule.rhs, lparams, &p_fvars, &nested_aux)?;
            }
        }
    }

    // Step 4: Validate recursion metadata & exported recursors against synthesized recursors!
    if let Some(exported_recs) = exported_recs_opt {
        if exported_recs.len() != synth_recs.len() {
            return Err(KernelError::new(
                Some(env.names.display(first_ind_name)),
                format!(
                    "recursor count mismatch: expected {}, got {}",
                    synth_recs.len(),
                    exported_recs.len()
                ),
            ));
        }
        for t in orig_types {
            if t.is_rec != detected_rec {
                return Err(KernelError::new(
                    Some(env.names.display(t.name)),
                    "inductive isRec flag mismatch",
                ));
            }
            if t.is_reflexive != detected_refl {
                return Err(KernelError::new(
                    Some(env.names.display(t.name)),
                    "inductive isReflexive flag mismatch",
                ));
            }
        }

        for c in orig_ctors {
            env.insert(ConstantInfo {
                name: c.name,
                level_params: c.level_params.clone(),
                ty: c.ty,
                safety,
                order_id: 0,
                kind: DeclKind::Constructor {
                    induct: c.induct,
                    cidx: c.cidx,
                    num_params: c.num_params,
                    num_fields: c.num_fields,
                },
            })?;
            temp_names.push(c.name);
        }

        for sr in &synth_recs {
            let Some(er) = exported_recs.iter().find(|r| r.name == sr.name) else {
                return Err(KernelError::new(
                    Some(env.names.display(sr.name)),
                    "missing or misnamed recursor",
                ));
            };
            if er.all != sr.all
                || er.num_params != sr.num_params
                || er.num_indices != sr.num_indices
                || er.num_motives != sr.num_motives
                || er.num_minors != sr.num_minors
                || er.k != sr.k
                || er.rules.len() != sr.rules.len()
            {
                return Err(KernelError::new(
                    Some(env.names.display(er.name)),
                    "recursor header metadata mismatch",
                ));
            }
            if er.level_params.len() != sr.level_params.len() {
                return Err(KernelError::new(
                    Some(env.names.display(er.name)),
                    "recursor universe parameter count mismatch (invalid large elimination)",
                ));
            }
            let extra = sr.level_params.len() - lparams.len();
            if er.level_params[extra..] != *lparams {
                return Err(KernelError::new(
                    Some(env.names.display(er.name)),
                    "recursor trailing universe parameters do not match inductive levelParams",
                ));
            }
            let er_us: Vec<LevelId> = er
                .level_params
                .iter()
                .map(|&p| env.levels.mk_param(p))
                .collect();
            let expected_rec_ty =
                env.exprs
                    .subst_levels(&mut env.levels, sr.ty, &sr.level_params, &er_us);

            if er.ty != expected_rec_ty {
                env.check_expr_wf(er.ty, &er.level_params, safety)
                    .map_err(|e| KernelError::new(Some(env.names.display(er.name)), e.message))?;
                let stripped_er_ty = strip_all_gadgets_in_expr(env, er.ty)?;
                if stripped_er_ty != expected_rec_ty {
                    return Err(KernelError::new(
                        Some(env.names.display(er.name)),
                        "recursor type does not match canonical synthesized recursor signature",
                    ));
                }
            }
        }

        for sr in &synth_recs {
            env.insert(ConstantInfo {
                name: sr.name,
                level_params: sr.level_params.clone(),
                ty: sr.ty,
                safety,
                order_id: 0,
                kind: DeclKind::Recursor {
                    all: sr.all.clone(),
                    num_params: sr.num_params,
                    num_indices: sr.num_indices,
                    num_motives: sr.num_motives,
                    num_minors: sr.num_minors,
                    rules: Vec::new(),
                    k: sr.k,
                },
            })?;
            temp_names.push(sr.name);
        }

        for sr in &synth_recs {
            let er = exported_recs
                .iter()
                .find(|r| r.name == sr.name)
                .expect("verified recursor");
            let er_us: Vec<LevelId> = er
                .level_params
                .iter()
                .map(|&p| env.levels.mk_param(p))
                .collect();
            for (srule, erule) in sr.rules.iter().zip(&er.rules) {
                if erule.ctor != srule.ctor || erule.nfields != srule.nfields {
                    return Err(KernelError::new(
                        Some(env.names.display(er.name)),
                        "recursor rule constructor or nfields mismatch",
                    ));
                }
                let expected_rhs =
                    env.exprs
                        .subst_levels(&mut env.levels, srule.rhs, &sr.level_params, &er_us);
                if erule.rhs != expected_rhs {
                    env.check_expr_wf(erule.rhs, &er.level_params, safety)
                        .map_err(|e| {
                            KernelError::new(Some(env.names.display(er.name)), e.message)
                        })?;
                    let stripped_rhs = strip_all_gadgets_in_expr(env, erule.rhs)?;
                    if stripped_rhs != expected_rhs {
                        return Err(KernelError::new(
                            Some(env.names.display(er.name)),
                            "recursor rule RHS does not match canonical synthesized computation rule",
                        ));
                    }
                }
            }
        }
    } else {
        for sr in &synth_recs {
            if env.contains(sr.name) {
                return Err(KernelError::new(
                    Some(env.names.display(sr.name)),
                    "duplicate synthesized recursor name",
                ));
            }
        }
    }

    // Step 5: Remove temporary expanded types and commit final verified original types,
    // original constructors, and verified/synthesized recursors!
    for n in temp_names.drain(..) {
        env.remove_constant(n);
    }
    for t in orig_types {
        env.insert(ConstantInfo {
            name: t.name,
            level_params: t.level_params.clone(),
            ty: t.ty,
            safety,
            order_id: 0,
            kind: DeclKind::Inductive {
                num_params: t.num_params,
                num_indices: t.num_indices,
                ctors: t.ctors.clone(),
                all: orig_type_names.clone(),
                is_rec: detected_rec,
                is_reflexive: detected_refl,
            },
        })?;
    }
    for c in orig_ctors {
        env.insert(ConstantInfo {
            name: c.name,
            level_params: c.level_params.clone(),
            ty: c.ty,
            safety,
            order_id: 0,
            kind: DeclKind::Constructor {
                induct: c.induct,
                cidx: c.cidx,
                num_params: c.num_params,
                num_fields: c.num_fields,
            },
        })?;
    }
    let final_recs: &[RawRec] = exported_recs_opt.unwrap_or(&synth_recs);
    for er in final_recs {
        env.insert(ConstantInfo {
            name: er.name,
            level_params: er.level_params.clone(),
            ty: er.ty,
            safety,
            order_id: 0,
            kind: DeclKind::Recursor {
                all: er.all.clone(),
                num_params: er.num_params,
                num_indices: er.num_indices,
                num_motives: er.num_motives,
                num_minors: er.num_minors,
                rules: er.rules.clone(),
                k: er.k,
            },
        })?;
    }
    Ok(())
}

const ANON_NAME: NameId = 0;

fn strip_all_gadgets_in_expr(env: &mut Environment, root: ExprId) -> Result<ExprId, KernelError> {
    let mut memo: FlatMap<ExprId, ExprId> = FlatMap::new();
    env.with_tc(|tc| strip_gadgets_rec(tc.env, tc, root, &mut memo))
}

fn strip_gadgets_rec(
    env: &Environment,
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    memo: &mut FlatMap<ExprId, ExprId>,
) -> Result<ExprId, KernelError> {
    if let Some(&r) = memo.get(&e) {
        return Ok(r);
    }
    let e_mat = if matches!(tc.exprs.kind(e), ExprKind::Subst(_, _)) {
        tc.exprs.materialize_subst(e)
    } else {
        e
    };
    let mut args = Vec::new();
    let head = tc.exprs.unfold_apps(e_mat, &mut args);
    if let ExprKind::Const(cname, _) = tc.exprs.kind(head) {
        let is_gadget = ((cname == env.wk.out_param || cname == env.wk.semi_out_param)
            && args.len() == 1)
            || ((cname == env.wk.opt_param || cname == env.wk.auto_param) && args.len() == 2);
        if is_gadget {
            let r = strip_gadgets_rec(env, tc, args[0], memo)?;
            memo.insert(e, r);
            return Ok(r);
        }
    }
    let r = match tc.exprs.kind(e_mat) {
        ExprKind::App(f, a) => {
            let nf = strip_gadgets_rec(env, tc, f, memo)?;
            let na = strip_gadgets_rec(env, tc, a, memo)?;
            tc.exprs.mk_app(nf, na)
        }
        ExprKind::Pi(n, bi, d, b) => {
            let nd = strip_gadgets_rec(env, tc, d, memo)?;
            let nb = strip_gadgets_rec(env, tc, b, memo)?;
            tc.exprs.mk_pi(n, bi, nd, nb)
        }
        ExprKind::Lam(n, bi, d, b) => {
            let nd = strip_gadgets_rec(env, tc, d, memo)?;
            let nb = strip_gadgets_rec(env, tc, b, memo)?;
            tc.exprs.mk_lam(n, bi, nd, nb)
        }
        ExprKind::Let(n, d, v, b) => {
            let nd = strip_gadgets_rec(env, tc, d, memo)?;
            let nv = strip_gadgets_rec(env, tc, v, memo)?;
            let nb = strip_gadgets_rec(env, tc, b, memo)?;
            tc.exprs.mk_let(n, nd, nv, nb)
        }
        ExprKind::Proj(sn, idx, s) => {
            let ns = strip_gadgets_rec(env, tc, s, memo)?;
            tc.exprs.mk_proj(sn, idx, ns)
        }
        _ => e,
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
    let mut args = Vec::new();
    let head = tc.exprs.unfold_apps_raw(e, &mut args);
    let ExprKind::Const(cname, sl) = tc.exprs.kind(head) else {
        return None;
    };
    let owner = exp_types.iter().position(|t| t.name == cname)?;
    let us = tc.exprs.level_slice(sl);
    if us != ind_us {
        return None;
    }
    let np = params.len();
    let ni = exp_types[owner].num_indices as usize;
    if args.len() != np + ni {
        return None;
    }
    for i in 0..np {
        if args[i] != params[i].expr {
            return None;
        }
    }
    let indices = args[np..].to_vec();
    if indices
        .iter()
        .any(|&idx| expr_mentions_any_const(tc, idx, all_names))
    {
        return None;
    }
    Some((owner, indices))
}

fn check_strict_positivity(
    tc: &mut TypeChecker<'_>,
    ty: ExprId,
    exp_types: &[RawIndType],
    all_names: &[NameId],
    ind_us: &[LevelId],
    params: &[LocalVar],
) -> Result<(), KernelError> {
    if !expr_mentions_any_const(tc, ty, all_names) {
        return Ok(());
    }
    let w = tc.whnf(ty)?;
    if !expr_mentions_any_const(tc, w, all_names) {
        return Ok(());
    }
    if let Some((pi_inner, dom, body, penv)) = tc.exprs.as_pi(w) {
        if expr_mentions_any_const(tc, dom, all_names) {
            return Err(KernelError::new(
                None,
                "non-positive occurrence of inductive type in constructor field domain",
            ));
        }
        let fv = push_var(tc, dom);
        let opened = tc.exprs.mk_subst_peeled(body, pi_inner, penv, &[fv.expr]);
        check_strict_positivity(tc, opened, exp_types, all_names, ind_us, params)
    } else if match_ind_app(tc, w, exp_types, all_names, ind_us, params).is_some() {
        Ok(())
    } else {
        Err(KernelError::new(
            None,
            "invalid non-strictly-positive recursive occurrence of inductive type",
        ))
    }
}

type RecFieldInfo = (Vec<LocalVar>, usize, Vec<ExprId>);

fn extract_rec_field(
    tc: &mut TypeChecker<'_>,
    ty: ExprId,
    exp_types: &[RawIndType],
    all_names: &[NameId],
    ind_us: &[LevelId],
    params: &[LocalVar],
) -> Result<Option<RecFieldInfo>, KernelError> {
    if !expr_mentions_any_const(tc, ty, all_names) {
        return Ok(None);
    }
    let mut cur = ty;
    let mut xs = Vec::new();
    loop {
        let w = tc.whnf(cur)?;
        if let Some((pi_inner, dom, body, penv)) = tc.exprs.as_pi(w) {
            let fv = push_var(tc, dom);
            xs.push(fv);
            cur = tc.exprs.mk_subst_peeled(body, pi_inner, penv, &[fv.expr]);
        } else {
            return Ok(match_ind_app(tc, w, exp_types, all_names, ind_us, params)
                .map(|(owner, idxs)| (xs, owner, idxs)));
        }
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "nested inductive elimination threads expansion state without extra wrapper structs"
)]
fn rewrite_nested_expr(
    tc: &mut TypeChecker<'_>,
    e: ExprId,
    p_vars: &[LocalVar],
    allowed_fvars: &[FVarId],
    active_inds: &[NameId],
    u_level_args: &[LevelId],
    lparams: &[NameId],
    aux_slots: &[AuxNameSlot],
    next_slot_idx: &mut usize,
    exp_types: &mut Vec<RawIndType>,
    exp_ctors: &mut Vec<RawCtor>,
    nested_aux: &mut Vec<NestedAux>,
    new_aux_to_register: &mut Vec<(NameId, ExprId, Vec<NameId>, u32)>,
) -> Result<ExprId, KernelError> {
    if !expr_mentions_any_const(tc, e, active_inds) {
        return Ok(e);
    }
    let e = if matches!(tc.exprs.kind(e), ExprKind::Subst(_, _)) {
        tc.exprs.materialize_subst(e)
    } else {
        e
    };

    let mut args = Vec::new();
    let head = tc.exprs.unfold_apps(e, &mut args);
    if let ExprKind::Const(cname, sl) = tc.exprs.kind(head)
        && !active_inds.contains(&cname)
        && let Some(c_info) = tc.lookup_const(cname)
        && let DeclKind::Inductive {
            num_params: c_np,
            ref all,
            ..
        } = c_info.kind
    {
        let cnp = c_np as usize;
        if args.len() >= cnp {
            let c_params = &args[..cnp];
            if c_params
                .iter()
                .any(|&a| expr_mentions_any_const(tc, a, active_inds))
            {
                let mut fvs = FlatSet::new();
                for &a in c_params {
                    collect_fvars(tc, a, &mut fvs);
                }
                for &fv in fvs.iter() {
                    if !allowed_fvars.contains(&fv) {
                        return Err(KernelError::new(
                            None,
                            "nested inductive parameter depends on constructor-local binder",
                        ));
                    }
                }

                let c_us: Vec<LevelId> = tc.exprs.level_slice(sl).to_vec();
                let container_head = tc.exprs.mk_const(&tc.levels, cname, &c_us);
                let container_app = tc.exprs.mk_app_many(container_head, c_params);

                let aux_ind = if let Some(existing) =
                    nested_aux.iter().find(|a| a.container_app == container_app)
                {
                    existing.aux_ind
                } else {
                    let family_members = all.clone();
                    let mut matched_aux = None;
                    for member in family_members {
                        let Some(m_info) = tc.lookup_const(member) else {
                            return Err(KernelError::new(None, "missing nested container member"));
                        };
                        let DeclKind::Inductive {
                            num_indices: m_ni,
                            ctors: ref m_ctors,
                            ..
                        } = m_info.kind
                        else {
                            return Err(KernelError::new(None, "invalid nested container member"));
                        };
                        let m_ctors_cloned = m_ctors.clone();
                        let m_lp = m_info.level_params.clone();
                        let m_ty = m_info.ty;
                        if m_lp.len() != c_us.len() {
                            return Err(KernelError::new(
                                None,
                                "nested container universe mismatch",
                            ));
                        }
                        if *next_slot_idx >= aux_slots.len() || m_ctors_cloned.len() > 32 {
                            return Err(KernelError::new(
                                None,
                                "nested inductive exceeds declared numNested budget",
                            ));
                        }
                        let slot = &aux_slots[*next_slot_idx];
                        *next_slot_idx += 1;

                        let m_ty_sub = tc.exprs.subst_levels(&mut tc.levels, m_ty, &m_lp, &c_us);
                        let m_ty_spec = instantiate_pi_params(tc, m_ty_sub, c_params)?;
                        let aux_ty = close_pis(tc, p_vars, m_ty_spec);

                        let mut aux_ctor_names = Vec::with_capacity(m_ctors_cloned.len());
                        let mut paired_ctors = Vec::with_capacity(m_ctors_cloned.len());
                        for (ci, &orig_cname) in m_ctors_cloned.iter().enumerate() {
                            let Some(oc_info) = tc.lookup_const(orig_cname) else {
                                return Err(KernelError::new(
                                    None,
                                    "missing nested container constructor",
                                ));
                            };
                            let DeclKind::Constructor {
                                num_fields: oc_nf, ..
                            } = oc_info.kind
                            else {
                                return Err(KernelError::new(
                                    None,
                                    "invalid nested container constructor",
                                ));
                            };
                            let oc_ty = oc_info.ty;
                            let oc_lp = oc_info.level_params.clone();
                            let cty_sub =
                                tc.exprs.subst_levels(&mut tc.levels, oc_ty, &oc_lp, &c_us);
                            let cty_spec = instantiate_pi_params(tc, cty_sub, c_params)?;
                            let aux_cty = close_pis(tc, p_vars, cty_spec);
                            let aux_cname = slot.ctor_names[ci];
                            exp_ctors.push(RawCtor {
                                name: aux_cname,
                                level_params: lparams.to_vec(),
                                ty: aux_cty,
                                induct: slot.aux_ind,
                                cidx: ci as u32,
                                num_params: p_vars.len() as u32,
                                num_fields: oc_nf,
                                unsafe_decl: false,
                            });
                            aux_ctor_names.push(aux_cname);
                            paired_ctors.push((aux_cname, orig_cname));
                        }

                        exp_types.push(RawIndType {
                            name: slot.aux_ind,
                            level_params: lparams.to_vec(),
                            ty: aux_ty,
                            num_params: p_vars.len() as u32,
                            num_indices: m_ni,
                            all: Vec::new(),
                            ctors: aux_ctor_names.clone(),
                            num_nested: 0,
                            is_rec: false,
                            is_reflexive: false,
                            unsafe_decl: false,
                        });
                        new_aux_to_register.push((slot.aux_ind, aux_ty, aux_ctor_names, m_ni));
                        let member_head = tc.exprs.mk_const(&tc.levels, member, &c_us);
                        let member_app = tc.exprs.mk_app_many(member_head, c_params);
                        nested_aux.push(NestedAux {
                            aux_ind: slot.aux_ind,
                            aux_rec: slot.aux_rec,
                            user_rec: slot.user_rec,
                            container_app: member_app,
                            ctors: paired_ctors,
                        });
                        if member == cname {
                            matched_aux = Some(slot.aux_ind);
                        }
                    }
                    matched_aux.ok_or_else(|| {
                        KernelError::new(None, "nested container absent from its own mutual family")
                    })?
                };

                let mut rewritten_rest = Vec::with_capacity(args.len() - cnp);
                for &ra in &args[cnp..] {
                    rewritten_rest.push(rewrite_nested_expr(
                        tc,
                        ra,
                        p_vars,
                        allowed_fvars,
                        active_inds,
                        u_level_args,
                        lparams,
                        aux_slots,
                        next_slot_idx,
                        exp_types,
                        exp_ctors,
                        nested_aux,
                        new_aux_to_register,
                    )?);
                }
                let aux_c = tc.exprs.mk_const(&tc.levels, aux_ind, u_level_args);
                let mut repl = tc
                    .exprs
                    .mk_app_many(aux_c, &p_vars.iter().map(|v| v.expr).collect::<Vec<_>>());
                repl = tc.exprs.mk_app_many(repl, &rewritten_rest);
                return Ok(repl);
            }
        }
    }

    match tc.exprs.kind(e) {
        ExprKind::App(f, a) => {
            let nf = rewrite_nested_expr(
                tc,
                f,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            let na = rewrite_nested_expr(
                tc,
                a,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            Ok(tc.exprs.mk_app(nf, na))
        }
        ExprKind::Pi(_, bi, dom, body) => {
            let nd = rewrite_nested_expr(
                tc,
                dom,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            let fv = push_var(tc, nd);
            let opened = tc.exprs.instantiate1(body, fv.expr);
            let nb_open = rewrite_nested_expr(
                tc,
                opened,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            let nb = tc.exprs.abstract_fvars(nb_open, &[fv.fvar]);
            Ok(tc.exprs.mk_pi(0, bi, nd, nb))
        }
        ExprKind::Lam(_, bi, dom, body) => {
            let nd = rewrite_nested_expr(
                tc,
                dom,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            let fv = push_var(tc, nd);
            let opened = tc.exprs.instantiate1(body, fv.expr);
            let nb_open = rewrite_nested_expr(
                tc,
                opened,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            let nb = tc.exprs.abstract_fvars(nb_open, &[fv.fvar]);
            Ok(tc.exprs.mk_lam(0, bi, nd, nb))
        }
        ExprKind::Let(_, dom, val, body) => {
            let nd = rewrite_nested_expr(
                tc,
                dom,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            let nv = rewrite_nested_expr(
                tc,
                val,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            let fv = push_var(tc, nd);
            let opened = tc.exprs.instantiate1(body, fv.expr);
            let nb_open = rewrite_nested_expr(
                tc,
                opened,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            let nb = tc.exprs.abstract_fvars(nb_open, &[fv.fvar]);
            Ok(tc.exprs.mk_let(0, nd, nv, nb))
        }
        ExprKind::Proj(sn, idx, s) => {
            let ns = rewrite_nested_expr(
                tc,
                s,
                p_vars,
                allowed_fvars,
                active_inds,
                u_level_args,
                lparams,
                aux_slots,
                next_slot_idx,
                exp_types,
                exp_ctors,
                nested_aux,
                new_aux_to_register,
            )?;
            Ok(tc.exprs.mk_proj(sn, idx, ns))
        }
        _ => Ok(e),
    }
}

fn restore_nested_expr(
    env: &mut Environment,
    root: ExprId,
    lparams: &[NameId],
    param_fvars: &[FVarId],
    nested_aux: &[NestedAux],
) -> Result<ExprId, KernelError> {
    let mut memo: FlatMap<ExprId, ExprId> = FlatMap::new();
    restore_nested_rec(env, root, lparams, param_fvars, nested_aux, &mut memo)
}

fn restore_nested_rec(
    env: &mut Environment,
    e: ExprId,
    lparams: &[NameId],
    param_fvars: &[FVarId],
    nested_aux: &[NestedAux],
    memo: &mut FlatMap<ExprId, ExprId>,
) -> Result<ExprId, KernelError> {
    // Only memoize closed subterms so loose `bvar`s inside `container_app` substitutions never collide!
    let can_memo = env.exprs.loose_bvar_range(e) == 0;
    if can_memo && let Some(&cached) = memo.get(&e) {
        return Ok(cached);
    }
    let e = if matches!(env.exprs.kind(e), ExprKind::Subst(_, _)) {
        env.exprs.materialize_subst(e)
    } else {
        e
    };

    let mut args = Vec::new();
    let head = env.exprs.unfold_apps(e, &mut args);
    if let ExprKind::Const(cname, sl) = env.exprs.kind(head) {
        for aux in nested_aux {
            if cname == aux.aux_rec {
                let us: Vec<LevelId> = env.exprs.level_slice(sl).to_vec();
                let new_head = env.exprs.mk_const(&env.levels, aux.user_rec, &us);
                let mut rebuilt_args = Vec::with_capacity(args.len());
                for &a in &args {
                    rebuilt_args.push(restore_nested_rec(
                        env,
                        a,
                        lparams,
                        param_fvars,
                        nested_aux,
                        memo,
                    )?);
                }
                let r = env.exprs.mk_app_many(new_head, &rebuilt_args);
                if can_memo {
                    memo.insert(e, r);
                }
                return Ok(r);
            }
            let matched_ctor = aux.ctors.iter().find(|&&(ac, _)| ac == cname);
            if cname == aux.aux_ind || matched_ctor.is_some() {
                let np = param_fvars.len();
                if args.len() < np {
                    return Err(KernelError::new(
                        None,
                        "unsaturated nested auxiliary application during restoration",
                    ));
                }
                let us: Vec<LevelId> = env.exprs.level_slice(sl).to_vec();
                let mut inst_app =
                    env.exprs
                        .subst_levels(&mut env.levels, aux.container_app, lparams, &us);
                // Replace `param_fvars` (`0..np`) in `inst_app` with restored `args[0..np]` simultaneously!
                // Using `abstract_fvars` + `instantiate_rev` avoids any loose-bvar capture (`nested-name-capture`)!
                let mut restored_pargs = Vec::with_capacity(np);
                for &pa in &args[..np] {
                    restored_pargs.push(restore_nested_rec(
                        env,
                        pa,
                        lparams,
                        param_fvars,
                        nested_aux,
                        memo,
                    )?);
                }
                let abstracted = env.exprs.abstract_fvars(inst_app, param_fvars);
                // `abstract_fvars` binds `param_fvars[0]` to outermost (`bvar (np-1)`) and `param_fvars[np-1]` to `bvar 0`,
                // while `instantiate_rev(e, subst)` maps `bvar i` -> `subst[subst.len() - 1 - i]`, so `subst = &restored_pargs` matches 1-to-1!
                inst_app = env.exprs.instantiate_rev(abstracted, &restored_pargs);

                let base = if let Some(&(_, orig_ctor)) = matched_ctor {
                    let mut c_args = Vec::new();
                    let c_head = env.exprs.unfold_apps(inst_app, &mut c_args);
                    let ExprKind::Const(_, c_sl) = env.exprs.kind(c_head) else {
                        return Err(KernelError::new(
                            None,
                            "invalid nested container restoration",
                        ));
                    };
                    let c_us: Vec<LevelId> = env.exprs.level_slice(c_sl).to_vec();
                    let orig_c = env.exprs.mk_const(&env.levels, orig_ctor, &c_us);
                    env.exprs.mk_app_many(orig_c, &c_args)
                } else {
                    inst_app
                };

                let mut tail_args = Vec::with_capacity(args.len() - np);
                for &ta in &args[np..] {
                    tail_args.push(restore_nested_rec(
                        env,
                        ta,
                        lparams,
                        param_fvars,
                        nested_aux,
                        memo,
                    )?);
                }
                let r = env.exprs.mk_app_many(base, &tail_args);
                if can_memo {
                    memo.insert(e, r);
                }
                return Ok(r);
            }
        }
    }

    let r = match env.exprs.kind(e) {
        ExprKind::App(f, a) => {
            let nf = restore_nested_rec(env, f, lparams, param_fvars, nested_aux, memo)?;
            let na = restore_nested_rec(env, a, lparams, param_fvars, nested_aux, memo)?;
            env.exprs.mk_app(nf, na)
        }
        ExprKind::Pi(n, bi, d, b) => {
            let nd = restore_nested_rec(env, d, lparams, param_fvars, nested_aux, memo)?;
            let nb = restore_nested_rec(env, b, lparams, param_fvars, nested_aux, memo)?;
            env.exprs.mk_pi(n, bi, nd, nb)
        }
        ExprKind::Lam(n, bi, d, b) => {
            let nd = restore_nested_rec(env, d, lparams, param_fvars, nested_aux, memo)?;
            let nb = restore_nested_rec(env, b, lparams, param_fvars, nested_aux, memo)?;
            env.exprs.mk_lam(n, bi, nd, nb)
        }
        ExprKind::Let(n, d, v, b) => {
            let nd = restore_nested_rec(env, d, lparams, param_fvars, nested_aux, memo)?;
            let nv = restore_nested_rec(env, v, lparams, param_fvars, nested_aux, memo)?;
            let nb = restore_nested_rec(env, b, lparams, param_fvars, nested_aux, memo)?;
            env.exprs.mk_let(n, nd, nv, nb)
        }
        ExprKind::Proj(sn, idx, s) => {
            let ns = restore_nested_rec(env, s, lparams, param_fvars, nested_aux, memo)?;
            env.exprs.mk_proj(sn, idx, ns)
        }
        _ => e,
    };
    if can_memo {
        memo.insert(e, r);
    }
    Ok(r)
}
