// SPDX-License-Identifier: BSD-2-Clause

//! Certifying proof solvers (`refl`, `simp`, `ring`, `linarith`) over [`ScopedTcSession`].
//!
//! Every solver operates in `FVar`-opened space on a persistent [`ScopedTcSession`] (reusing all
//! 21 kernel `TypeChecker` caches across scopes) and returns an explicit CIC proof [`ExprId`]
//! verified directly by `TypeChecker` with zero trusted-axiom shortcuts.

pub mod linarith;
pub mod ring;
pub mod simp;

use std::collections::HashMap;
use std::fmt;

use crate::env::Environment;
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::level::{LevelArena, LevelId, NameId};
use crate::syntax::{NatLit, format_name, lookup_dotted_name};
use crate::tc::ScopedTcSession;

pub use linarith::prove_linarith;
pub use ring::prove_ring;
pub use simp::prove_simp;

/// Diagnostic error returned when a certifying tactic cannot close a goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SolveError {
    /// Human-readable reason why proof search or kernel certification failed.
    pub message: String,
}

impl SolveError {
    pub(crate) fn new(msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
        }
    }
}

impl fmt::Display for SolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for SolveError {}

/// Scoped hypothesis or active dictionary value passed to certifying tactics.
#[derive(Clone, Copy, Debug)]
pub struct HypEntry {
    /// Optional surface binder name.
    pub name: Option<NameId>,
    /// Proof or dictionary expression (either `BVar`-scoped at `tc.depth()` or closed).
    pub expr: ExprId,
    /// Proposition or typeclass expression of `expr`.
    pub ty: ExprId,
}

/// Certifies an equality goal `@Eq.{u}(ty, lhs, rhs)` via kernel definitional equality (`@Eq.refl`).
pub fn prove_refl(tc: &mut ScopedTcSession<'_>, goal_bvar: ExprId) -> Result<ExprId, SolveError> {
    let goal_open = tc.open_bvars(goal_bvar);
    let (u, ty, lhs, rhs) = as_eq_open(tc, goal_open)
        .ok_or_else(|| SolveError::new("`lk.refl()` requires an equality goal `lhs == rhs`"))?;
    let ok = tc
        .is_def_eq_open(lhs, rhs)
        .map_err(|e| SolveError::new(format!("kernel def_eq error in `refl`: {e}")))?;
    if !ok {
        return Err(SolveError::new(
            "`lk.refl()` failed: sides are not definitionally equal",
        ));
    }
    let pf_open = mk_eq_refl(tc, u, ty, lhs)?;
    Ok(tc.close_to_bvars(pf_open))
}

pub(crate) fn open_hyps(tc: &mut ScopedTcSession<'_>, hyps: &[HypEntry]) -> Vec<HypEntry> {
    hyps.iter()
        .map(|h| HypEntry {
            name: h.name,
            expr: tc.open_bvars(h.expr),
            ty: tc.open_bvars(h.ty),
        })
        .collect()
}

pub(crate) fn lookup_const(env: &Environment, dotted: &str) -> Option<NameId> {
    let id = lookup_dotted_name(&env.names, dotted)?;
    env.contains(id).then_some(id)
}

pub(crate) fn mk_const_open(
    tc: &mut ScopedTcSession<'_>,
    dotted: &str,
    us: &[LevelId],
) -> Result<ExprId, SolveError> {
    let id = lookup_const(tc.tc.env, dotted)
        .ok_or_else(|| SolveError::new(format!("missing kernel constant `{dotted}`")))?;
    Ok(tc.tc.exprs.mk_const(&tc.tc.levels, id, us))
}

pub(crate) fn as_eq_open(
    tc: &mut ScopedTcSession<'_>,
    e_open: ExprId,
) -> Option<(LevelId, ExprId, ExprId, ExprId)> {
    if let Some(t) = match_eq_raw(tc, e_open) {
        return Some(t);
    }
    let w = tc.whnf_open(e_open).ok()?;
    match_eq_raw(tc, w)
}

fn match_eq_raw(
    tc: &mut ScopedTcSession<'_>,
    e: ExprId,
) -> Option<(LevelId, ExprId, ExprId, ExprId)> {
    let mut args = Vec::new();
    let head = tc.tc.exprs.unfold_apps(e, &mut args);
    if args.len() != 3 {
        return None;
    }
    let ExprKind::Const(cname, sl) = tc.tc.exprs.kind(head) else {
        return None;
    };
    if lookup_const(tc.tc.env, "Eq") != Some(cname) {
        return None;
    }
    let &[u] = tc.tc.exprs.level_slice(sl) else {
        return None;
    };
    Some((u, args[0], args[1], args[2]))
}

pub(crate) fn mk_eq_app(
    tc: &mut ScopedTcSession<'_>,
    u: LevelId,
    ty: ExprId,
    lhs: ExprId,
    rhs: ExprId,
) -> Result<ExprId, SolveError> {
    let eq_c = mk_const_open(tc, "Eq", &[u])?;
    Ok(tc.tc.exprs.mk_app_many(eq_c, &[ty, lhs, rhs]))
}

pub(crate) fn mk_eq_refl(
    tc: &mut ScopedTcSession<'_>,
    u: LevelId,
    ty: ExprId,
    a: ExprId,
) -> Result<ExprId, SolveError> {
    let c = mk_const_open(tc, "Eq.refl", &[u])?;
    Ok(tc.tc.exprs.mk_app_many(c, &[ty, a]))
}

pub(crate) fn mk_eq_symm(
    tc: &mut ScopedTcSession<'_>,
    u: LevelId,
    ty: ExprId,
    a: ExprId,
    b: ExprId,
    h_ab: ExprId,
) -> Result<ExprId, SolveError> {
    if a == b {
        return mk_eq_refl(tc, u, ty, a);
    }
    if let Some(id) = lookup_const(tc.tc.env, "Eq.symm") {
        let c = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[ty, a, b, h_ab]));
    }
    // `@Eq.rec.{0, u}(ty, a, fun x _ => Eq ty x a, Eq.refl ty a, b, h_ab)`
    let rec_c = mk_const_open(tc, "Eq.rec", &[LevelArena::ZERO, u])?;
    let b0 = tc.tc.exprs.mk_bvar(0);
    let b1 = tc.tc.exprs.mk_bvar(1);
    let ty_1 = tc.tc.exprs.lift_loose_bvars(ty, 0, 1);
    let ty_2 = tc.tc.exprs.lift_loose_bvars(ty, 0, 2);
    let a_1 = tc.tc.exprs.lift_loose_bvars(a, 0, 1);
    let a_2 = tc.tc.exprs.lift_loose_bvars(a, 0, 2);
    let eq_a_x = mk_eq_app(tc, u, ty_1, a_1, b0)?;
    let eq_x_a = mk_eq_app(tc, u, ty_2, b1, a_2)?;
    let inner = tc.tc.exprs.mk_lam(0, BinderInfo::Default, eq_a_x, eq_x_a);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, ty, inner);
    let refl_a = mk_eq_refl(tc, u, ty, a)?;
    Ok(tc
        .tc
        .exprs
        .mk_app_many(rec_c, &[ty, a, motive, refl_a, b, h_ab]))
}

pub(crate) fn mk_eq_trans(
    tc: &mut ScopedTcSession<'_>,
    u: LevelId,
    ty: ExprId,
    (a, b, c_e): (ExprId, ExprId, ExprId),
    h_ab: ExprId,
    h_bc: ExprId,
) -> Result<ExprId, SolveError> {
    if a == b {
        return Ok(h_bc);
    }
    if b == c_e {
        return Ok(h_ab);
    }
    if let Some(id) = lookup_const(tc.tc.env, "Eq.trans") {
        let c = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[ty, a, b, c_e, h_ab, h_bc]));
    }
    // `@Eq.rec.{0, u}(ty, b, fun x _ => Eq ty a x, h_ab, c_e, h_bc)`
    let rec_c = mk_const_open(tc, "Eq.rec", &[LevelArena::ZERO, u])?;
    let b0 = tc.tc.exprs.mk_bvar(0);
    let b1 = tc.tc.exprs.mk_bvar(1);
    let ty_1 = tc.tc.exprs.lift_loose_bvars(ty, 0, 1);
    let ty_2 = tc.tc.exprs.lift_loose_bvars(ty, 0, 2);
    let a_2 = tc.tc.exprs.lift_loose_bvars(a, 0, 2);
    let b_1 = tc.tc.exprs.lift_loose_bvars(b, 0, 1);
    let eq_b_x = mk_eq_app(tc, u, ty_1, b_1, b0)?;
    let eq_a_x = mk_eq_app(tc, u, ty_2, a_2, b1)?;
    let inner = tc.tc.exprs.mk_lam(0, BinderInfo::Default, eq_b_x, eq_a_x);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, ty, inner);
    Ok(tc
        .tc
        .exprs
        .mk_app_many(rec_c, &[ty, b, motive, h_ab, c_e, h_bc]))
}

pub(crate) struct CongrSpec {
    pub(crate) u_a: LevelId,
    pub(crate) u_b: LevelId,
    pub(crate) ty_a: ExprId,
    pub(crate) ty_b: ExprId,
}

pub(crate) fn mk_congr_arg(
    tc: &mut ScopedTcSession<'_>,
    sp: &CongrSpec,
    a1: ExprId,
    a2: ExprId,
    f: ExprId,
    h_a: ExprId,
) -> Result<ExprId, SolveError> {
    if a1 == a2 {
        let fa1 = tc.tc.exprs.mk_app(f, a1);
        return mk_eq_refl(tc, sp.u_b, sp.ty_b, fa1);
    }
    if let Some(id) = lookup_const(tc.tc.env, "congrArg") {
        let c = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[sp.u_a, sp.u_b]);
        return Ok(tc
            .tc
            .exprs
            .mk_app_many(c, &[sp.ty_a, sp.ty_b, a1, a2, f, h_a]));
    }
    let rec_c = mk_const_open(tc, "Eq.rec", &[LevelArena::ZERO, sp.u_a])?;
    let b0 = tc.tc.exprs.mk_bvar(0);
    let b1 = tc.tc.exprs.mk_bvar(1);
    let tya_1 = tc.tc.exprs.lift_loose_bvars(sp.ty_a, 0, 1);
    let tyb_2 = tc.tc.exprs.lift_loose_bvars(sp.ty_b, 0, 2);
    let a1_1 = tc.tc.exprs.lift_loose_bvars(a1, 0, 1);
    let f_2 = tc.tc.exprs.lift_loose_bvars(f, 0, 2);
    let fa1 = tc.tc.exprs.mk_app(f, a1);
    let fa1_2 = tc.tc.exprs.lift_loose_bvars(fa1, 0, 2);
    let fx = tc.tc.exprs.mk_app(f_2, b1);
    let eq_a1_x = mk_eq_app(tc, sp.u_a, tya_1, a1_1, b0)?;
    let eq_fa1_fx = mk_eq_app(tc, sp.u_b, tyb_2, fa1_2, fx)?;
    let inner = tc
        .tc
        .exprs
        .mk_lam(0, BinderInfo::Default, eq_a1_x, eq_fa1_fx);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, sp.ty_a, inner);
    let refl = mk_eq_refl(tc, sp.u_b, sp.ty_b, fa1)?;
    Ok(tc
        .tc
        .exprs
        .mk_app_many(rec_c, &[sp.ty_a, a1, motive, refl, a2, h_a]))
}

pub(crate) fn mk_congr(
    tc: &mut ScopedTcSession<'_>,
    sp: &CongrSpec,
    (f1, f2, h_f): (ExprId, ExprId, ExprId),
    (a1, a2, h_a): (ExprId, ExprId, ExprId),
) -> Result<ExprId, SolveError> {
    if f1 == f2 {
        return mk_congr_arg(tc, sp, a1, a2, f1, h_a);
    }
    if let Some(id) = lookup_const(tc.tc.env, "congr") {
        let c = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[sp.u_a, sp.u_b]);
        return Ok(tc
            .tc
            .exprs
            .mk_app_many(c, &[sp.ty_a, sp.ty_b, f1, f2, a1, a2, h_f, h_a]));
    }
    let cod = tc.tc.exprs.lift_loose_bvars(sp.ty_b, 0, 1);
    let fn_ty = tc.tc.exprs.mk_pi(0, BinderInfo::Default, sp.ty_a, cod);
    let u_fn = tc
        .ensure_sort_open(fn_ty)
        .map_err(|e| SolveError::new(format!("congr fn sort: {e}")))?;
    let a1_1 = tc.tc.exprs.lift_loose_bvars(a1, 0, 1);
    let b0 = tc.tc.exprs.mk_bvar(0);
    let app_b0_a1 = tc.tc.exprs.mk_app(b0, a1_1);
    let eval_a1 = tc.tc.exprs.mk_lam(0, BinderInfo::Default, fn_ty, app_b0_a1);
    let sp_fn = CongrSpec {
        u_a: u_fn,
        u_b: sp.u_b,
        ty_a: fn_ty,
        ty_b: sp.ty_b,
    };
    let p1 = mk_congr_arg(tc, &sp_fn, f1, f2, eval_a1, h_f)?;
    if a1 == a2 {
        return Ok(p1);
    }
    let p2 = mk_congr_arg(tc, sp, a1, a2, f2, h_a)?;
    let f1a1 = tc.tc.exprs.mk_app(f1, a1);
    let f2a1 = tc.tc.exprs.mk_app(f2, a1);
    let f2a2 = tc.tc.exprs.mk_app(f2, a2);
    mk_eq_trans(tc, sp.u_b, sp.ty_b, (f1a1, f2a1, f2a2), p1, p2)
}

pub(crate) fn mk_eq_mp(
    tc: &mut ScopedTcSession<'_>,
    p: ExprId,
    q: ExprId,
    h_eq: ExprId,
    h_p: ExprId,
) -> Result<ExprId, SolveError> {
    if p == q {
        return Ok(h_p);
    }
    if let Some(id) = lookup_const(tc.tc.env, "Eq.mp") {
        let c = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[LevelArena::ZERO]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[p, q, h_eq, h_p]));
    }
    let one = tc.tc.levels.mk_succ(LevelArena::ZERO);
    let prop_sort = tc.tc.exprs.mk_sort(&tc.tc.levels, LevelArena::ZERO);
    let rec_c = mk_const_open(tc, "Eq.rec", &[LevelArena::ZERO, one])?;
    let b0 = tc.tc.exprs.mk_bvar(0);
    let b1 = tc.tc.exprs.mk_bvar(1);
    let p_1 = tc.tc.exprs.lift_loose_bvars(p, 0, 1);
    let eq_p_x = mk_eq_app(tc, one, prop_sort, p_1, b0)?;
    let inner = tc.tc.exprs.mk_lam(0, BinderInfo::Default, eq_p_x, b1);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, prop_sort, inner);
    Ok(tc
        .tc
        .exprs
        .mk_app_many(rec_c, &[prop_sort, p, motive, h_p, q, h_eq]))
}

pub(crate) fn mk_eq_mpr(
    tc: &mut ScopedTcSession<'_>,
    p: ExprId,
    q: ExprId,
    h_eq: ExprId,
    h_q: ExprId,
) -> Result<ExprId, SolveError> {
    let one = tc.tc.levels.mk_succ(LevelArena::ZERO);
    let prop_sort = tc.tc.exprs.mk_sort(&tc.tc.levels, LevelArena::ZERO);
    let sym = mk_eq_symm(tc, one, prop_sort, p, q, h_eq)?;
    mk_eq_mp(tc, q, p, sym, h_q)
}

/// Classified algebraic node over carrier `ty`.
#[derive(Clone, Copy, Debug)]
pub(crate) enum AlgNode {
    Const(i128),
    Add(ExprId, ExprId),
    Sub(ExprId, ExprId),
    Mul(ExprId, ExprId),
    Neg(ExprId),
    PowConst(ExprId, u32),
    Let(ExprId),
    Atom(ExprId),
}

/// Unified carrier and algebraic/order dictionary context shared by `ring` and `linarith`.
pub(crate) struct AlgebraicCtx {
    pub(crate) ty: ExprId,
    pub(crate) u: LevelId,
    pub(crate) carrier_name: Option<String>,
    pub(crate) comm_ring_inst: Option<ExprId>,
    pub(crate) comm_semiring_inst: Option<ExprId>,
    pub(crate) linear_order_inst: Option<ExprId>,
    pub(crate) add_fn: Option<ExprId>,
    pub(crate) sub_fn: Option<ExprId>,
    pub(crate) mul_fn: Option<ExprId>,
    pub(crate) neg_fn: Option<ExprId>,
    pub(crate) zero_e: Option<ExprId>,
    pub(crate) one_e: Option<ExprId>,
    let_cache: HashMap<ExprId, ExprId>,
}

impl AlgebraicCtx {
    pub(crate) fn discover(
        tc: &mut ScopedTcSession<'_>,
        ty: ExprId,
        hyps_open: &[HypEntry],
    ) -> Result<Self, SolveError> {
        let sort_lvl = tc
            .ensure_sort_open(ty)
            .map_err(|e| SolveError::new(format!("carrier is not a type: {e}")))?;
        let u = match tc.tc.levels.get(sort_lvl) {
            crate::level::LevelData::Succ(inner) => inner,
            _ => LevelArena::ZERO,
        };
        let carrier_name = match tc.tc.exprs.kind(ty) {
            ExprKind::Const(cname, _) => Some(format_name(&tc.tc.env.names, cname)),
            _ => None,
        };

        let mut comm_ring_inst = find_class_inst(tc, "CommRing", ty, u, hyps_open);
        let mut comm_semiring_inst = find_class_inst(tc, "CommSemiring", ty, u, hyps_open);
        let linear_order_inst = find_class_inst(tc, "LinearOrderedRing", ty, u, hyps_open)
            .or_else(|| find_class_inst(tc, "LinearOrderedSemiring", ty, u, hyps_open))
            .or_else(|| find_class_inst(tc, "LinearOrder", ty, u, hyps_open));

        if comm_ring_inst.is_none()
            && let Some(ref cn) = carrier_name
        {
            comm_ring_inst = try_global_inst(
                tc,
                &[&format!("{cn}.instCommRing"), &format!("instCommRing{cn}")],
            );
        }
        if comm_semiring_inst.is_none() {
            if let Some(cr) = comm_ring_inst
                && let Some(id) = lookup_const(tc.tc.env, "CommRing.toCommSemiring")
            {
                let f = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
                comm_semiring_inst = Some(tc.tc.exprs.mk_app_many(f, &[ty, cr]));
            } else if let Some(ref cn) = carrier_name {
                comm_semiring_inst = try_global_inst(
                    tc,
                    &[
                        &format!("{cn}.instCommSemiring"),
                        &format!("instCommSemiring{cn}"),
                        "Nat.instCommSemiring",
                    ],
                )
                .filter(|&inst| {
                    tc.infer_open(inst).is_ok_and(|ity| {
                        let mut a = Vec::new();
                        let _ = tc.tc.exprs.unfold_apps(ity, &mut a);
                        a.last().is_some_and(|&arg| arg == ty)
                    })
                });
            }
        }

        let add_fn = build_bin_op_fn(
            tc,
            ty,
            u,
            carrier_name.as_deref(),
            (comm_ring_inst, comm_semiring_inst),
            ("HAdd.hAdd", "instHAdd", "Add", "Add.add"),
        );
        let mul_fn = build_bin_op_fn(
            tc,
            ty,
            u,
            carrier_name.as_deref(),
            (comm_ring_inst, comm_semiring_inst),
            ("HMul.hMul", "instHMul", "Mul", "Mul.mul"),
        );
        let sub_fn = build_bin_op_fn(
            tc,
            ty,
            u,
            carrier_name.as_deref(),
            (comm_ring_inst, None),
            ("HSub.hSub", "instHSub", "Sub", "Sub.sub"),
        );
        let neg_fn = build_neg_fn(tc, ty, u, carrier_name.as_deref(), comm_ring_inst);
        let zero_e = build_scalar_lit(
            tc,
            ty,
            u,
            carrier_name.as_deref(),
            comm_ring_inst,
            comm_semiring_inst,
            0,
        );
        let one_e = build_scalar_lit(
            tc,
            ty,
            u,
            carrier_name.as_deref(),
            comm_ring_inst,
            comm_semiring_inst,
            1,
        );

        Ok(Self {
            ty,
            u,
            carrier_name,
            comm_ring_inst,
            comm_semiring_inst,
            linear_order_inst,
            add_fn,
            sub_fn,
            mul_fn,
            neg_fn,
            zero_e,
            one_e,
            let_cache: HashMap::new(),
        })
    }

    pub(crate) fn classify(&mut self, tc: &mut ScopedTcSession<'_>, e: ExprId) -> AlgNode {
        match tc.tc.exprs.kind(e) {
            ExprKind::NatVal(nid) => {
                if let Some(v) = tc.tc.exprs.nat(nid).as_u64() {
                    return AlgNode::Const(v as i128);
                }
                return AlgNode::Atom(e);
            }
            ExprKind::Let(_, _, val, body) => {
                let unfolded = if let Some(&u) = self.let_cache.get(&e) {
                    u
                } else {
                    let unfolded = tc.tc.exprs.instantiate1(body, val);
                    self.let_cache.insert(e, unfolded);
                    unfolded
                };
                return AlgNode::Let(unfolded);
            }
            ExprKind::Const(cname, _) if format_name(&tc.tc.env.names, cname) == "Nat.zero" => {
                return AlgNode::Const(0);
            }
            _ => {}
        }

        let mut args = Vec::new();
        let head = tc.tc.exprs.unfold_apps(e, &mut args);
        let ExprKind::Const(cname, _) = tc.tc.exprs.kind(head) else {
            return AlgNode::Atom(e);
        };
        let hname = format_name(&tc.tc.env.names, cname);
        match (hname.as_str(), args.as_slice()) {
            ("OfNat.ofNat", [_, raw_k, _]) => {
                if let Some(k) = extract_nat_u64(tc, *raw_k) {
                    return AlgNode::Const(k as i128);
                }
            }
            ("Nat.succ", [x]) => {
                if let AlgNode::Const(k) = self.classify(tc, *x) {
                    return AlgNode::Const(k + 1);
                }
            }
            ("HAdd.hAdd", [_, _, _, _, a, b])
            | ("Add.add", [_, _, a, b])
            | ("Nat.add", [a, b])
            | ("Int.add", [a, b]) => return AlgNode::Add(*a, *b),
            ("HSub.hSub", [_, _, _, _, a, b]) | ("Sub.sub", [_, _, a, b]) | ("Int.sub", [a, b]) => {
                return AlgNode::Sub(*a, *b);
            }
            ("HMul.hMul", [_, _, _, _, a, b])
            | ("Mul.mul", [_, _, a, b])
            | ("Nat.mul", [a, b])
            | ("Int.mul", [a, b]) => return AlgNode::Mul(*a, *b),
            ("Neg.neg", [_, _, a]) | ("Int.neg", [a]) => return AlgNode::Neg(*a),
            ("HPow.hPow", [_, _, _, _, a, exp]) | ("Nat.pow", [a, exp]) => {
                if let Some(k) = extract_raw_or_ofnat(tc, *exp)
                    && k <= 16
                {
                    return AlgNode::PowConst(*a, k as u32);
                }
            }
            _ => {}
        }
        AlgNode::Atom(e)
    }

    pub(crate) fn mk_add(
        &self,
        tc: &mut ScopedTcSession<'_>,
        a: ExprId,
        b: ExprId,
    ) -> Result<ExprId, SolveError> {
        let f = self
            .add_fn
            .ok_or_else(|| SolveError::new("missing `+` operator on carrier"))?;
        Ok(tc.tc.exprs.mk_app_many(f, &[a, b]))
    }

    pub(crate) fn mk_mul(
        &self,
        tc: &mut ScopedTcSession<'_>,
        a: ExprId,
        b: ExprId,
    ) -> Result<ExprId, SolveError> {
        let f = self
            .mul_fn
            .ok_or_else(|| SolveError::new("missing `*` operator on carrier"))?;
        Ok(tc.tc.exprs.mk_app_many(f, &[a, b]))
    }

    pub(crate) fn mk_neg(
        &self,
        tc: &mut ScopedTcSession<'_>,
        a: ExprId,
    ) -> Result<ExprId, SolveError> {
        let f = self
            .neg_fn
            .ok_or_else(|| SolveError::new("missing unary `-` on carrier"))?;
        Ok(tc.tc.exprs.mk_app(f, a))
    }

    pub(crate) fn mk_int_const(
        &self,
        tc: &mut ScopedTcSession<'_>,
        val: i128,
    ) -> Result<ExprId, SolveError> {
        if val == 0 {
            return self
                .zero_e
                .ok_or_else(|| SolveError::new("missing `0` on carrier"));
        }
        if val == 1 {
            return self
                .one_e
                .ok_or_else(|| SolveError::new("missing `1` on carrier"));
        }
        if val < 0 {
            let pos = self.mk_int_const(tc, -val)?;
            return self.mk_neg(tc, pos);
        }
        let uv = val as u64;
        if let Some(lit) = build_scalar_lit(
            tc,
            self.ty,
            self.u,
            self.carrier_name.as_deref(),
            self.comm_ring_inst,
            self.comm_semiring_inst,
            uv,
        ) {
            return Ok(lit);
        }
        // Binary doubling over `1 + 1` works for any abstract `[CommRing R]` / `[CommSemiring R]`!
        let half = self.mk_int_const(tc, (uv >> 1) as i128)?;
        let doubled = self.mk_add(tc, half, half)?;
        if (uv & 1) == 1 {
            let one = self.mk_int_const(tc, 1)?;
            self.mk_add(tc, doubled, one)
        } else {
            Ok(doubled)
        }
    }
}

pub(crate) fn extract_nat_u64(tc: &ScopedTcSession<'_>, e: ExprId) -> Option<u64> {
    match tc.tc.exprs.kind(e) {
        ExprKind::NatVal(nid) => tc.tc.exprs.nat(nid).as_u64(),
        ExprKind::Const(c, _) if format_name(&tc.tc.env.names, c) == "Nat.zero" => Some(0),
        ExprKind::App(f, a) => {
            if let ExprKind::Const(c, _) = tc.tc.exprs.kind(f)
                && format_name(&tc.tc.env.names, c) == "Nat.succ"
            {
                return extract_nat_u64(tc, a).map(|k| k + 1);
            }
            None
        }
        _ => None,
    }
}

pub(crate) fn extract_raw_or_ofnat(tc: &mut ScopedTcSession<'_>, e: ExprId) -> Option<u64> {
    if let Some(k) = extract_nat_u64(tc, e) {
        return Some(k);
    }
    let mut args = Vec::new();
    let h = tc.tc.exprs.unfold_apps(e, &mut args);
    if let ExprKind::Const(c, _) = tc.tc.exprs.kind(h)
        && format_name(&tc.tc.env.names, c) == "OfNat.ofNat"
        && let [_, raw_k, _] = args.as_slice()
    {
        return extract_nat_u64(tc, *raw_k);
    }
    None
}

fn find_class_inst(
    tc: &mut ScopedTcSession<'_>,
    class_name: &str,
    ty: ExprId,
    u: LevelId,
    hyps: &[HypEntry],
) -> Option<ExprId> {
    let class_id = lookup_const(tc.tc.env, class_name)?;
    let target = {
        let c = tc.tc.exprs.mk_const(&tc.tc.levels, class_id, &[u]);
        tc.tc.exprs.mk_app(c, ty)
    };
    for h in hyps.iter().rev() {
        if h.ty == target || tc.is_def_eq_open(h.ty, target).unwrap_or(false) {
            return Some(h.expr);
        }
    }
    let fvars: Vec<_> = tc.fvars().iter().copied().rev().collect();
    for fv in fvars {
        let fv_e = tc.tc.exprs.mk_fvar(fv);
        if let Ok(fty) = tc.infer_open(fv_e)
            && (fty == target || tc.is_def_eq_open(fty, target).unwrap_or(false))
        {
            return Some(fv_e);
        }
    }
    None
}

fn try_global_inst(tc: &mut ScopedTcSession<'_>, candidates: &[&str]) -> Option<ExprId> {
    for &name in candidates {
        if let Some(id) = lookup_const(tc.tc.env, name) {
            return Some(tc.tc.exprs.mk_const(&tc.tc.levels, id, &[]));
        }
    }
    None
}

fn build_bin_op_fn(
    tc: &mut ScopedTcSession<'_>,
    ty: ExprId,
    u: LevelId,
    carrier_name: Option<&str>,
    (cr, csr): (Option<ExprId>, Option<ExprId>),
    (h_op, inst_h, base_cls, direct_op): (&str, &str, &str, &str),
) -> Option<ExprId> {
    let mut base_inst = None;
    if let Some(cr_e) = cr {
        base_inst = project_alg_inst(tc, ty, u, "CommRing", cr_e, base_cls);
    }
    if base_inst.is_none()
        && let Some(csr_e) = csr
    {
        base_inst = project_alg_inst(tc, ty, u, "CommSemiring", csr_e, base_cls);
    }
    if base_inst.is_none()
        && let Some(cn) = carrier_name
    {
        base_inst = try_global_inst(
            tc,
            &[
                &format!("{cn}.inst{base_cls}"),
                &format!("inst{base_cls}{cn}"),
            ],
        );
    }
    if let (Some(bi), Some(hop_id), Some(ih_id)) = (
        base_inst,
        lookup_const(tc.tc.env, h_op),
        lookup_const(tc.tc.env, inst_h),
    ) {
        let ih = tc.tc.exprs.mk_const(&tc.tc.levels, ih_id, &[u]);
        let hinst = tc.tc.exprs.mk_app_many(ih, &[ty, bi]);
        let hop = tc.tc.exprs.mk_const(&tc.tc.levels, hop_id, &[u, u, u]);
        return Some(tc.tc.exprs.mk_app_many(hop, &[ty, ty, ty, hinst]));
    }
    if let (Some(bi), Some(dop_id)) = (base_inst, lookup_const(tc.tc.env, direct_op)) {
        let dop = tc.tc.exprs.mk_const(&tc.tc.levels, dop_id, &[u]);
        return Some(tc.tc.exprs.mk_app_many(dop, &[ty, bi]));
    }
    if let Some(cn) = carrier_name {
        let prim = match base_cls {
            "Add" => format!("{cn}.add"),
            "Sub" => format!("{cn}.sub"),
            "Mul" => format!("{cn}.mul"),
            _ => String::new(),
        };
        if !prim.is_empty()
            && let Some(pid) = lookup_const(tc.tc.env, &prim)
        {
            return Some(tc.tc.exprs.mk_const(&tc.tc.levels, pid, &[]));
        }
    }
    None
}

fn build_neg_fn(
    tc: &mut ScopedTcSession<'_>,
    ty: ExprId,
    u: LevelId,
    carrier_name: Option<&str>,
    cr: Option<ExprId>,
) -> Option<ExprId> {
    let neg_inst = cr
        .and_then(|cr_e| project_alg_inst(tc, ty, u, "CommRing", cr_e, "Neg"))
        .or_else(|| {
            let cn = carrier_name?;
            try_global_inst(tc, &[&format!("{cn}.instNeg"), &format!("instNeg{cn}")])
        });
    if let (Some(ni), Some(nid)) = (neg_inst, lookup_const(tc.tc.env, "Neg.neg")) {
        let nf = tc.tc.exprs.mk_const(&tc.tc.levels, nid, &[u]);
        return Some(tc.tc.exprs.mk_app_many(nf, &[ty, ni]));
    }
    if let Some(cn) = carrier_name
        && let Some(pid) = lookup_const(tc.tc.env, &format!("{cn}.neg"))
    {
        return Some(tc.tc.exprs.mk_const(&tc.tc.levels, pid, &[]));
    }
    None
}

fn build_scalar_lit(
    tc: &mut ScopedTcSession<'_>,
    ty: ExprId,
    u: LevelId,
    carrier_name: Option<&str>,
    cr: Option<ExprId>,
    csr: Option<ExprId>,
    k: u64,
) -> Option<ExprId> {
    if carrier_name == Some("Nat") {
        let raw = tc.tc.exprs.intern_nat(NatLit::Small(k));
        if let (Some(ofnat_id), Some(inst_id)) = (
            lookup_const(tc.tc.env, "OfNat.ofNat"),
            lookup_const(tc.tc.env, "instOfNatNat"),
        ) {
            let inst_fn = tc.tc.exprs.mk_const(&tc.tc.levels, inst_id, &[]);
            let inst = tc.tc.exprs.mk_app(inst_fn, raw);
            let ofnat = tc
                .tc
                .exprs
                .mk_const(&tc.tc.levels, ofnat_id, &[LevelArena::ZERO]);
            return Some(tc.tc.exprs.mk_app_many(ofnat, &[ty, raw, inst]));
        }
        if tc.tc.env.nat_verified {
            return Some(raw);
        }
        let mut cur =
            tc.tc
                .exprs
                .mk_const(&tc.tc.levels, lookup_const(tc.tc.env, "Nat.zero")?, &[]);
        let succ = tc
            .tc
            .exprs
            .mk_const(&tc.tc.levels, lookup_const(tc.tc.env, "Nat.succ")?, &[]);
        for _ in 0..k {
            cur = tc.tc.exprs.mk_app(succ, cur);
        }
        return Some(cur);
    }

    let ofnat_id = lookup_const(tc.tc.env, "OfNat.ofNat")?;
    let raw_k = tc.tc.exprs.intern_nat(NatLit::Small(k));
    let ofnat = tc.tc.exprs.mk_const(&tc.tc.levels, ofnat_id, &[u]);
    if k == 0 {
        let z = cr
            .and_then(|e| project_alg_inst(tc, ty, u, "CommRing", e, "Zero"))
            .or_else(|| csr.and_then(|e| project_alg_inst(tc, ty, u, "CommSemiring", e, "Zero")))
            .or_else(|| {
                let cn = carrier_name?;
                try_global_inst(tc, &[&format!("{cn}.instZero"), &format!("instZero{cn}")])
            })?;
        let to0 = tc.tc.exprs.mk_const(
            &tc.tc.levels,
            lookup_const(tc.tc.env, "Zero.toOfNat0")?,
            &[u],
        );
        let inst = tc.tc.exprs.mk_app_many(to0, &[ty, z]);
        return Some(tc.tc.exprs.mk_app_many(ofnat, &[ty, raw_k, inst]));
    }
    if k == 1 {
        let o = cr
            .and_then(|e| project_alg_inst(tc, ty, u, "CommRing", e, "One"))
            .or_else(|| csr.and_then(|e| project_alg_inst(tc, ty, u, "CommSemiring", e, "One")))
            .or_else(|| {
                let cn = carrier_name?;
                try_global_inst(tc, &[&format!("{cn}.instOne"), &format!("instOne{cn}")])
            })?;
        let to1 = tc.tc.exprs.mk_const(
            &tc.tc.levels,
            lookup_const(tc.tc.env, "One.toOfNat1")?,
            &[u],
        );
        let inst = tc.tc.exprs.mk_app_many(to1, &[ty, o]);
        return Some(tc.tc.exprs.mk_app_many(ofnat, &[ty, raw_k, inst]));
    }
    None
}

fn project_alg_inst(
    tc: &mut ScopedTcSession<'_>,
    ty: ExprId,
    u: LevelId,
    src_cls: &str,
    src_inst: ExprId,
    dst_cls: &str,
) -> Option<ExprId> {
    if src_cls == dst_cls {
        return Some(src_inst);
    }
    let direct = format!("{src_cls}.to{dst_cls}");
    if let Some(id) = lookup_const(tc.tc.env, &direct) {
        let f = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
        return Some(tc.tc.exprs.mk_app_many(f, &[ty, src_inst]));
    }
    let steps: &[&[&str]] = match (src_cls, dst_cls) {
        ("CommRing", "Add") => &[
            &[
                "CommRing.toRing",
                "Ring.toAddCommGroup",
                "AddCommGroup.toAddGroup",
                "AddGroup.toSubNegMonoid",
                "SubNegMonoid.toAddMonoid",
                "AddMonoid.toAddZeroClass",
                "AddZeroClass.toAdd",
            ],
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toAddCommMonoid",
                "AddCommMonoid.toAddMonoid",
                "AddMonoid.toAddZeroClass",
                "AddZeroClass.toAdd",
            ],
        ],
        ("CommSemiring", "Add") => &[&[
            "CommSemiring.toSemiring",
            "Semiring.toNonUnitalSemiring",
            "NonUnitalSemiring.toAddCommMonoid",
            "AddCommMonoid.toAddMonoid",
            "AddMonoid.toAddZeroClass",
            "AddZeroClass.toAdd",
        ]],
        ("CommRing", "Mul") => &[
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toMulZeroClass",
                "MulZeroClass.toMul",
            ],
            &[
                "CommRing.toCommMonoid",
                "CommMonoid.toMonoid",
                "Monoid.toSemigroup",
                "Semigroup.toMul",
            ],
        ],
        ("CommSemiring", "Mul") => &[
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toMulZeroClass",
                "MulZeroClass.toMul",
            ],
            &[
                "CommSemiring.toCommMonoid",
                "CommMonoid.toMonoid",
                "Monoid.toSemigroup",
                "Semigroup.toMul",
            ],
        ],
        ("CommRing", "Sub") => &[&[
            "CommRing.toRing",
            "Ring.toAddCommGroup",
            "AddCommGroup.toAddGroup",
            "AddGroup.toSubNegMonoid",
            "SubNegMonoid.toSub",
        ]],
        ("CommRing", "Neg") => &[&[
            "CommRing.toRing",
            "Ring.toAddCommGroup",
            "AddCommGroup.toAddGroup",
            "AddGroup.toSubNegMonoid",
            "SubNegMonoid.toNeg",
        ]],
        ("CommRing", "Zero") => &[&[
            "CommRing.toCommSemiring",
            "CommSemiring.toCommMonoidWithZero",
            "CommMonoidWithZero.toMulZeroClass",
            "MulZeroClass.toZero",
        ]],
        ("CommSemiring", "Zero") => &[&[
            "CommSemiring.toCommMonoidWithZero",
            "CommMonoidWithZero.toMulZeroClass",
            "MulZeroClass.toZero",
        ]],
        ("CommRing", "One") => &[
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toCommMonoidWithZero",
                "CommMonoidWithZero.toZeroOneClass",
                "ZeroOneClass.toOne",
            ],
            &[
                "CommRing.toCommMonoid",
                "CommMonoid.toMonoid",
                "Monoid.toOne",
            ],
        ],
        ("CommSemiring", "One") => &[
            &[
                "CommSemiring.toCommMonoidWithZero",
                "CommMonoidWithZero.toZeroOneClass",
                "ZeroOneClass.toOne",
            ],
            &[
                "CommSemiring.toCommMonoid",
                "CommMonoid.toMonoid",
                "Monoid.toOne",
            ],
        ],
        _ => &[],
    };
    'chain: for chain in steps {
        let mut cur = src_inst;
        for &proj_name in *chain {
            let Some(id) = lookup_const(tc.tc.env, proj_name) else {
                continue 'chain;
            };
            let f = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
            cur = tc.tc.exprs.mk_app_many(f, &[ty, cur]);
        }
        return Some(cur);
    }
    None
}

pub(super) fn project_ring_class(
    tc: &mut ScopedTcSession<'_>,
    ty: ExprId,
    u: LevelId,
    src: &str,
    inst: ExprId,
    dst: &str,
) -> Option<ExprId> {
    if src == dst {
        return Some(inst);
    }
    let chains: &[&[&str]] = match src {
        "CommRing" => &[
            &[
                "CommRing.toRing",
                "Ring.toAddCommGroup",
                "AddCommGroup.toAddGroup",
                "AddGroup.toSubNegMonoid",
                "SubNegMonoid.toAddMonoid",
                "AddMonoid.toAddZeroClass",
                "AddZeroClass.toAdd",
            ],
            &[
                "CommRing.toRing",
                "Ring.toAddCommGroup",
                "AddCommGroup.toAddCommMonoid",
                "AddCommMonoid.toAddCommSemigroup",
                "AddCommSemigroup.toAddCommMagma",
            ],
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toNonUnitalNonAssocSemiring",
                "NonUnitalNonAssocSemiring.toDistrib",
            ],
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toMulZeroClass",
            ],
            &[
                "CommRing.toCommSemiring",
                "CommSemiring.toCommMonoidWithZero",
                "CommMonoidWithZero.toMulZeroOneClass",
                "MulZeroOneClass.toMulOneClass",
            ],
            &[
                "CommRing.toCommMonoid",
                "CommMonoid.toCommSemigroup",
                "CommSemigroup.toCommMagma",
            ],
            &[
                "CommRing.toCommMonoid",
                "CommMonoid.toMonoid",
                "Monoid.toSemigroup",
            ],
        ],
        "CommSemiring" => &[
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toAddCommMonoid",
                "AddCommMonoid.toAddMonoid",
                "AddMonoid.toAddZeroClass",
            ],
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toAddCommMonoid",
                "AddCommMonoid.toAddCommSemigroup",
                "AddCommSemigroup.toAddCommMagma",
            ],
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toNonUnitalNonAssocSemiring",
                "NonUnitalNonAssocSemiring.toDistrib",
            ],
            &[
                "CommSemiring.toSemiring",
                "Semiring.toNonUnitalSemiring",
                "NonUnitalSemiring.toMulZeroClass",
            ],
            &[
                "CommSemiring.toCommMonoidWithZero",
                "CommMonoidWithZero.toMulZeroOneClass",
                "MulZeroOneClass.toMulOneClass",
            ],
            &[
                "CommSemiring.toCommMonoid",
                "CommMonoid.toCommSemigroup",
                "CommSemigroup.toCommMagma",
            ],
            &[
                "CommSemiring.toCommMonoid",
                "CommMonoid.toMonoid",
                "Monoid.toSemigroup",
            ],
        ],
        _ => &[],
    };
    let suffix = format!(".to{dst}");
    for chain in chains {
        for (i, step) in chain.iter().enumerate() {
            if step.ends_with(&suffix) {
                let mut cur = inst;
                for &p in &chain[..=i] {
                    let id = lookup_const(tc.tc.env, p)?;
                    let f = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
                    cur = tc.tc.exprs.mk_app_many(f, &[ty, cur]);
                }
                return Some(cur);
            }
        }
    }
    let direct = format!("{src}.to{dst}");
    let id = lookup_const(tc.tc.env, &direct)?;
    let f = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
    Some(tc.tc.exprs.mk_app_many(f, &[ty, inst]))
}
