// SPDX-License-Identifier: BSD-2-Clause

//! Shared algebraic context discovery and typeclass projection for certifying solvers.

use crate::check::checker::ScopedTcSession;
use crate::solve::{HypEntry, SolveError, lookup_const};
use crate::syntax::expr::{ExprId, ExprKind};
use crate::syntax::{LEVEL_ZERO, LevelId, LevelView, NatLit, format_name, level_view};
/// Classified algebraic node over carrier `ty`.
use std::collections::HashMap;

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
        let u = match level_view(&tc.tc.levels(), sort_lvl) {
            LevelView::Succ(inner) => inner,
            _ => LEVEL_ZERO,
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
                let f = tc.tc.mk_const(id, &[u]);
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
                let unfolded = self
                    .let_cache
                    .entry(e)
                    .or_insert_with(|| tc.tc.exprs.instantiate1(body, val));
                return AlgNode::Let(*unfolded);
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
                let (base, count) = strip_successors(tc, *x);
                if let Some(k) = extract_raw_or_ofnat(tc, base) {
                    return AlgNode::Const(i128::from(k) + i128::from(count) + 1);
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

fn strip_successors(tc: &ScopedTcSession<'_>, mut e: ExprId) -> (ExprId, u64) {
    let mut count = 0;
    while let ExprKind::App(f, a) = tc.tc.exprs.kind(e)
        && matches!(tc.tc.exprs.kind(f), ExprKind::Const(c, _) if c == tc.tc.env.wk.nat_succ)
    {
        e = a;
        count += 1;
    }
    (e, count)
}

pub(crate) fn extract_nat_u64(tc: &ScopedTcSession<'_>, e: ExprId) -> Option<u64> {
    let (base, count) = strip_successors(tc, e);
    match tc.tc.exprs.kind(base) {
        ExprKind::NatVal(nid) => tc.tc.exprs.nat(nid).as_u64()?.checked_add(count),
        ExprKind::Const(c, _) if format_name(&tc.tc.env.names, c) == "Nat.zero" => Some(count),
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
        let c = tc.tc.mk_const(class_id, &[u]);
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
            return Some(tc.tc.mk_const(id, &[]));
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
        let ih = tc.tc.mk_const(ih_id, &[u]);
        let hinst = tc.tc.exprs.mk_app_many(ih, &[ty, bi]);
        let hop = tc.tc.mk_const(hop_id, &[u, u, u]);
        return Some(tc.tc.exprs.mk_app_many(hop, &[ty, ty, ty, hinst]));
    }
    if let (Some(bi), Some(dop_id)) = (base_inst, lookup_const(tc.tc.env, direct_op)) {
        let dop = tc.tc.mk_const(dop_id, &[u]);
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
            return Some(tc.tc.mk_const(pid, &[]));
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
        let nf = tc.tc.mk_const(nid, &[u]);
        return Some(tc.tc.exprs.mk_app_many(nf, &[ty, ni]));
    }
    if let Some(cn) = carrier_name
        && let Some(pid) = lookup_const(tc.tc.env, &format!("{cn}.neg"))
    {
        return Some(tc.tc.mk_const(pid, &[]));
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
            let inst_fn = tc.tc.mk_const(inst_id, &[]);
            let inst = tc.tc.exprs.mk_app(inst_fn, raw);
            let ofnat = tc.tc.mk_const(ofnat_id, &[LEVEL_ZERO]);
            return Some(tc.tc.exprs.mk_app_many(ofnat, &[ty, raw, inst]));
        }
        if tc.tc.env.nat_verified {
            return Some(raw);
        }
        let mut cur = tc.tc.mk_const(lookup_const(tc.tc.env, "Nat.zero")?, &[]);
        let succ = tc.tc.mk_const(lookup_const(tc.tc.env, "Nat.succ")?, &[]);
        for _ in 0..k {
            cur = tc.tc.exprs.mk_app(succ, cur);
        }
        return Some(cur);
    }

    let ofnat_id = lookup_const(tc.tc.env, "OfNat.ofNat")?;
    let raw_k = tc.tc.exprs.intern_nat(NatLit::Small(k));
    let ofnat = tc.tc.mk_const(ofnat_id, &[u]);
    if k == 0 {
        let z = cr
            .and_then(|e| project_alg_inst(tc, ty, u, "CommRing", e, "Zero"))
            .or_else(|| csr.and_then(|e| project_alg_inst(tc, ty, u, "CommSemiring", e, "Zero")))
            .or_else(|| {
                let cn = carrier_name?;
                try_global_inst(tc, &[&format!("{cn}.instZero"), &format!("instZero{cn}")])
            })?;
        let to0 = tc
            .tc
            .mk_const(lookup_const(tc.tc.env, "Zero.toOfNat0")?, &[u]);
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
        let to1 = tc
            .tc
            .mk_const(lookup_const(tc.tc.env, "One.toOfNat1")?, &[u]);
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
        let f = tc.tc.mk_const(id, &[u]);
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
            let f = tc.tc.mk_const(id, &[u]);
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
                    let f = tc.tc.mk_const(id, &[u]);
                    cur = tc.tc.exprs.mk_app_many(f, &[ty, cur]);
                }
                return Some(cur);
            }
        }
    }
    let direct = format!("{src}.to{dst}");
    let id = lookup_const(tc.tc.env, &direct)?;
    let f = tc.tc.mk_const(id, &[u]);
    Some(tc.tc.exprs.mk_app_many(f, &[ty, inst]))
}
