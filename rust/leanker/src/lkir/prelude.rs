// SPDX-License-Identifier: BSD-2-Clause

//! Construct the semantic primitives missing from the checked core prelude.

use super::cap::LkReject::{self, TypeError};
use super::lower::{Check, Model};
use crate::syntax::{LEVEL_ONE, intern_dotted_name, nat_from_u32_limbs};
use crate::{
    BinderInfo::Default as BI, ConstantInfo, DeclKind, Environment, ExprId, NameId, Reducibility,
    Safety,
};

// Checked admission forks the arena and prepares a fresh worker. Its quota
// reset must not discard the very body or proof about to be checked.
pub(super) fn pin_large_overlay(env: &mut Environment) {
    if env.exprs.overlay_bytes() >= crate::check::session::OPEN_QUOTA_BYTES {
        env.invalidate_tc_cache();
        env.exprs.seal_shared();
    }
}

pub(super) fn admit(
    env: &mut Environment,
    name: NameId,
    ty: ExprId,
    body: Option<ExprId>,
) -> Check<()> {
    pin_large_overlay(env);
    let kind = body.map_or(DeclKind::Axiom, |value| DeclKind::Def {
        value: Some(value),
        reducibility: Reducibility::Regular(5),
    });
    crate::audit::add_decl_checked(
        env,
        ConstantInfo {
            name,
            level_params: vec![],
            ty,
            safety: Safety::Safe,
            order_id: 0,
            kind,
        },
    )
    .map_err(|_| TypeError)
}

impl Model<'_> {
    pub(super) fn app(&mut self, s: &str, levels: &[u32], args: &[ExprId]) -> ExprId {
        let n = intern_dotted_name(&mut self.env.names, s);
        let f = self.env.exprs.mk_const(&self.env.levels, n, levels);
        self.env.exprs.mk_app_many(f, args)
    }
    pub(super) fn nat(&mut self, n: u128) -> ExprId {
        let limbs = [0, 32, 64, 96].map(|shift| (n >> shift) as u32);
        self.env.exprs.intern_nat(nat_from_u32_limbs(&limbs))
    }
    pub(super) fn eq(&mut self, ty: ExprId, a: ExprId, b: ExprId) -> ExprId {
        self.app("Eq", &[LEVEL_ONE], &[ty, a, b])
    }
    pub(super) fn select(&mut self, ty: ExprId, cond: ExprId, yes: ExprId, no: ExprId) -> ExprId {
        let bool_ty = self.app("Bool", &[], &[]);
        let motive = self.env.exprs.mk_lam(0, BI, bool_ty, ty);
        self.app("Bool.rec", &[LEVEL_ONE], &[motive, no, yes, cond])
    }
    pub(super) fn rec(&mut self, ty: ExprId, init: ExprId, steps: ExprId, step: ExprId) -> ExprId {
        let nat = self.app("Nat", &[], &[]);
        let motive = self.env.exprs.mk_lam(0, BI, nat, ty);
        let inner = self.env.exprs.mk_lam(0, BI, ty, step);
        let lam = self.env.exprs.mk_lam(0, BI, nat, inner);
        self.app("Nat.rec", &[LEVEL_ONE], &[motive, init, lam, steps])
    }

    // Supply the computational definitions missing from the micro-prelude.
    // The kernel can also reduce these standard names directly on literals.
    pub(super) fn arithmetic(&mut self, install: bool) -> Check<()> {
        let nat = self.app("Nat", &[], &[]);
        // Share polymorphic heads across both passes. Rebuilding a large
        // product DAG must not depend on local interner growth or insertion order.
        if install {
            for (name, levels) in [
                ("Prod", &[0, 0][..]),
                ("Prod.mk", &[0, 0]),
                ("Eq", &[LEVEL_ONE]),
                ("Bool.rec", &[LEVEL_ONE]),
                ("Nat.rec", &[LEVEL_ONE]),
            ] {
                self.app(name, levels, &[]);
            }
        }
        let unary = self.env.exprs.mk_pi(0, BI, nat, nat);
        let binary = self.env.exprs.mk_pi(0, BI, nat, unary);
        let [acc, i, y, x] = [0, 1, 2, 3].map(|k| self.env.exprs.mk_bvar(k));
        let [zero, one, two] = [0, 1, 2].map(|n| self.nat(n));
        for op in [
            "Nat.mod",
            "Nat.div",
            "Nat.shiftLeft",
            "Nat.shiftRight",
            "Nat.land",
            "Nat.lor",
            "Nat.xor",
        ] {
            let id = intern_dotted_name(&mut self.env.names, op);
            if !install && self.env.get(id).is_none() {
                continue;
            }
            let body = match op {
                "Nat.mod" | "Nat.div" => {
                    let rem = if op == "Nat.mod" {
                        acc
                    } else {
                        self.app("Nat.mod", &[], &[i, y])
                    };
                    let next = self.app("Nat.succ", &[], &[rem]);
                    let carry = self.app("Nat.beq", &[], &[next, y]);
                    let step = if op == "Nat.mod" {
                        self.select(nat, carry, zero, next)
                    } else {
                        let inc = self.app("Nat.succ", &[], &[acc]);
                        self.select(nat, carry, inc, acc)
                    };
                    self.rec(nat, zero, i, step)
                }
                "Nat.shiftLeft" | "Nat.shiftRight" => {
                    let power = self.app("Nat.pow", &[], &[two, acc]);
                    let f = if op == "Nat.shiftLeft" {
                        "Nat.mul"
                    } else {
                        "Nat.div"
                    };
                    self.app(f, &[], &[i, power])
                }
                _ => {
                    // x+y bits suffice, including when either argument is zero.
                    let count = self.app("Nat.add", &[], &[i, acc]);
                    let [a, b] = [x, y].map(|v| {
                        let shifted = self.app("Nat.shiftRight", &[], &[v, i]);
                        self.app("Nat.mod", &[], &[shifted, two])
                    });
                    let sum = self.app("Nat.add", &[], &[a, b]);
                    let bit = match op {
                        "Nat.land" => self.app("Nat.mul", &[], &[a, b]),
                        "Nat.lor" => {
                            let empty = self.app("Nat.beq", &[], &[sum, zero]);
                            self.select(nat, empty, zero, one)
                        }
                        _ => self.app("Nat.mod", &[], &[sum, two]),
                    };
                    let part = self.app("Nat.shiftLeft", &[], &[bit, i]);
                    let step = self.app("Nat.add", &[], &[acc, part]);
                    self.rec(nat, zero, count, step)
                }
            };
            let inner = self.env.exprs.mk_lam(0, BI, nat, body);
            let value = self.env.exprs.mk_lam(0, BI, nat, inner);
            if let Some(info) = self.env.get(id) {
                // Compare bodies, not applications: the kernel can reduce a
                // standard arithmetic name on literals without unfolding it.
                let DeclKind::Def {
                    value: Some(existing),
                    ..
                } = info.kind
                else {
                    return Err(LkReject::AuditFailed);
                };
                if info.safety != Safety::Safe
                    || !info.level_params.is_empty()
                    || !self.env.exprs.struct_eq(info.ty, binary)
                    || !self.env.exprs.struct_eq(existing, value)
                {
                    return Err(LkReject::AuditFailed);
                }
            } else {
                admit(self.env, id, binary, Some(value))?;
            }
        }
        Ok(())
    }
}

// The micro-prelude has order laws, but ring also needs additive
// normalization and the unit law. Prove them by induction on the recursive
// argument of Nat.add/mul; Eq.rec transports the induction hypothesis.
pub(super) fn ring_lemmas(env: &mut Environment) -> Check<()> {
    use crate::syntax::LEVEL_ZERO;
    fn constant(env: &mut Environment, s: &str, levels: &[u32]) -> ExprId {
        let id = intern_dotted_name(&mut env.names, s);
        env.exprs.mk_const(&env.levels, id, levels)
    }
    let nat = constant(env, "Nat", &[]);
    let zero = constant(env, "Nat.zero", &[]);
    let eq = constant(env, "Eq", &[LEVEL_ONE]);
    let refl = constant(env, "Eq.refl", &[LEVEL_ONE]);
    let subst = constant(env, "Eq.rec", &[LEVEL_ZERO, LEVEL_ONE]);
    let rec = constant(env, "Nat.rec", &[LEVEL_ZERO]);
    let [a, b, c, x, ih, t] = std::array::from_fn(|i| env.exprs.mk_fvar(i as u32));
    macro_rules! app {
        ($n:literal, $($arg:expr),+) => {{
            let head = constant(env, $n, &[]);
            app!(head, $($arg),+)
        }};
        ($head:expr, $($arg:expr),+) => {{
            let fun = $head;
            let args = [$($arg),+];
            env.exprs.mk_app_many(fun, &args)
        }};
    }
    macro_rules! bind {
        ($mk:ident, [$($v:ident : $ty:expr),+], $body:expr) => {{
            let domains = [$(($v, $ty)),+];
            let mut body = $body;
            for (v, dom) in domains.into_iter().rev() {
                let crate::syntax::expr::ExprKind::FVar(id) = env.exprs.kind(v) else { unreachable!() };
                let closed = env.exprs.abstract_fvars(body, &[id]);
                body = env.exprs.$mk(0, BI, dom, closed);
            }
            body
        }};
    }
    macro_rules! lam {
        ($bs:tt, $body:expr) => {
            bind!(mk_lam, $bs, $body)
        };
    }
    macro_rules! pi {
        ($bs:tt, $body:expr) => {
            bind!(mk_pi, $bs, $body)
        };
    }
    macro_rules! theorem {
        ($n:literal, $bs:tt, $ty:expr, $pf:expr) => {{
            let ty = pi!($bs, $ty);
            let proof = lam!($bs, $pf);
            let id = intern_dotted_name(&mut env.names, $n);
            if let Some(existing) = env.get(id) {
                if !matches!(existing.kind, DeclKind::Theorem)
                    || !existing.level_params.is_empty()
                    || !env.exprs.struct_eq(existing.ty, ty)
                {
                    return Err(LkReject::AuditFailed);
                }
            } else {
                crate::add_theorem_checked(env, id, vec![], ty, proof)
                    .map_err(|_| LkReject::AuditFailed)?;
            }
        }};
    }
    macro_rules! succ {
        ($n:expr) => {
            app!("Nat.succ", $n)
        };
    }
    macro_rules! add {
        ($a:expr, $b:expr) => {
            app!("Nat.add", $a, $b)
        };
    }
    macro_rules! equal {
        ($a:expr, $b:expr) => {
            app!(eq, nat, $a, $b)
        };
    }
    // Transport a proposition in the local x along a natural equality.
    macro_rules! rewrite {
        ($l:expr, $r:expr, $e:expr, $goal:expr, $base:expr) => {{
            let motive = lam!([x:nat, t:equal!($l,x)], $goal);
            app!(subst, nat, $l, motive, $base, $r, $e)
        }};
    }
    macro_rules! induction {
        ($v:ident, $ty:expr, $base:expr, $step:expr) => {{
            let motive = lam!([$v:nat], $ty);
            let step = lam!([$v:nat, ih:$ty], $step);
            app!(rec, motive, $base, step, $v)
        }};
    }

    macro_rules! lift_succ {
        ($l:expr,$r:expr) => {
            rewrite!(
                $l,
                $r,
                ih,
                equal!(succ!($l), succ!(x)),
                app!(refl, nat, succ!($l))
            )
        };
    }
    let one = succ!(zero);
    let r0 = app!(refl, nat, zero);
    theorem!("Nat.add_zero", [a: nat], equal!(add!(a, zero), a), app!(refl, nat, a));
    let za = add!(zero, a);
    theorem!("Nat.zero_add", [a: nat], equal!(za, a),
        induction!(a, equal!(za, a), r0, lift_succ!(za, a)));
    let product = app!("Nat.mul", one, a);
    theorem!("Nat.one_mul", [a: nat], equal!(product, a),
        induction!(a, equal!(product, a), r0, lift_succ!(product, a)));

    let ab = add!(a, b);
    let left = add!(ab, c);
    let right = add!(a, add!(b, c));
    theorem!("Nat.add_assoc", [a: nat, b: nat, c: nat], equal!(left, right),
        induction!(c, equal!(left, right), app!(refl, nat, ab), lift_succ!(left, right)));
    let sa = succ!(a);
    let sab = add!(sa, b);
    theorem!("Nat.succ_add", [a: nat, b: nat], equal!(sab, succ!(ab)),
        induction!(b, equal!(sab, succ!(ab)), app!(refl, nat, sa), lift_succ!(sab, succ!(ab))));
    let ba = add!(b, a);
    let next = add!(succ!(b), a);
    theorem!("Nat.add_comm", [b: nat, a: nat], equal!(ba, ab),
        induction!(b, equal!(ba, ab), app!("Nat.zero_add", a),
            rewrite!(ba, ab, ih, equal!(next, succ!(x)), app!("Nat.succ_add", b, a))));
    Ok(())
}
