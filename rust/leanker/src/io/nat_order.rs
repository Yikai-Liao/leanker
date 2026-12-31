// SPDX-License-Identifier: BSD-2-Clause

use crate::{BinderInfo, ConstantInfo, DeclKind, Environment, Reducibility, Safety};

fn name(env: &mut Environment, value: &str) -> u32 {
    crate::syntax::intern_dotted_name(&mut env.names, value)
}

fn constant(env: &mut Environment, value: &str) -> u32 {
    let id = name(env, value);
    env.exprs.mk_const(&env.levels, id, &[])
}

fn add_def(
    env: &mut Environment,
    value: &str,
    ty: u32,
    body: u32,
    reducibility: Reducibility,
) -> Result<(), String> {
    let id = name(env, value);
    crate::add_decl_checked(
        env,
        ConstantInfo {
            name: id,
            level_params: Vec::new(),
            ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(body),
                reducibility,
            },
        },
    )
}

pub(super) fn register_nat_order_and_pow(env: &mut Environment) -> Result<(), String> {
    let nat = env.exprs.mk_const(&env.levels, env.wk.nat, &[]);
    let zero = env.exprs.mk_const(&env.levels, env.wk.nat_zero, &[]);
    let succ = env.exprs.mk_const(&env.levels, env.wk.nat_succ, &[]);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let b3 = env.exprs.mk_bvar(3);
    let nat_to_nat = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat);
    let bin_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat_to_nat);
    let rec_id = name(env, "Nat.rec");
    let rec = env
        .exprs
        .mk_const(&env.levels, rec_id, &[crate::syntax::LEVEL_ONE]);
    let motive = env.exprs.mk_lam(0, BinderInfo::Default, nat, nat);
    let one = env.exprs.mk_app(succ, zero);
    let mul = constant(env, "Nat.mul");
    let step_body = env.exprs.mk_app_many(mul, &[b0, b3]);
    let step_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat, step_body);
    let step = env.exprs.mk_lam(0, BinderInfo::Default, nat, step_inner);
    let rec_body = env.exprs.mk_app_many(rec, &[motive, one, step, b0]);
    let pow_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, rec_body);
    let pow_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, pow_a);
    add_def(env, "Nat.pow", bin_ty, pow_body, Reducibility::Regular(3))?;

    let bool_ty = constant(env, "Bool");
    let beq = constant(env, "Nat.beq");
    let sub = constant(env, "Nat.sub");
    let difference = env.exprs.mk_app_many(sub, &[b1, b0]);
    let beq_body = env.exprs.mk_app_many(beq, &[difference, zero]);
    let ble_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, beq_body);
    let ble_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, ble_a);
    let nat_to_bool = env.exprs.mk_pi(0, BinderInfo::Default, nat, bool_ty);
    let bool_bin_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat_to_bool);
    add_def(
        env,
        "Nat.ble",
        bool_bin_ty,
        ble_body,
        Reducibility::Regular(3),
    )?;

    let ble = constant(env, "Nat.ble");
    let succ_a = env.exprs.mk_app(succ, b1);
    let blt_call = env.exprs.mk_app_many(ble, &[succ_a, b0]);
    let blt_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, blt_call);
    let blt_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, blt_a);
    add_def(
        env,
        "Nat.blt",
        bool_bin_ty,
        blt_body,
        Reducibility::Regular(4),
    )?;

    let prop = env.exprs.mk_sort(&env.levels, crate::syntax::LEVEL_ZERO);
    let eq_id = name(env, "Eq");
    let eq = env
        .exprs
        .mk_const(&env.levels, eq_id, &[crate::syntax::LEVEL_ONE]);
    let true_c = constant(env, "Bool.true");
    let ble = constant(env, "Nat.ble");
    let le_bool = env.exprs.mk_app_many(ble, &[b1, b0]);
    let le_prop = env.exprs.mk_app_many(eq, &[bool_ty, le_bool, true_c]);
    let le_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, le_prop);
    let le_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, le_a);
    let nat_to_prop = env.exprs.mk_pi(0, BinderInfo::Default, nat, prop);
    let prop_bin_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat_to_prop);
    add_def(env, "Nat.le", prop_bin_ty, le_body, Reducibility::Abbrev)?;

    let le = constant(env, "Nat.le");
    let succ_a = env.exprs.mk_app(succ, b1);
    let lt_call = env.exprs.mk_app_many(le, &[succ_a, b0]);
    let lt_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, lt_call);
    let lt_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, lt_a);
    add_def(env, "Nat.lt", prop_bin_ty, lt_body, Reducibility::Abbrev)?;

    register_order_theorems(env)
}

// Build open terms with named locals. Abstract each local at its binder, so the
// induction hypotheses and dependent motives do not need manual index shifts.
fn register_order_theorems(env: &mut Environment) -> Result<(), String> {
    use crate::syntax::{LEVEL_ONE, LEVEL_ZERO};
    let nat = constant(env, "Nat");
    let bool_ty = constant(env, "Bool");
    let zero = constant(env, "Nat.zero");
    let tt = constant(env, "Bool.true");
    let ff = constant(env, "Bool.false");
    let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let poly = |env: &mut Environment, s, levels: &[u32]| {
        let id = name(env, s);
        env.exprs.mk_const(&env.levels, id, levels)
    };
    let eq = poly(env, "Eq", &[LEVEL_ONE]);
    let refl = poly(env, "Eq.refl", &[LEVEL_ONE]);
    let subst = poly(env, "Eq.rec", &[LEVEL_ZERO, LEVEL_ONE]);
    let rec = poly(env, "Nat.rec", &[LEVEL_ZERO]);
    let bool_rec = poly(env, "Bool.rec", &[LEVEL_ONE]);
    let [a, b, c, d, x, y, h, g, ih, p, f, z, s, t] =
        std::array::from_fn(|i| env.exprs.mk_fvar(i as u32));
    macro_rules! app {
        ($n:literal, $($arg:expr),+) => {{
            let head = constant(env, $n);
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
                body = env.exprs.$mk(0, BinderInfo::Default, dom, closed);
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
            let id = name(env, $n);
            crate::add_theorem_checked(env, id, vec![], ty, proof)
                .map_err(|e| format!("{}: {e}", $n))?;
        }};
    }
    macro_rules! succ {
        ($n:expr) => {
            app!("Nat.succ", $n)
        };
    }
    macro_rules! le {
        ($a:expr, $b:expr) => {
            app!("Nat.le", $a, $b)
        };
    }
    macro_rules! sub {
        ($a:expr, $b:expr) => {
            app!("Nat.sub", $a, $b)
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
    let truth = app!(refl, bool_ty, tt);
    let one = succ!(zero);
    let goal = app!("Nat.lt", zero, one);
    let id = name(env, "Nat.zero_lt_one");
    crate::add_theorem_checked(env, id, vec![], goal, truth)?;
    let sa = succ!(a);
    let sb = succ!(b);
    let lt_ab = app!("Nat.lt", a, b);
    theorem!("Nat.succ_le_of_lt", [a: nat, b: nat, h: lt_ab], le!(sa, b), h);
    theorem!("Nat.lt_of_succ_le", [a: nat, b: nat, h: le!(sa, b)], lt_ab, h);

    let pred = constant(env, "Nat.pred");
    theorem!("Nat.pred_succ", [a: nat], equal!(app!(pred, sa), a), app!(refl, nat, a));
    theorem!("Nat.pred_congr", [a: nat, b: nat, h: equal!(a, b)],
        equal!(app!(pred, a), app!(pred, b)),
        rewrite!(a, b, h, equal!(app!(pred, a), app!(pred, x)), app!(refl, nat, app!(pred, a))));
    let zero_sub = equal!(sub!(zero, b), zero);
    theorem!("Nat.zero_sub", [b: nat], zero_sub,
        induction!(b, zero_sub, app!(refl, nat, zero),
            app!("Nat.pred_congr", sub!(zero, b), zero, ih)));
    let succ_sub = equal!(sub!(sa, sb), sub!(a, b));
    theorem!("Nat.succ_sub_succ", [a: nat, b: nat], succ_sub,
        induction!(b, succ_sub, app!(refl, nat, a),
            app!("Nat.pred_congr", sub!(sa, sb), sub!(a, b), ih)));
    // Transport the zero test in both directions across successor cancellation.
    let test = app!(eq, bool_ty, app!("Nat.beq", x, zero), tt);
    theorem!("Nat.le_of_sub_eq_zero", [a: nat, b: nat, h: equal!(sub!(a, b), zero)], le!(a, b),
        app!(rewrite!(sub!(a, b), zero, h, pi!([g: test], le!(a, b)), lam!([g: le!(a, b)], g)), truth));
    theorem!("Nat.zero_le", [b: nat], le!(zero, b),
        app!("Nat.le_of_sub_eq_zero", zero, b, app!("Nat.zero_sub", b)));
    let cancel = app!("Nat.succ_sub_succ", a, b);
    theorem!("Nat.le_of_succ_le_succ", [a: nat, b: nat, h: le!(sa, sb)], le!(a, b),
        rewrite!(sub!(sa, sb), sub!(a, b), cancel, test, h));
    theorem!("Nat.succ_le_succ", [a: nat, b: nat, h: le!(a, b)], le!(sa, sb),
        app!(rewrite!(sub!(sa, sb), sub!(a, b), cancel, pi!([g: test], le!(sa, sb)),
            lam!([g: le!(sa, sb)], g)), h));
    theorem!("Nat.le_refl", [a: nat], le!(a, a),
        induction!(a, le!(a, a), truth, app!("Nat.succ_le_succ", a, a, ih)));
    theorem!("Nat.le_succ", [a: nat], le!(a, sa),
        induction!(a, le!(a, sa), truth, app!("Nat.succ_le_succ", a, sa, ih)));

    // A successor cannot be <= 0: use Bool.rec to transport True to any P
    // along the resulting false = true.
    let family = app!(
        bool_rec,
        lam!([y: bool_ty], prop),
        constant(env, "True"),
        p,
        y
    );
    let absurd = lam!([y: bool_ty, t: app!(eq, bool_ty, ff, y)], family);
    theorem!("Nat.succ_le_zero_elim", [a: nat, h: le!(sa, zero), p: prop], p,
        app!(subst, bool_ty, ff, absurd, constant(env, "True.intro"), tt, h));

    // A successful zero test rules out the successor case of the difference.
    let zero_test = pi!([h: test], equal!(x, zero));
    let base = lam!([h: le!(zero, zero)], app!(refl, nat, zero));
    let step = lam!([x: nat, ih: zero_test, h: le!(succ!(x), zero)],
        app!("Nat.succ_le_zero_elim", x, h, equal!(succ!(x), zero)));
    theorem!("Nat.sub_eq_zero_of_le", [a: nat, b: nat, h: le!(a, b)], equal!(sub!(a, b), zero),
        app!(rec, lam!([x: nat], zero_test), base, step, sub!(a, b), h));
    let ble_true = app!(eq, bool_ty, app!("Nat.ble", a, b), tt);
    theorem!("Nat.ble_true_iff", [a: nat, b: nat], app!("Iff", ble_true, le!(a, b)),
        app!("Iff.intro", ble_true, le!(a, b), lam!([h: ble_true], h), lam!([h: le!(a, b)], h)));

    // Simultaneous induction on a pair: strip successors until one side is zero.
    let binary = pi!([a: nat, b: nat], prop);
    let left = pi!([b: nat], app!(p, zero, b));
    let right = pi!([a: nat], app!(p, sa, zero));
    let both = pi!([a: nat, b: nat, h: app!(p, a, b)], app!(p, sa, sb));
    let row = pi!([b: nat], app!(p, a, b));
    let next = lam!([b: nat, g: app!(p, sa, b)], app!(s, a, b, app!(ih, b)));
    let next_row = app!(rec, lam!([b: nat], app!(p, sa, b)), app!(f, a), next);
    theorem!("Nat.diag_induction", [p: binary, z: left, f: right, s: both, a: nat], row,
        induction!(a, row, z, next_row));

    // Derive induction along <=. In the successor case shift the predicate
    // by one, then apply the predecessor pair's induction principle.
    let unary = pi!([x: nat], prop);
    let step = pi!([x: nat, g: app!(p, x)], app!(p, succ!(x)));
    let along = pi!([h: le!(a, b), p: unary, z: app!(p, a), s: step], app!(p, b));
    let base = lam!([b: nat, h: le!(zero, b), p: unary, z: app!(p, zero), s: step],
        app!(rec, p, z, s, b));
    let impossible = lam!([a: nat, h: le!(sa, zero), p: unary, z: app!(p, sa), s: step],
        app!("Nat.succ_le_zero_elim", a, h, app!(p, zero)));
    let shift = lam!([x: nat], app!(p, succ!(x)));
    let shift_step = lam!([x: nat, g: app!(p, succ!(x))], app!(s, succ!(x), g));
    let lift = lam!([a: nat, b: nat, ih: along, h: le!(sa, sb), p: unary, z: app!(p, sa), s: step],
        app!(ih, app!("Nat.le_of_succ_le_succ", a, b, h), shift, z, shift_step));
    theorem!("Nat.le_induction", [a: nat, b: nat], along,
        app!("Nat.diag_induction", lam!([a: nat, b: nat], along), base, impossible, lift, a, b));

    let zero_case = lam!([b: nat, h: le!(zero, b), g: le!(b, zero)],
        rewrite!(b, zero, app!("Nat.sub_eq_zero_of_le", b, zero, g), equal!(x, b), app!(refl, nat, b)));
    let anti = pi!([h: le!(a, b), g: le!(b, a)], equal!(a, b));
    let impossible = lam!([a: nat, h: le!(sa, zero), g: le!(zero, sa)],
        app!("Nat.succ_le_zero_elim", a, h, equal!(sa, zero)));
    let prev = app!(
        ih,
        app!("Nat.le_of_succ_le_succ", a, b, h),
        app!("Nat.le_of_succ_le_succ", b, a, g)
    );
    let lift = lam!([a: nat, b: nat, ih: anti, h: le!(sa, sb), g: le!(sb, sa)],
        rewrite!(a, b, prev, equal!(sa, succ!(x)), app!(refl, nat, sa)));
    theorem!("Nat.le_antisymm", [a: nat, b: nat], anti,
        app!("Nat.diag_induction", lam!([a: nat, b: nat], anti), zero_case, impossible, lift, a, b));

    // Extending the right endpoint preserves a successful zero test.
    let difference_zero = app!("Nat.sub_eq_zero_of_le", a, b, h);
    theorem!("Nat.le_succ_of_le", [a: nat, b: nat, h: le!(a, b)], le!(a, sb),
        app!("Nat.le_of_sub_eq_zero", a, sb,
            app!("Nat.pred_congr", sub!(a, b), zero, difference_zero)));
    theorem!("Nat.le_trans", [a: nat, b: nat, c: nat, h: le!(a, b), g: le!(b, c)], le!(a, c),
        app!("Nat.le_induction", b, c, g, lam!([x: nat], le!(a, x)), h,
            lam!([x: nat, z: le!(a, x)], app!("Nat.le_succ_of_le", a, x, z))));
    theorem!("Nat.le_of_lt", [a: nat, b: nat, h: lt_ab], le!(a, b),
        app!("Nat.le_trans", a, sa, b, app!("Nat.le_succ", a), h));
    let lt_ac = app!("Nat.lt", a, c);
    let lt_bc = app!("Nat.lt", b, c);
    theorem!("Nat.lt_of_lt_of_le", [a: nat, b: nat, c: nat, h: lt_ab, g: le!(b, c)], lt_ac,
        app!("Nat.le_trans", sa, b, c, h, g));
    theorem!("Nat.lt_of_le_of_lt", [a: nat, b: nat, c: nat, h: le!(a, b), g: lt_bc], lt_ac,
        app!("Nat.le_trans", sa, sb, c, app!("Nat.succ_le_succ", a, b, h), g));

    let right = le!(add!(a, c), add!(b, c));
    theorem!("Nat.add_le_add_right", [a: nat, b: nat, h: le!(a, b), c: nat], right,
        induction!(c, right, h, app!("Nat.succ_le_succ", add!(a, c), add!(b, c), ih)));
    let bound = le!(add!(a, c), add!(b, x));
    theorem!("Nat.add_le_add", [a: nat, b: nat, c: nat, d: nat, h: le!(a, b), g: le!(c, d)],
        le!(add!(a, c), add!(b, d)),
        app!("Nat.le_induction", c, d, g, lam!([x: nat], bound),
            app!("Nat.add_le_add_right", a, b, h, c),
            lam!([x: nat, z: bound], app!("Nat.le_succ_of_le", add!(a, c), add!(b, x), z))));
    Ok(())
}
