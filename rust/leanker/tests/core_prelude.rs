// SPDX-License-Identifier: BSD-2-Clause

//! Kernel checks for the core logic and equality prelude.

use leanker::io::prelude::build_core_prelude;
use leanker::syntax::{LEVEL_ONE, LEVEL_ZERO, lookup_dotted_name};
use leanker::{BinderInfo, add_theorem_checked};

fn id(env: &mut leanker::Environment, s: &str) -> u32 {
    leanker::syntax::intern_dotted_name(&mut env.names, s)
}
fn c(env: &mut leanker::Environment, s: &str, levels: &[u32]) -> u32 {
    let name = id(env, s);
    env.exprs.mk_const(&env.levels, name, levels)
}

#[test]
fn core_prelude_is_zero_axiom_and_admits_core_theorems() {
    let mut env = build_core_prelude().expect("core prelude");
    assert!(env.axiom_names().is_empty());
    for ty in [
        "False",
        "True",
        "Nat",
        "Not",
        "And",
        "Or",
        "Iff",
        "Eq",
        "Exists",
        "Bool",
        "Decidable",
        "Nat.add",
        "Nat.mul",
        "Nat.pred",
        "Nat.sub",
        "Nat.beq",
        "Nat.pow",
        "Nat.ble",
        "Nat.blt",
        "Nat.le",
        "Nat.lt",
        "Nat.succ_le_of_lt",
        "Nat.lt_of_succ_le",
        "Nat.zero_lt_one",
        "Nat.zero_le",
        "Nat.le_refl",
        "Nat.le_trans",
        "Nat.add_le_add",
        "Nat.le_of_lt",
        "Nat.lt_of_lt_of_le",
        "Nat.lt_of_le_of_lt",
        "Nat.le_antisymm",
        "Option",
        "Option.none",
        "Option.some",
        "Prod",
        "Prod.mk",
        "List",
        "List.nil",
        "List.cons",
    ] {
        let name = lookup_dotted_name(&env.names, ty).expect("interned type");
        assert!(env.contains(name), "missing {ty}");
    }

    let nat = env.exprs.mk_const(&env.levels, env.wk.nat, &[]);
    let zero = env.exprs.mk_const(&env.levels, env.wk.nat_zero, &[]);
    let eq = c(&mut env, "Eq", &[LEVEL_ONE]);
    let refl = c(&mut env, "Eq.refl", &[LEVEL_ONE]);
    let eq_ty = env.exprs.mk_app_many(eq, &[nat, zero, zero]);
    let eq_proof = env.exprs.mk_app_many(refl, &[nat, zero]);
    let theorem = id(&mut env, "test_eq_refl");
    add_theorem_checked(&mut env, theorem, vec![], eq_ty, eq_proof).unwrap();

    let succ = c(&mut env, "Nat.succ", &[]);
    let one = env.exprs.mk_app(succ, zero);
    let two = env.exprs.mk_app(succ, one);
    let three = env.exprs.mk_app(succ, two);
    let four = env.exprs.mk_app(succ, three);
    let five = env.exprs.mk_app(succ, four);
    let six = env.exprs.mk_app(succ, five);
    for (name, op, result) in [
        ("test_nat_add", "Nat.add", five),
        ("test_nat_mul", "Nat.mul", six),
    ] {
        let op = c(&mut env, op, &[]);
        let value = env.exprs.mk_app_many(op, &[two, three]);
        let eq_ty = env.exprs.mk_app_many(eq, &[nat, value, result]);
        let proof = env.exprs.mk_app_many(refl, &[nat, value]);
        let theorem = id(&mut env, name);
        add_theorem_checked(&mut env, theorem, vec![], eq_ty, proof).unwrap();
    }

    for (name, op, a, b, result) in [
        ("test_nat_sub_5_2", "Nat.sub", five, two, three),
        ("test_nat_sub_2_5", "Nat.sub", two, five, zero),
    ] {
        let op = c(&mut env, op, &[]);
        let value = env.exprs.mk_app_many(op, &[a, b]);
        let proposition = env.exprs.mk_app_many(eq, &[nat, value, result]);
        let proof = env.exprs.mk_app_many(refl, &[nat, value]);
        let theorem = id(&mut env, name);
        add_theorem_checked(&mut env, theorem, vec![], proposition, proof).unwrap();
    }
    let bool_ty = c(&mut env, "Bool", &[]);
    let beq = c(&mut env, "Nat.beq", &[]);
    for (name, a, b, result) in [
        ("test_nat_beq_2_2", two, two, c(&mut env, "Bool.true", &[])),
        ("test_nat_beq_1_2", one, two, c(&mut env, "Bool.false", &[])),
    ] {
        let value = env.exprs.mk_app_many(beq, &[a, b]);
        let proposition = env.exprs.mk_app_many(eq, &[bool_ty, value, result]);
        let proof = env.exprs.mk_app_many(refl, &[bool_ty, value]);
        let theorem = id(&mut env, name);
        add_theorem_checked(&mut env, theorem, vec![], proposition, proof).unwrap();
    }

    let true_c = c(&mut env, "True", &[]);
    let true_intro = c(&mut env, "True.intro", &[]);
    let and = c(&mut env, "And", &[]);
    let and_ty = env.exprs.mk_app_many(and, &[true_c, true_c]);
    let intro = c(&mut env, "And.intro", &[]);
    let and_proof = env
        .exprs
        .mk_app_many(intro, &[true_c, true_c, true_intro, true_intro]);
    let theorem = id(&mut env, "test_and_intro");
    add_theorem_checked(&mut env, theorem, vec![], and_ty, and_proof).unwrap();

    let option = c(&mut env, "Option", &[LEVEL_ZERO]);
    let option_nat = env.exprs.mk_app(option, nat);
    let some = c(&mut env, "Option.some", &[LEVEL_ZERO]);
    let some_nat_zero = env.exprs.mk_app_many(some, &[nat, zero]);
    let theorem = id(&mut env, "test_option_some");
    let proof = env.exprs.mk_app_many(refl, &[option_nat, some_nat_zero]);
    let proposition = env
        .exprs
        .mk_app_many(eq, &[option_nat, some_nat_zero, some_nat_zero]);
    add_theorem_checked(&mut env, theorem, vec![], proposition, proof).unwrap();

    let prod = c(&mut env, "Prod", &[LEVEL_ZERO, LEVEL_ZERO]);
    let prod_nat = env.exprs.mk_app_many(prod, &[nat, nat]);
    let prod_mk = c(&mut env, "Prod.mk", &[LEVEL_ZERO, LEVEL_ZERO]);
    let pair = env.exprs.mk_app_many(prod_mk, &[nat, nat, zero, zero]);
    let theorem = id(&mut env, "test_prod_mk");
    let proof = env.exprs.mk_app_many(refl, &[prod_nat, pair]);
    let proposition = env.exprs.mk_app_many(eq, &[prod_nat, pair, pair]);
    add_theorem_checked(&mut env, theorem, vec![], proposition, proof).unwrap();

    let list = c(&mut env, "List", &[LEVEL_ZERO]);
    let list_nat = env.exprs.mk_app(list, nat);
    let nil = c(&mut env, "List.nil", &[LEVEL_ZERO]);
    let cons = c(&mut env, "List.cons", &[LEVEL_ZERO]);
    let tail = env.exprs.mk_app(nil, nat);
    let values = env.exprs.mk_app_many(cons, &[nat, zero, tail]);
    let theorem = id(&mut env, "test_list_cons");
    let proof = env.exprs.mk_app_many(refl, &[list_nat, values]);
    let proposition = env.exprs.mk_app_many(eq, &[list_nat, values, values]);
    add_theorem_checked(&mut env, theorem, vec![], proposition, proof).unwrap();

    let false_c = c(&mut env, "False", &[]);
    let not = c(&mut env, "Not", &[]);
    let not_ty = env.exprs.mk_app(not, false_c);
    let b0 = env.exprs.mk_bvar(0);
    let not_proof = env.exprs.mk_lam(0, BinderInfo::Default, false_c, b0);
    let theorem = id(&mut env, "test_not");
    add_theorem_checked(&mut env, theorem, vec![], not_ty, not_proof).unwrap();

    check_nat_order(&mut env, nat, eq);
}

fn check_nat_order(env: &mut leanker::Environment, nat: u32, eq: u32) {
    use leanker::solve::{HypEntry, prove_decide, prove_omega};
    use leanker::syntax::NatLit;
    let [le, lt, add, mul, pow] =
        ["Nat.le", "Nat.lt", "Nat.add", "Nat.mul", "Nat.pow"].map(|name| c(env, name, &[]));
    let [
        one,
        two,
        three,
        four,
        five,
        nineteen,
        thirty_two,
        bound,
        upper,
        max,
    ] = [1, 2, 3, 4, 5, 19, 32, 254, 255, u64::MAX].map(|n| env.exprs.intern_nat(NatLit::Small(n)));
    let app = |env: &mut leanker::Environment, op, a, b| env.exprs.mk_app_many(op, &[a, b]);
    for (name, increment) in [("weaken", false), ("increment", true)] {
        let x = env.exprs.mk_bvar(0);
        let hyp = app(env, le, x, bound);
        let x = env.exprs.mk_bvar(1);
        let lhs = if increment { app(env, add, x, one) } else { x };
        let goal = app(env, le, lhs, upper);
        let proof = env.with_scoped_tc(|tc| {
            tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
            tc.push_binder_open(nat, None);
            let open_hyp = tc.open_bvars(hyp);
            tc.push_binder_open(open_hyp, None);
            let shifted = tc.tc.exprs.lift_loose_bvars(hyp, 0, 1);
            let h = tc.tc.exprs.mk_bvar(0);
            let hyps = [HypEntry {
                name: None,
                expr: h,
                ty: shifted,
            }];
            let proof = prove_decide(tc, &hyps, goal).or_else(|_| prove_omega(tc, goal, &hyps));
            tc.pop_binder();
            tc.pop_binder();
            proof.unwrap_or_else(|err| panic!("{name}: {err}"))
        });
        let ty = env.exprs.mk_pi(0, BinderInfo::Default, hyp, goal);
        let ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, ty);
        let proof = env.exprs.mk_lam(0, BinderInfo::Default, hyp, proof);
        let proof = env.exprs.mk_lam(0, BinderInfo::Default, nat, proof);
        let name = id(env, name);
        add_theorem_checked(env, name, vec![], ty, proof).unwrap();
    }
    let two_to_five = app(env, pow, two, five);
    let product = app(env, mul, three, five);
    let compare_lhs = app(env, add, product, four);
    let sum = app(env, add, five, one);
    let product = app(env, mul, three, sum);
    let two_to_three = app(env, pow, two, three);
    let large_lhs = app(env, add, product, two_to_three);
    let exponent = app(env, add, three, five);
    let large_rhs = app(env, pow, two, exponent);
    for (name, goal) in [
        ("max_ground", app(env, le, bound, max)),
        (
            "pow_five",
            env.exprs.mk_app_many(eq, &[nat, two_to_five, thirty_two]),
        ),
        ("pow_compare", app(env, lt, compare_lhs, two_to_five)),
        ("pow_compare_large", app(env, lt, large_lhs, large_rhs)),
        ("le_four_five", app(env, le, four, five)),
        ("le_five_five", app(env, le, five, five)),
    ] {
        let proof = env
            .with_scoped_tc(|tc| {
                tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
                prove_decide(tc, &[], goal).or_else(|_| prove_omega(tc, goal, &[]))
            })
            .unwrap_or_else(|err| panic!("{name}: {err}"));
        let name = id(env, name);
        add_theorem_checked(env, name, vec![], goal, proof).unwrap();
    }
    let rejected = app(env, lt, thirty_two, nineteen);
    env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        assert!(prove_decide(tc, &[], rejected).is_err());
        assert!(prove_omega(tc, rejected, &[]).is_err());
    });
    assert!(env.axiom_names().is_empty());
}
