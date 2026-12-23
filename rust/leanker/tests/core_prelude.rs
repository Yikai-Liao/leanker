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

    for source in [
        "@lk.theorem\ndef weaken(x: lk.Nat) -> lk.Proof:\n    lk.given(h=(x <= 254))\n    lk.ensures(x <= 255)\n    return lk.qed()\n",
        "@lk.theorem\ndef increment(x: lk.Nat) -> lk.Proof:\n    lk.given(h=(x <= 254))\n    lk.ensures(x + 1 <= 255)\n    return lk.qed()\n",
        "@lk.theorem\ndef max_ground() -> lk.Proof:\n    lk.ensures(254 <= 18446744073709551615)\n    return lk.decide()\n",
        "@lk.theorem\ndef pow_five() -> lk.Proof:\n    lk.ensures(2 ** 5 == 32)\n    return lk.qed()\n",
        "@lk.theorem\ndef pow_compare() -> lk.Proof:\n    lk.ensures(3 * 5 + 4 < 2 ** 5)\n    return lk.qed()\n",
        "@lk.theorem\ndef pow_compare_large() -> lk.Proof:\n    lk.ensures(3 * (5 + 1) + 2 ** 3 < 2 ** (3 + 5))\n    return lk.qed()\n",
        "@lk.theorem\ndef le_four_five() -> lk.Proof:\n    lk.ensures(4 <= 5)\n    return lk.qed()\n",
        "@lk.theorem\ndef le_five_five() -> lk.Proof:\n    lk.ensures(5 <= 5)\n    return lk.qed()\n",
    ] {
        leanker::lang::compile_module(&mut env, source).expect("computable Nat order theorem");
    }
    assert!(
        leanker::lang::compile_module(
            &mut env,
            "@lk.theorem\ndef false_lt() -> lk.Proof:\n    lk.ensures(32 < 19)\n    return lk.qed()\n",
        )
        .is_err()
    );
}
