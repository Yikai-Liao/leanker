// SPDX-License-Identifier: BSD-2-Clause

//! Kernel checks for the core logic and equality prelude.

use leanker::io::prelude::build_core_prelude;
use leanker::syntax::{LEVEL_ONE, lookup_dotted_name};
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
        "False", "True", "Nat", "Not", "And", "Or", "Iff", "Eq", "Exists", "Bool",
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

    let false_c = c(&mut env, "False", &[]);
    let not = c(&mut env, "Not", &[]);
    let not_ty = env.exprs.mk_app(not, false_c);
    let b0 = env.exprs.mk_bvar(0);
    let not_proof = env.exprs.mk_lam(0, BinderInfo::Default, false_c, b0);
    let theorem = id(&mut env, "test_not");
    add_theorem_checked(&mut env, theorem, vec![], not_ty, not_proof).unwrap();
}
