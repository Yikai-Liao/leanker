// SPDX-License-Identifier: BSD-2-Clause
//! Tests lowering generator comprehensions into quantifiers.
#![forbid(unsafe_code)]

use leanker::io::prelude::build_core_prelude;
use leanker::lang::compile_module;
use leanker::syntax::LEVEL_ONE;
use leanker::{BinderInfo, add_theorem_checked};

fn id(env: &mut leanker::Environment, name: &str) -> u32 {
    leanker::syntax::intern_dotted_name(&mut env.names, name)
}

#[test]
fn lowers_generator_quantifiers() {
    let mut env = build_core_prelude().unwrap();
    compile_module(
        &mut env,
        r#"
import leanker as lk
@lk.theorem
def forall_refl():
    assert lk.forall(x == x for x in lk.Nat), lambda x: lk.refl()
@lk.theorem
def forall_guarded():
    assert lk.forall(x == 0 for x in lk.Nat if x == 0), lambda x: lambda h: h
def exists_goal() -> lk.Prop:
    return lk.exists(x == 0 for x in lk.Nat)
"#,
    )
    .unwrap();

    let nat = env.exprs.mk_const(&env.levels, env.wk.nat, &[]);
    let zero = env.exprs.mk_const(&env.levels, env.wk.nat_zero, &[]);
    let eq_id = id(&mut env, "Eq");
    let eq = env.exprs.mk_const(&env.levels, eq_id, &[LEVEL_ONE]);
    let x = env.exprs.mk_bvar(0);
    let pred_body = env.exprs.mk_app_many(eq, &[nat, x, zero]);
    let pred = env.exprs.mk_lam(0, BinderInfo::Default, nat, pred_body);
    let exists_id = id(&mut env, "Exists");
    let exists = env.exprs.mk_const(&env.levels, exists_id, &[LEVEL_ONE]);
    let goal = env.exprs.mk_app_many(exists, &[nat, pred]);
    let refl_id = id(&mut env, "Eq.refl");
    let refl = env.exprs.mk_const(&env.levels, refl_id, &[LEVEL_ONE]);
    let intro_id = id(&mut env, "Exists.intro");
    let intro = env.exprs.mk_const(&env.levels, intro_id, &[LEVEL_ONE]);
    let witness_proof = env.exprs.mk_app_many(refl, &[nat, zero]);
    let proof = env
        .exprs
        .mk_app_many(intro, &[nat, pred, zero, witness_proof]);
    let theorem = id(&mut env, "exists_zero");
    add_theorem_checked(&mut env, theorem, vec![], goal, proof).unwrap();
}
