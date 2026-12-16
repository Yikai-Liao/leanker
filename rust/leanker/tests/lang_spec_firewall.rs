//! Spec-Zone firewall and dependent-structure regression tests.
// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

use leanker::Environment;
use leanker::lang::compile_module;

fn seed_env() -> Environment {
    leanker::io::prelude::build_core_prelude().unwrap()
}

#[test]
fn given_ensures_proof_return_and_dependent_struct() {
    let mut env = seed_env();
    let report = compile_module(
        &mut env,
        r#"
import leanker as lk

@lk.theorem
def sym_eq(x: lk.Nat, y: lk.Nat) -> lk.Proof:
    lk.given(h=(x == x))
    lk.ensures(x == x)
    return h

def zero_eq_zero() -> 0 == 0:
    return lk.refl()

class FixedZero(lk.Struct):
    n: lk.Nat
    pf: n == 0

def fixed_zero() -> FixedZero:
    return FixedZero(0, zero_eq_zero())

def fixed_n(v: FixedZero) -> lk.Nat:
    return v.n

def fixed_pf(v: FixedZero) -> v.n == 0:
    return v.pf
"#,
    )
    .expect("spec-zone theorem and dependent struct compile and kernel-check");
    let theorem = report
        .compiled_decls
        .iter()
        .find(|d| d.export_name == "sym_eq")
        .unwrap();
    fn has_let(env: &Environment, e: u32) -> bool {
        matches!(env.exprs.kind(e), leanker::expr::ExprKind::Let(..))
    }
    assert!(!has_let(&env, theorem.ty));
}

#[test]
fn given_and_ensures_reject_after_local_binding() {
    for marker in ["lk.given(h=(x == x))", "lk.ensures(x == x)"] {
        let mut env = seed_env();
        let source = format!(
            "@lk.theorem\ndef bad(x: lk.Nat) -> lk.Proof:\n    z = x\n    {marker}\n    return lk.refl()\n"
        );
        assert!(
            compile_module(&mut env, &source).is_err(),
            "{marker} after let must fail"
        );
    }
}
