//! Integration coverage for Python-facing solver methods.
// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

use leanker::io::prelude::build_core_prelude;
use leanker::lang::compile_module;

#[test]
fn python_solver_surface_compiles_and_verifies() {
    let mut env = build_core_prelude().unwrap();
    for source in [
        "@lk.theorem\ndef add_ground() -> 2 + 3 == 5:\n    return lk.decide()\n",
        "@lk.theorem\ndef beq_ground() -> Nat.beq(1, 2) == Bool.false:\n    return lk.decide()\n",
    ] {
        compile_module(&mut env, source).expect("decide theorem");
        assert!(env.axiom_names().is_empty());
    }
    for source in [
        "@lk.theorem\ndef linear_ground() -> 2 + 3 == 3 + 2:\n    return lk.linear()\n",
        "@lk.theorem\ndef omega_reflexive(x: lk.Nat) -> x == x:\n    return lk.omega()\n",
    ] {
        compile_module(&mut env, source).expect("solver theorem kernel-verifies");
        assert!(env.axiom_names().is_empty());
    }
}
