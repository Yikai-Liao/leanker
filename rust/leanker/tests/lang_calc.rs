// SPDX-License-Identifier: BSD-2-Clause
//! Kernel verification tests for equality-chain lowering.

#![forbid(unsafe_code)]

use leanker::io::prelude::build_core_prelude;
use leanker::lang::compile_module;

#[test]
fn calc_chains_and_qed_steps_verify() {
    let mut env = build_core_prelude().unwrap();
    compile_module(
        &mut env,
        "@lk.theorem\ndef chain(a: lk.Nat, b: lk.Nat, c: lk.Nat, hab: a == b, hbc: b == c) -> a == c:\n    return lk.calc(a, (\"==\", b, hab), (\"==\", c, hbc))\n",
    )
    .unwrap();
    compile_module(
        &mut env,
        "@lk.theorem\ndef qed_step(a: lk.Nat, b: lk.Nat, hab: a == b) -> a == b:\n    return lk.calc(a, (\"==\", b, lk.qed()))\n",
    )
    .unwrap();
    assert!(env.axiom_names().is_empty());
}
