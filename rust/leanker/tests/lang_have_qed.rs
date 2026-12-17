//! Tests named cuts and the certifying `lk.qed` solver cascade.
// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

use leanker::io::prelude::build_core_prelude;
use leanker::lang::{CompileMode, compile_module, compile_module_in_session};
use std::collections::HashMap;

#[test]
fn have_and_qed_verify() {
    let mut env = build_core_prelude().unwrap();
    compile_module(&mut env, "@lk.theorem\ndef auto_qed() -> lk.Proof:\n    lk.ensures(2 + 3 == 5)\n    return lk.qed()\n").unwrap();
    compile_module(&mut env, "@lk.theorem\ndef named_have(x: lk.Nat) -> lk.Proof:\n    h = lk.have(x == x, by=lk.refl())\n    return lk.qed(x == x, by=h)\n").unwrap();
    assert!(env.axiom_names().is_empty());
}

#[test]
fn dead_have_is_rejected_in_verify_mode() {
    let mut env = build_core_prelude().unwrap();
    let result = compile_module_in_session(
        &mut env,
        &mut HashMap::new(),
        &mut Vec::new(),
        "@lk.theorem\ndef dead_have(x: lk.Nat) -> lk.Proof:\n    dead = lk.have(x == x, by=lk.refl())\n    return lk.qed(x == x, by=lk.refl())\n",
        CompileMode::Verify,
    );
    assert!(result.unwrap_err().to_string().contains("unused proof cut"));
}

#[test]
fn underscore_have_may_be_unused() {
    let mut env = build_core_prelude().unwrap();
    compile_module(&mut env, "@lk.theorem\ndef unused_have(x: lk.Nat) -> lk.Proof:\n    _intentionally_unused = lk.have(x == x, by=lk.refl())\n    return lk.qed(x == x, by=lk.refl())\n").unwrap();
}

#[test]
fn multi_have_chain_and_earlier_have_across_later_wrapper_verify() {
    let mut env = build_core_prelude().unwrap();
    compile_module(
        &mut env,
        "@lk.theorem\ndef use_earlier_have_across_later(x: lk.Nat) -> lk.Proof:\n    h1 = lk.have(x == x, by=lk.refl())\n    _h2 = lk.have(0 == 0, by=lk.refl())\n    return lk.qed(x == x, by=h1)\n",
    )
    .unwrap();
    compile_module(
        &mut env,
        "@lk.theorem\ndef chain_two_haves(x: lk.Nat) -> lk.Proof:\n    h1 = lk.have(x == x, by=lk.refl())\n    h2 = lk.have(x == x, by=h1)\n    return lk.qed(x == x, by=h2)\n",
    )
    .unwrap();
    let dead_first = compile_module_in_session(
        &mut env,
        &mut HashMap::new(),
        &mut Vec::new(),
        "@lk.theorem\ndef dead_earlier_have(x: lk.Nat) -> lk.Proof:\n    h1 = lk.have(0 == 0, by=lk.refl())\n    h2 = lk.have(x == x, by=lk.refl())\n    return lk.qed(x == x, by=h2)\n",
        CompileMode::Verify,
    );
    assert!(
        dead_first
            .unwrap_err()
            .to_string()
            .contains("unused proof cut `h1`")
    );
}
