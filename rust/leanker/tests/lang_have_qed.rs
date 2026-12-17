//! Tests named cuts and the certifying `lk.qed` solver cascade.
// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

use leanker::io::prelude::build_core_prelude;
use leanker::lang::compile_module;

#[test]
fn have_and_qed_verify() {
    let mut env = build_core_prelude().unwrap();
    compile_module(&mut env, "@lk.theorem\ndef auto_qed() -> lk.Proof:\n    lk.ensures(2 + 3 == 5)\n    return lk.qed()\n").unwrap();
    compile_module(&mut env, "@lk.theorem\ndef named_have(x: lk.Nat) -> lk.Proof:\n    h = lk.have(x == x, by=lk.refl())\n    return lk.qed(x == x, by=h)\n").unwrap();
    assert!(env.axiom_names().is_empty());
}
