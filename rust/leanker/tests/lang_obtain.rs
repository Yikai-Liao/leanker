// SPDX-License-Identifier: BSD-2-Clause

//! Integration coverage for existential witness destructuring.

#![forbid(unsafe_code)]

use leanker::io::prelude::build_core_prelude;
use leanker::lang::compile_module;

#[test]
fn obtain_eliminates_exists_into_a_proposition() {
    let mut env = build_core_prelude().expect("core prelude");
    compile_module(
        &mut env,
        r#"@lk.theorem
def obtain_exists(hex: lk.exists(lk.Nat, lambda n: n == n)) -> lk.Proof:
    lk.ensures(1 == 1)
    w, hw = lk.obtain(hex)
    return lk.qed(1 == 1, by=lk.refl())
"#,
    )
    .expect("existential elimination should kernel-check");
    assert!(env.axiom_names().is_empty());
}
