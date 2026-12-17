//! Tests Bool ternary if-else lowering.
// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

use leanker::io::prelude::build_core_prelude;
use leanker::lang::compile_module;

#[test]
fn lowers_if_else() {
    let mut env = build_core_prelude().unwrap();
    compile_module(
        &mut env,
        r#"
import leanker as lk

def choose(flag: Bool) -> lk.Nat:
    return 7 if flag else 3

def choose_py_bool(flag: bool) -> lk.Nat:
    return 7 if flag else 3

@lk.theorem
def choose_true():
    assert choose(Bool.true) == 7, lk.refl()

@lk.theorem
def choose_false():
    assert choose(Bool.false) == 3, lk.refl()

@lk.theorem
def choose_py_bool_true():
    assert choose_py_bool(True) == 7, lk.refl()
"#,
    )
    .unwrap();
}
