// SPDX-License-Identifier: BSD-2-Clause
//! Core-prelude defaults in the JSON driver.
#![forbid(unsafe_code)]

use leanker::driver::run_json_cmd;

#[test]
fn standalone_core_default_checks_and_verifies_python_proofs() {
    let valid = "import leanker as lk\n@lk.theorem\ndef eq_self(x: lk.Nat) -> lk.Prop:\n    lk.goal_type(x == x)\n    return lk.refl()\n";
    let verified = run_json_cmd(&format!(
        r#"{{"cmd":"verify","inline_sources":[{}]}}"#,
        quote(valid)
    ));
    assert!(verified.contains("\"ok\":true"), "{verified}");

    let todo = "import leanker as lk\n@lk.theorem\ndef unfinished(x: lk.Nat) -> lk.Prop:\n    lk.goal_type(x == x)\n    return lk.todo()\n";
    let checked = run_json_cmd(&format!(
        r#"{{"cmd":"check","inline_sources":[{}]}}"#,
        quote(todo)
    ));
    assert!(checked.contains("\"ok\":true"), "{checked}");
    assert!(checked.contains("\"hasTodoHoles\":true"), "{checked}");

    let bad = "import leanker as lk\n@lk.theorem\ndef bad(x: lk.Nat) -> lk.Prop:\n    lk.goal_type(x == x + 1)\n    return lk.refl()\n";
    let rejected = run_json_cmd(&format!(
        r#"{{"cmd":"verify","inline_sources":[{}]}}"#,
        quote(bad)
    ));
    assert!(rejected.contains("\"ok\":false"), "{rejected}");
    assert!(
        rejected.contains("\"error_kind\":\"proof_rejected\""),
        "{rejected}"
    );
}

fn quote(s: &str) -> String {
    format!(
        "\"{}\"",
        s.replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n")
    )
}
