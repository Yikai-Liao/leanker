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

#[test]
fn named_sessions_are_isolated_and_reusable() {
    let open = || run_json_cmd(r#"{"cmd":"session_open"}"#);
    let first = open();
    let second = open();
    let id = |json: &str| {
        json.split("\"session_id\":")
            .nth(1)
            .unwrap()
            .split('}')
            .next()
            .unwrap()
            .parse::<u64>()
            .unwrap()
    };
    assert!(first.contains("session_id"), "{first}");
    let s1 = id(&first);
    let s2 = id(&second);
    assert_ne!(s1, s2, "{first} {second}");

    let source = "import leanker as lk\n@lk.theorem\ndef eq_self(x: lk.Nat) -> lk.Prop:\n    lk.goal_type(x == x)\n    return lk.refl()\n";
    for _ in 0..2 {
        let result = run_json_cmd(&format!(
            r#"{{"cmd":"verify","session_id":{s1},"inline_sources":[{}]}}"#,
            quote(source)
        ));
        assert!(result.contains("\"ok\":true"), "{result}");
    }
    for sid in [s1, s2] {
        assert!(
            run_json_cmd(&format!(r#"{{"cmd":"session_close","session_id":{sid}}}"#))
                .contains("\"ok\":true")
        );
    }
    let closed = run_json_cmd(&format!(r#"{{"cmd":"session_close","session_id":{s1}}}"#));
    assert!(closed.contains("\"ok\":false"), "{closed}");
}

fn quote(s: &str) -> String {
    format!(
        "\"{}\"",
        s.replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n")
    )
}
