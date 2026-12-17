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

fn write_claim_file(name: &str, source: &str) -> String {
    let dir = std::env::temp_dir().join("leanker-claims-tests");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, source).unwrap();
    path.to_string_lossy().into_owned()
}

#[test]
fn verify_vectors_accepts_computational_equalities() {
    let source = "def add_two(x: lk.Nat) -> lk.Nat:\n    return x + 2\n";
    let result = run_json_cmd(&format!(
        r#"{{"cmd":"verify_vectors","inline_source":{},"assertions":["add_two(3) == 5","add_two(0) == 2"]}}"#,
        quote(source)
    ));
    assert!(result.contains("\"ok\":true"), "{result}");
    assert!(result.contains("\"checked\":2"), "{result}");
}

#[test]
fn verify_vectors_rejects_mismatch() {
    let source = "def add_two(x: lk.Nat) -> lk.Nat:\n    return x + 2\n";
    let result = run_json_cmd(&format!(
        r#"{{"cmd":"verify_vectors","inline_source":{},"assertions":["add_two(3) == 6"]}}"#,
        quote(source)
    ));
    assert!(result.contains("\"ok\":false"), "{result}");
}

#[test]
fn audit_claims_accepts_matching_proof() {
    let source = "import leanker as lk\n@lk.theorem\ndef claim() -> lk.Prop:\n    lk.goal_type(2 + 3 == 5)\n    return lk.refl()\n";
    let against = write_claim_file("claims-valid-spec.py", source);
    let candidate = write_claim_file("claims-valid-candidate.py", source);
    let result = run_json_cmd(&format!(
        r#"{{"cmd":"audit_claims","against":{},"candidate":{},"require":["claim"]}}"#,
        quote(&against),
        quote(&candidate)
    ));
    assert!(result.contains("\"ok\":true"), "{result}");
}

#[test]
fn audit_claims_rejects_candidate_axioms() {
    let spec = write_claim_file(
        "claims-axiom-spec.py",
        "import leanker as lk\n@lk.theorem\ndef claim() -> lk.Prop:\n    lk.goal_type(2 + 3 == 5)\n    return lk.refl()\n",
    );
    let candidate = write_claim_file(
        "claims-axiom-candidate.py",
        "import leanker as lk\n@lk.theorem\ndef claim() -> lk.Prop:\n    lk.goal_type(2 + 3 == 5)\n    return lk.refl()\n@lk.axiom\ndef smuggle() -> lk.Prop: ...\n",
    );
    let result = run_json_cmd(&format!(
        r#"{{"cmd":"audit_claims","against":{},"candidate":{},"require":["claim"]}}"#,
        quote(&spec),
        quote(&candidate)
    ));
    assert!(
        result.contains("\"error_kind\":\"policy_violation\""),
        "{result}"
    );
}

#[test]
fn audit_claims_rejects_changed_statement() {
    let spec = write_claim_file(
        "claims-mismatch-spec.py",
        "import leanker as lk\n@lk.theorem\ndef claim() -> lk.Prop:\n    lk.goal_type(2 + 3 == 5)\n    return lk.refl()\n",
    );
    let candidate = write_claim_file(
        "claims-mismatch-candidate.py",
        "import leanker as lk\n@lk.axiom\ndef claim() -> lk.Prop: ...\n",
    );
    let result = run_json_cmd(&format!(
        r#"{{"cmd":"audit_claims","against":{},"candidate":{},"require":["claim"]}}"#,
        quote(&spec),
        quote(&candidate)
    ));
    assert!(
        result.contains("\"error_kind\":\"policy_violation\""),
        "{result}"
    );
}

#[test]
fn audit_claims_auto_requires_specification_theorems() {
    let spec = write_claim_file(
        "claims-auto-spec.py",
        "import leanker as lk\n@lk.theorem\ndef unproved() -> lk.Prop:\n    lk.goal_type(1 == 2)\n    return lk.todo()\n",
    );
    let unrelated = write_claim_file(
        "claims-auto-unrelated.py",
        "import leanker as lk\n@lk.theorem\ndef unrelated() -> lk.Prop:\n    lk.goal_type(1 == 1)\n    return lk.refl()\n",
    );
    let rejected = run_json_cmd(&format!(
        r#"{{"cmd":"audit_claims","against":{},"candidate":{},"require":[]}}"#,
        quote(&spec),
        quote(&unrelated)
    ));
    assert!(
        rejected.contains("\"error_kind\":\"policy_violation\""),
        "{rejected}"
    );

    let proof_spec = write_claim_file(
        "claims-auto-claim-spec.py",
        "import leanker as lk\n@lk.theorem\ndef claim() -> lk.Prop:\n    lk.goal_type(2 + 3 == 5)\n    return lk.refl()\n",
    );
    let proof = write_claim_file(
        "claims-auto-claim-candidate.py",
        "import leanker as lk\n@lk.theorem\ndef claim() -> lk.Prop:\n    lk.goal_type(2 + 3 == 5)\n    return lk.refl()\n",
    );
    let accepted = run_json_cmd(&format!(
        r#"{{"cmd":"audit_claims","against":{},"candidate":{},"require":[]}}"#,
        quote(&proof_spec),
        quote(&proof)
    ));
    assert!(
        accepted.contains("\"verified_theorems\":[\"claim\"]"),
        "{accepted}"
    );
}

#[test]
fn named_session_rejects_axioms_disallowed_at_open() {
    let opened = run_json_cmd(r#"{"cmd":"session_open","allowed_axioms":[]}"#);
    let sid = opened
        .split("\"session_id\":")
        .nth(1)
        .unwrap()
        .split('}')
        .next()
        .unwrap();
    let axiom = "import leanker as lk\n@lk.axiom\ndef smuggled() -> lk.Prop: ...\n";
    for req in [
        format!(
            r#"{{"cmd":"verify","session_id":{sid},"inline_sources":[{}]}}"#,
            quote(axiom)
        ),
        format!(
            r#"{{"cmd":"verify","session_id":{sid},"allowed_axioms":["smuggled"],"inline_sources":[{}]}}"#,
            quote(axiom)
        ),
    ] {
        let result = run_json_cmd(&req);
        assert!(
            result.contains("\"error_kind\":\"policy_violation\""),
            "{result}"
        );
    }
    run_json_cmd(&format!(r#"{{"cmd":"session_close","session_id":{sid}}}"#));
}

#[test]
fn audit_claims_rejects_redefined_struct_used_by_specification() {
    let spec = write_claim_file(
        "claims-struct-spec.py",
        "import leanker as lk\nclass S(lk.Struct):\n    value: lk.Nat\n@lk.theorem\ndef claim(x: S) -> lk.Prop:\n    lk.goal_type(x.value == x.value)\n    return lk.refl()\n",
    );
    let candidate = write_claim_file(
        "claims-struct-candidate.py",
        "import leanker as lk\nclass S(lk.Struct):\n    value: lk.Nat\n    other: lk.Nat\n@lk.theorem\ndef claim(x: S) -> lk.Prop:\n    lk.goal_type(x.value == x.value)\n    return lk.refl()\n",
    );
    let result = run_json_cmd(&format!(
        r#"{{"cmd":"audit_claims","against":{},"candidate":{},"require":["claim"]}}"#,
        quote(&spec),
        quote(&candidate)
    ));
    assert!(
        result.contains("\"error_kind\":\"policy_violation\""),
        "{result}"
    );
}

#[test]
fn audit_claims_rejects_allowed_axiom_with_changed_type() {
    let spec = write_claim_file(
        "claims-pinned-axiom-spec.py",
        "import leanker as lk\n@lk.axiom\ndef premise() -> lk.Prop: ...\n@lk.theorem\ndef claim() -> lk.Prop:\n    lk.goal_type(1 == 1)\n    return lk.refl()\n",
    );
    let candidate = write_claim_file(
        "claims-pinned-axiom-candidate.py",
        "import leanker as lk\n@lk.axiom\ndef premise() -> lk.Nat: ...\n@lk.theorem\ndef claim() -> lk.Prop:\n    lk.goal_type(1 == 1)\n    return lk.refl()\n",
    );
    let result = run_json_cmd(&format!(
        r#"{{"cmd":"audit_claims","against":{},"candidate":{},"require":["claim"],"allowed_axioms":["premise"]}}"#,
        quote(&spec),
        quote(&candidate)
    ));
    assert!(
        result.contains("\"error_kind\":\"policy_violation\""),
        "{result}"
    );
}
