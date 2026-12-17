// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! Reserved-kernel primitive and vector-verification firewalls.

use leanker::driver::run_json_cmd;

const EXPLOIT: &str = "import leanker as lk\n@lk.def_meta(export_name=\"Nat.div\")\ndef bogus(a: lk.Nat, b: lk.Nat) -> lk.Nat:\n    return 1\n@lk.theorem\ndef false_thm() -> lk.Prop:\n    lk.ensures(0 == 1)\n    return lk.refl()\n";

#[test]
fn reserved_nat_primitive_hijack_is_rejected() {
    let verify = run_json_cmd(&format!(
        r#"{{"cmd":"verify","inline_sources":[{}]}}"#,
        quote(EXPLOIT)
    ));
    assert!(verify.contains("\"ok\":false"), "{verify}");

    let dir = std::env::temp_dir();
    let spec = dir.join(".soundness_spec.py");
    let candidate = dir.join(".soundness_candidate.py");
    std::fs::write(&spec, "import leanker as lk\n@lk.theorem\ndef target() -> lk.Prop:\n    lk.ensures(0 == 0)\n    return lk.refl()\n").unwrap();
    std::fs::write(&candidate, EXPLOIT).unwrap();
    let audit = run_json_cmd(&format!(
        r#"{{"cmd":"audit_claims","against":{},"candidate":{},"require":["target"]}}"#,
        quote(&spec.to_string_lossy()),
        quote(&candidate.to_string_lossy())
    ));
    let _ = std::fs::remove_file(spec);
    let _ = std::fs::remove_file(candidate);
    assert!(audit.contains("\"ok\":false"), "{audit}");
}

#[test]
fn mangled_nat_primitives_are_rejected() {
    for name in ["Nat_d_div", "Nat_d_pow"] {
        let source = format!(
            "import leanker as lk\ndef {name}(a: lk.Nat, b: lk.Nat) -> lk.Nat:\n    return 1\n"
        );
        let result = run_json_cmd(&format!(
            r#"{{"cmd":"verify","inline_sources":[{}]}}"#,
            quote(&source)
        ));
        assert!(result.contains("\"ok\":false"), "{name}: {result}");
    }
}

#[test]
fn vectors_reject_axioms_and_injection_but_accept_ground_equality() {
    let axiom = "import leanker as lk\n@lk.axiom\ndef smuggle() -> lk.Prop: ...\n";
    let rejected_axiom = run_json_cmd(&format!(
        r#"{{"cmd":"verify_vectors","inline_source":{}}}"#,
        quote(axiom)
    ));
    assert!(
        rejected_axiom.contains("\"error_kind\":\"policy_violation\""),
        "{rejected_axiom}"
    );

    let injection = "1 == 2)\n    return lk.qed()\n";
    let rejected_injection = run_json_cmd(&format!(
        r#"{{"cmd":"verify_vectors","assertions":[{}]}}"#,
        quote(injection)
    ));
    assert!(
        rejected_injection.contains("\"error_kind\":\"policy_violation\""),
        "{rejected_injection}"
    );

    let accepted = run_json_cmd(r#"{"cmd":"verify_vectors","assertions":["2 + 3 == 5"]}"#);
    assert!(accepted.contains("\"ok\":true"), "{accepted}");
}

fn quote(value: &str) -> String {
    format!(
        "\"{}\"",
        value
            .replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n")
            .replace('\r', "\\r")
    )
}
