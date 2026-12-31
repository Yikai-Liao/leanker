// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]
//! Release-level driver and CLI conformance.

use leanker::driver::run_json_cmd;
use std::process::Command;

fn req(json: &str) -> String {
    run_json_cmd(json)
}

fn proof_path(name: &str) -> String {
    format!("{}/../../proofs/{name}", env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn standalone_check_verify_and_policy() {
    let path = proof_path("prop_id.leanker");
    for cmd in ["check", "verify"] {
        let result = req(&format!(
            r#"{{"cmd":"{cmd}","sources":["{path}"],"jobs":2,"require":["PropId"]}}"#
        ));
        assert!(result.contains("\"ok\":true"), "{result}");
    }
    let missing = req(&format!(
        r#"{{"cmd":"verify","sources":["{path}"],"require":["Missing"]}}"#
    ));
    assert!(
        missing.contains("\"ok\":false") && missing.contains("\"error_kind\":\"policy_violation\""),
        "{missing}"
    );
    let claim = proof_path("prop_id.claim.ndjson");
    let axiom = req(&format!(
        r#"{{"cmd":"verify","sources":["{claim}"],"allowed_axioms":[]}}"#
    ));
    assert!(
        axiom.contains("\"ok\":false") && axiom.contains("\"error_kind\":\"policy_violation\""),
        "{axiom}"
    );
}

#[test]
fn standalone_audit_explicit_and_inferred() {
    for require in [r#"["PropId"]"#, "[]"] {
        let claim = proof_path("prop_id.claim.ndjson");
        let candidate = proof_path("prop_id.leanker");
        let result = req(&format!(
            r#"{{"cmd":"audit_claims","against":"{claim}","candidate":["{candidate}"],"require":{require}}}"#
        ));
        assert!(
            result.contains("\"ok\":true") && result.contains("\"verified_theorems\":[\"PropId\"]"),
            "{result}"
        );
    }
}

#[test]
fn reports_five_error_kinds() {
    let valid = proof_path("prop_id.leanker");
    let unknown = proof_path("manifest.json");
    let bad_proof = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/support/ill_typed.ndjson"
    );
    for (request, kind) in [
        (
            format!(r#"{{"cmd":"verify","sources":["{bad_proof}"]}}"#),
            "proof_rejected",
        ),
        (
            format!(r#"{{"cmd":"verify","sources":["{valid}"],"require":["Missing"]}}"#),
            "policy_violation",
        ),
        (
            format!(r#"{{"cmd":"verify","sources":["{unknown}"]}}"#),
            "unsupported_format",
        ),
        (
            r#"{"cmd":"verify","sources":["/no/such/missing.ndjson"]}"#.to_owned(),
            "missing_import",
        ),
        (
            r#"{"cmd":"verify","session_id":999999}"#.to_owned(),
            "engine_internal",
        ),
    ] {
        let result = req(&request);
        assert!(
            result.contains(&format!("\"error_kind\":\"{kind}\"")),
            "{result}"
        );
    }
    for (bad_req, expected_kind) in [
        (
            format!(r#"{{"cmd":"session_open","foundation_ndjson":"{valid}"}}"#),
            "unsupported_format",
        ),
        (
            format!(r#"{{"cmd":"verify","sources":["{valid}"],"unexpected":1}}"#),
            "unsupported_format",
        ),
        (
            r#"{"cmd":"session_open","base":"core"}"#.to_owned(),
            "unsupported_format",
        ),
    ] {
        let out = req(&bad_req);
        assert!(
            out.contains("\"ok\":false")
                && out.contains(&format!("\"error_kind\":\"{expected_kind}\"")),
            "{bad_req}: {out}"
        );
    }
}

fn cli(bin: &str, args: &[&str]) -> std::process::Output {
    Command::new(bin).args(args).output().unwrap()
}

#[test]
fn cli_versions_help_and_standalone_commands() {
    for (bin, name) in [
        (env!("CARGO_BIN_EXE_leanker"), "leanker"),
        (env!("CARGO_BIN_EXE_lk"), "lk"),
    ] {
        let version = cli(bin, &["--version"]);
        assert!(version.status.success());
        assert!(String::from_utf8_lossy(&version.stdout).starts_with(name));
        assert!(cli(bin, &["--help"]).status.success());
    }
    let lk = env!("CARGO_BIN_EXE_lk");
    let leanker_path = proof_path("prop_id.leanker");
    let claim_path = proof_path("prop_id.claim.ndjson");
    assert!(
        cli(lk, &["verify", "--require", "PropId", &leanker_path])
            .status
            .success()
    );
    assert!(
        cli(lk, &["audit", "--against", &claim_path, &leanker_path])
            .status
            .success()
    );
    for args in [
        vec!["lift"],
        vec!["stubgen"],
        vec!["check"],
        vec!["verify", "removed.py"],
        vec![
            "audit",
            "--against",
            &claim_path,
            &leanker_path,
            "removed.py",
        ],
    ] {
        assert!(!cli(lk, &args).status.success(), "{args:?}");
    }
}
