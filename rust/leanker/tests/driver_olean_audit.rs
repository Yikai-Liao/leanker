// SPDX-License-Identifier: BSD-2-Clause
//! Consumer tests for binary/object admission, checked claims, and session rollback.

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use leanker::driver::run_json_cmd;
use leanker::io::olean::{check_olean_paths, decode_olean_path_decls};
use leanker::{CheckOptions, ClaimSet, Environment, check_ndjson};

const OBJECT: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/support/olean/Proof.olean"
);
const CLAIM: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../proofs/prop_id.claim.ndjson"
);
const SAMPLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs/prop_id.leanker");
const TERMS: &str = r#"{"in":1,"str":{"pre":0,"str":"Aux"}}
{"in":2,"str":{"pre":0,"str":"PropId"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"name":0,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"forallE":{"name":0,"type":0,"body":3,"binderInfo":"default"}}
{"ie":5,"lam":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"ie":6,"lam":{"name":0,"type":0,"body":5,"binderInfo":"default"}}
{"ie":7,"forallE":{"name":0,"type":0,"body":4,"binderInfo":"default"}}
{"ie":8,"lam":{"name":0,"type":0,"body":6,"binderInfo":"default"}}
"#;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "driver-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn write(&self, name: &str, text: impl AsRef<[u8]>) -> String {
        let path = self.0.join(name);
        std::fs::write(&path, text).unwrap();
        path.into_os_string().into_string().unwrap()
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn success(request: &str) -> String {
    let result = run_json_cmd(request);
    assert!(result.starts_with("{\"ok\":true"), "{request}: {result}");
    result
}

fn reject(request: &str, kind: &str) {
    let result = run_json_cmd(request);
    assert!(
        result.contains(&format!("\"error_kind\":\"{kind}\"")),
        "{request}: {result}"
    );
}

struct Session(u64);
impl Session {
    fn open(fields: &str) -> Self {
        let response = success(&format!(r#"{{"cmd":"session_open"{fields}}}"#));
        Self(
            response
                .split_once("\"session_id\":")
                .unwrap()
                .1
                .trim_end_matches('}')
                .parse()
                .unwrap(),
        )
    }
    fn verify(&self, path: &str, fields: &str) -> String {
        format!(
            r#"{{"cmd":"verify","session_id":{},"sources":[{path:?}]{fields}}}"#,
            self.0
        )
    }
    fn close(&self) -> String {
        format!(r#"{{"cmd":"session_close","session_id":{}}}"#, self.0)
    }
}
impl Drop for Session {
    fn drop(&mut self) {
        run_json_cmd(&self.close());
    }
}

#[test]
fn binary_and_mixed_claim_audits_infer_only_reference_goals() {
    let session = Session::open("");
    for (reference, required) in [(OBJECT, "[]"), (CLAIM, "[]"), (CLAIM, r#"["PropId"]"#)] {
        let request = format!(
            r#"{{"cmd":"audit_claims","session_id":{},"against":{reference:?},"candidate" : [ {OBJECT:?} ],"require":{required}}}"#,
            session.0
        );
        assert!(success(&request).contains(r#""verified_theorems":["PropId"]"#));
    }
    let scratch = Scratch::new();
    let bogus = scratch.write("invalid.olean", b"not a Lean artifact");
    reject(&session.verify(&bogus, ""), "unsupported_format");
    assert!(
        success(&session.verify(OBJECT, r#", "require":["PropId"]"#))
            .contains("\"sessionHit\":true")
    );
}

#[test]
fn sessions_rollback_success_and_error_and_cannot_widen_policy() {
    let s1 = Session::open(r#", "allowed_axioms":[]"#);
    let s2 = Session::open("");
    assert_ne!(s1.0, s2.0);
    let scratch = Scratch::new();
    let base = Session::open(&format!(
        r#", "base":{CLAIM:?}, "allowed_axioms":["PropId"]"#
    ));
    reject(
        &base.verify(OBJECT, r#", "allowed_axioms":[]"#),
        "policy_violation",
    );
    success(&base.verify(OBJECT, ""));
    reject(
        &s1.verify(CLAIM, r#", "allowed_axioms":["PropId"]"#),
        "policy_violation",
    );
    for round in 0..70 {
        let name = format!("RoundAx_{round}");
        let path = scratch.write(
            "round.ndjson",
            format!(
                r#"{{"in":1,"str":{{"pre":0,"str":"{name}"}}}}
{{"ie":0,"sort":0}}
{{"axiom":{{"name":1,"type":0}}}}"#
            ),
        );
        assert!(success(&s2.verify(&path, "")).contains("\"sessionHit\":true"));
    }
    let missing_dependency = scratch.write(
        "missing.ndjson",
        format!(
            r#"{TERMS}{{"in":3,"str":{{"pre":0,"str":"RoundAx_0"}}}}
{{"ie":9,"const":{{"name":3,"us":[]}}}}
{{"thm":{{"name":2,"type":4,"value":9}}}}"#
        ),
    );
    for session in [&s1, &s2] {
        reject(&session.verify(&missing_dependency, ""), "proof_rejected");
        success(&session.verify(SAMPLE, r#", "require":["PropId"]"#));
    }
    success(&s1.close());
    reject(&s1.verify(OBJECT, ""), "engine_internal");
    success(&s2.verify(OBJECT, ""));
}

#[test]
fn claims_reject_changed_statement_context_and_axiom_type() {
    let scratch = Scratch::new();
    let audit = |reference, candidate, allowed| {
        format!(
            r#"{{"cmd":"audit_claims","against":{reference:?},"candidate":{candidate:?},"allowed_axioms":[{allowed}],"require":["PropId"]}}"#
        )
    };
    let wrong = scratch.write(
        "wrong.ndjson",
        format!(r#"{TERMS}{{"thm":{{"name":2,"type":7,"value":8}}}}"#),
    );
    reject(&audit(CLAIM, &wrong, ""), "policy_violation");
    reject(&audit(OBJECT, &wrong, ""), "policy_violation");
    let with_axiom = scratch.write(
        "axiom.ndjson",
        format!(
            r#"{TERMS}{{"axiom":{{"name":1,"type":4}}}}
{{"ie":9,"const":{{"name":1,"us":[]}}}}
{{"thm":{{"name":2,"type":4,"value":9}}}}"#
        ),
    );
    reject(&audit(CLAIM, &with_axiom, ""), "policy_violation");
    let different_assumption = scratch.write(
        "pin.ndjson",
        format!(
            r#"{TERMS}{{"axiom":{{"name":1,"type":7}}}}
{{"axiom":{{"name":2,"type":4}}}}"#
        ),
    );
    reject(
        &audit(&different_assumption, &with_axiom, r#""Aux""#),
        "policy_violation",
    );
    let no_goals = scratch.write(
        "no_goals.ndjson",
        format!(r#"{TERMS}{{"def":{{"name":1,"type":0,"value":4,"safety":"safe"}}}}"#),
    );
    reject(
        &format!(r#"{{"cmd":"audit_claims","against":{no_goals:?},"candidate":{OBJECT:?}}}"#),
        "policy_violation",
    );
}

#[test]
fn importer_and_driver_check_the_proof_body_of_a_valid_proposition() {
    let scratch = Scratch::new();
    let mismatched = scratch.write("binary.ndjson", std::fs::read(OBJECT).unwrap());
    reject(
        &format!(r#"{{"cmd":"verify","sources":[{mismatched:?}]}}"#),
        "unsupported_format",
    );

    let bad = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/support/ill_typed.ndjson"
    );
    let bad_bytes = std::fs::read(bad).unwrap();
    let error =
        check_ndjson(&bad_bytes, &CheckOptions::default()).expect_err("ill-typed proof admitted");
    let mismatch = "body type does not match declared signature";
    assert!(error.to_string().contains(mismatch), "{error}");
    let verify = |path: &str| format!(r#"{{"cmd":"verify","sources":[{path:?}]}}"#);
    let result = run_json_cmd(&verify(bad));
    assert!(
        result.contains("\"error_kind\":\"proof_rejected\"") && result.contains(mismatch),
        "{result}"
    );

    let good_text = include_str!("support/ill_typed.ndjson").replace(
        r#"{"thm":{"name":1,"type":2,"value":4}}"#,
        r#"{"ie":5,"bvar":1}
{"ie":6,"forallE":{"name":0,"type":1,"body":5,"binderInfo":"default"}}
{"ie":7,"forallE":{"name":0,"type":0,"body":6,"binderInfo":"default"}}
{"thm":{"name":1,"type":7,"value":4}}"#,
    );
    check_ndjson(good_text.as_bytes(), &CheckOptions::default()).unwrap();
    let good = scratch.write("well_typed.ndjson", good_text);
    success(&verify(&good));
}

#[test]
fn explicit_olean_parts_need_their_predecessors() {
    let scratch = Scratch::new();
    let public = scratch.write("Proof.olean", std::fs::read(OBJECT).unwrap());
    let server = format!("{public}.server");
    let private = format!("{public}.private");
    let verify =
        |path: &str| format!(r#"{{"cmd":"verify","sources":[{path:?}],"require":["PropId"]}}"#);
    let missing = |path: &str| {
        reject(&verify(path), "missing_import");
        let check_err = check_olean_paths(&[path.into()], &[], &Default::default()).unwrap_err();
        assert!(
            check_err.to_string().starts_with("missing_import:"),
            "{path}: {check_err}"
        );
        let decode_err =
            decode_olean_path_decls(Path::new(path), &mut Environment::new()).unwrap_err();
        assert!(
            decode_err.to_string().starts_with("missing_import:"),
            "{path}: {decode_err}"
        );
    };
    let no_base_private = scratch.write("NoBase.olean.private", b"orphan private part");
    missing(&no_base_private);
    success(&verify(&public));
    missing(&server);
    missing(&private);
    scratch.write(
        "Proof.olean.private",
        b"must not be read without a server part",
    );
    missing(&private);
    success(&verify(&public));
    scratch.write("Proof.olean.server", b"not a Lean archive");
    reject(&verify(&server), "unsupported_format");
}

#[test]
fn importer_rejects_forward_references_and_checks_multi_word_axiom_whitelists() {
    let p = r#"{"axiom":{"name":1,"type":4}}"#;
    let p_ref = r#"{"const":{"name":1,"us":[]},"ie":9}"#;
    let names = TERMS.replace("\"Aux\"", "\"P\"");
    let mut all_allowed = vec!["P".to_owned()];
    let mut prefix = names.clone();
    for i in 3..69 {
        let name = format!("Unused{i}");
        writeln!(prefix, r#"{{"in":{i},"str":{{"pre":0,"str":"{name}"}}}}"#).unwrap();
        writeln!(prefix, r#"{{"axiom":{{"name":{i},"type":0}}}}"#).unwrap();
        all_allowed.push(name);
    }
    let oracle = format!("{names}{p}\n{}", r#"{"axiom":{"name":2,"type":4}}"#);
    for (first, second) in [(p_ref, p), (p, p_ref)] {
        let candidate = format!(
            r#"{prefix}{first}
{second}
{{"ie":10,"letE":{{"name":0,"type":4,"value":9,"body":1}}}}
{{"thm":{{"name":2,"type":4,"value":10}}}}"#
        );
        let deny_p: Vec<String> = all_allowed
            .iter()
            .filter(|a| a.as_str() != "P")
            .cloned()
            .collect();
        let err = check_ndjson(
            candidate.as_bytes(),
            &CheckOptions {
                allowed_axioms: Some(deny_p),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(err.to_string().contains("unauthorized axiom"), "{err}");

        let rep = check_ndjson(
            candidate.as_bytes(),
            &CheckOptions {
                allowed_axioms: Some(all_allowed.clone()),
                required_constants: vec!["PropId".into()],
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(rep.axioms.len(), 67);

        let unapproved_unused = ClaimSet::from_bytes(
            oracle.as_bytes(),
            &CheckOptions {
                allowed_axioms: Some(vec!["P".into()]),
                required_constants: vec!["PropId".into()],
                ..Default::default()
            },
        )
        .unwrap();
        assert!(unapproved_unused.check_bytes(candidate.as_bytes()).is_err());
    }
    let forward = format!(
        r#"{names}{p_ref}
{{"thm":{{"name":2,"type":4,"value":9}}}}
{p}"#
    );
    assert!(check_ndjson(forward.as_bytes(), &CheckOptions::default()).is_err());
}

#[test]
fn pinned_context_definitions_require_matching_kind_safety_and_body() {
    let header = format!(
        r#"{TERMS}{{"in":3,"str":{{"pre":0,"str":"D"}}}}
{{"axiom":{{"name":1,"type":4}}}}
{{"ie":9,"const":{{"name":1,"us":[]}}}}"#
    );
    let reference = format!(
        r#"{header}
{{"def":{{"name":3,"type":4,"value":6,"safety":"safe"}}}}
{{"axiom":{{"name":2,"type":4}}}}"#
    );
    let valid_candidate = format!(
        r#"{header}
{{"def":{{"name":3,"type":4,"value":6,"safety":"safe"}}}}
{{"thm":{{"name":2,"type":4,"value":9}}}}"#
    );
    let claims_no_ax = ClaimSet::from_bytes(
        reference.as_bytes(),
        &CheckOptions {
            allowed_axioms: Some(vec!["Aux".into()]),
            required_constants: vec!["PropId".into()],
            ..Default::default()
        },
    )
    .unwrap();
    claims_no_ax
        .check_bytes(valid_candidate.as_bytes())
        .unwrap();

    for mutated_def in [
        r#"{"axiom":{"name":3,"type":4}}"#,
        r#"{"opaque":{"name":3,"type":4,"value":6}}"#,
        r#"{"def":{"name":3,"type":4,"value":6,"safety":"partial"}}"#,
        r#"{"def":{"name":3,"type":4,"value":9,"safety":"safe"}}"#,
    ] {
        let bad = format!(
            r#"{header}
{mutated_def}
{{"thm":{{"name":2,"type":4,"value":9}}}}"#
        );
        assert!(
            claims_no_ax.check_bytes(bad.as_bytes()).is_err(),
            "accepted mutated pinned definition: {mutated_def}"
        );
    }
}

const CONE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/support/olean/cone");
const CONE_ROOT: &str = "ConeRoot.olean";

fn check_cone(dir: &Path, required: &[&str]) -> Result<leanker::CheckReport, leanker::KernelError> {
    check_olean_paths(
        &[dir.join(CONE_ROOT)],
        &[dir.to_path_buf()],
        &CheckOptions {
            jobs: 1,
            allowed_axioms: Some(Vec::new()),
            required_constants: required.iter().map(|name| (*name).into()).collect(),
            ..Default::default()
        },
    )
}

#[test]
fn transitive_import_all_finds_companion_requirements_in_either_order() {
    for required in [["HiddenId", "PublicId"], ["PublicId", "HiddenId"]] {
        let report = check_cone(Path::new(CONE), &required)
            .unwrap_or_else(|err| panic!("{required:?}: {err}"));
        assert_eq!(report.declarations, 2, "{required:?}");
    }
}

#[test]
fn transitive_import_all_seeds_a_requirement_outside_the_dependency_cone() {
    let report = check_cone(Path::new(CONE), &["ExtraId", "PublicId"]).unwrap();
    assert_eq!(report.declarations, 3);
}

#[test]
fn transitive_import_all_keeps_exact_string_segment_matching() {
    // The companion's Name.num cannot satisfy the string-only requirement "Numeric.42".
    let provider = Path::new(CONE).join("ConeProvider.olean.private");
    let report = check_olean_paths(&[provider], &[], &Default::default()).unwrap();
    assert_eq!(report.declarations, 5);

    for required in [
        "MissingId",
        "Numeric.42",
        "",
        ".HiddenId",
        "HiddenId.",
        "Hidden..Id",
    ] {
        let err = check_cone(Path::new(CONE), &["PublicId", required]).unwrap_err();
        assert_eq!(err.decl.as_deref(), Some(required));
        assert_eq!(
            err.message,
            "required constant missing from verified environment"
        );
    }

    // Both siblings display as "Numeric.43". Neither occurs in a proof, so
    // the string theorem is admitted only if it is selected as a root.
    let report = check_cone(Path::new(CONE), &["PublicId", "Numeric.43"]).unwrap();
    assert_eq!(report.declarations, 3);
}

#[test]
fn transitive_import_all_rejects_absent_or_malformed_companion() {
    let scratch = Scratch::new();
    for name in [
        CONE_ROOT,
        "ConeMiddle.olean",
        "ConeProvider.olean",
        "ConeProvider.olean.server",
    ] {
        scratch.write(name, std::fs::read(Path::new(CONE).join(name)).unwrap());
    }
    let err = check_cone(&scratch.0, &["PublicId"]).unwrap_err();
    assert!(err.to_string().contains("HiddenId"), "{err}");

    scratch.write("ConeProvider.olean.private", b"not a Lean archive");
    let err = check_cone(&scratch.0, &["PublicId"]).unwrap_err();
    let message = err.to_string();
    assert!(
        message.contains("malformed .olean") && message.contains("ConeProvider"),
        "{err}"
    );
}
