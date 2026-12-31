// SPDX-License-Identifier: BSD-2-Clause
//! Consumer tests for binary/object admission, checked claims, and session rollback.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use leanker::driver::run_json_cmd;
use leanker::io::cone::{ExtractedDecl, load_ndjson_cone};
use leanker::io::equiv::{
    ComparatorConfig, audit_against_challenge_ndjson, audit_strict_olean_equivalence,
};
use leanker::io::olean::decode_olean_path_decls;
use leanker::syntax::intern_dotted_name;
use leanker::{DeclKind, Environment, add_decl_checked, add_theorem_checked};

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
fn ndjson_cone_checks_statement_kind_and_footprint() {
    let scratch = Scratch::new();
    let good = scratch.write(
        "good.ndjson",
        format!(r#"{TERMS}{{"thm":{{"name":2,"type":4,"value":6}}}}"#),
    );
    let bad_type = scratch.write(
        "type.ndjson",
        format!(r#"{TERMS}{{"thm":{{"name":2,"type":7,"value":8}}}}"#),
    );
    let bad_kind = scratch.write(
        "kind.ndjson",
        format!(r#"{TERMS}{{"axiom":{{"name":2,"type":4}}}}"#),
    );
    let axiom = scratch.write(
        "footprint.ndjson",
        format!(
            r#"{TERMS}{{"axiom":{{"name":1,"type":4}}}}
{{"ie":9,"const":{{"name":1,"us":[]}}}}
{{"thm":{{"name":2,"type":4,"value":9}}}}"#
        ),
    );
    let mismatched = scratch.write("binary.ndjson", std::fs::read(OBJECT).unwrap());
    reject(
        &format!(r#"{{"cmd":"verify","sources":[{mismatched:?}]}}"#),
        "unsupported_format",
    );
    let malformed = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/support/ill_typed.ndjson"
    );
    let error = match load_ndjson_cone(Path::new(malformed), &[], None, false) {
        Ok(_) => panic!("ill-typed foundation theorem was admitted"),
        Err(error) => error,
    };
    assert!(error.to_string().to_lowercase().contains("type"), "{error}");
    let cfg = ComparatorConfig {
        theorem_names: vec!["PropId".into()],
        ..Default::default()
    };
    for (path, accepted) in [
        (good, true),
        (bad_type, false),
        (bad_kind, false),
        (axiom.clone(), false),
    ] {
        let mut loaded = load_ndjson_cone(Path::new(&path), &[], None, false).unwrap();
        let report = audit_against_challenge_ndjson(
            Path::new(CLAIM),
            &mut loaded.env,
            &loaded.axiom_names,
            &loaded.const_axiom_masks,
            &cfg,
        )
        .unwrap();
        assert_eq!(report.ok, accepted, "{path}: {report:?}");
        if accepted {
            let report = audit_against_challenge_ndjson(
                Path::new(CLAIM),
                &mut loaded.env,
                &[],
                &Default::default(),
                &cfg,
            )
            .unwrap();
            assert!(
                !report.ok
                    && report
                        .violations
                        .iter()
                        .any(|v| v.contains("footprint missing"))
            );
        }
    }
    let pinned = ComparatorConfig {
        permitted_axioms: vec!["Aux".into()],
        ..cfg
    };
    let mut loaded = load_ndjson_cone(Path::new(&axiom), &[], None, false).unwrap();
    for (ty, accepted) in [(4, true), (7, false)] {
        let reference = scratch.write(
            "reference.ndjson",
            format!(
                r#"{TERMS}{{"axiom":{{"name":1,"type":{ty}}}}}
{{"axiom":{{"name":2,"type":4}}}}"#
            ),
        );
        let report = audit_against_challenge_ndjson(
            Path::new(&reference),
            &mut loaded.env,
            &loaded.axiom_names,
            &loaded.const_axiom_masks,
            &pinned,
        )
        .unwrap();
        assert_eq!(report.ok, accepted, "{report:?}");
    }
}

#[test]
fn binary_equivalence_returns_body_certificates_and_rejects_mismatch() {
    let mut env = Environment::new();
    let mut declarations = Vec::new();
    for (info, value) in decode_olean_path_decls(Path::new(OBJECT), &mut env).unwrap() {
        if matches!(info.kind, DeclKind::Theorem) {
            add_theorem_checked(
                &mut env,
                info.name,
                info.level_params.clone(),
                info.ty,
                value.unwrap(),
            )
            .unwrap();
        } else {
            add_decl_checked(&mut env, info.clone()).unwrap();
        }
        declarations.push(ExtractedDecl { info, value });
    }
    let report =
        audit_strict_olean_equivalence(&mut env, &[OBJECT.into()], &[], &declarations).unwrap();
    assert!(report.ok, "{report:?}");
    assert_eq!(report.decl_certs.len(), 2);
    assert!(
        report
            .decl_certs
            .iter()
            .all(|c| c.type_def_eq && c.value_def_eq && c.exact_expr_id_eq)
    );

    let mut changed = declarations
        .iter()
        .find(|d| matches!(d.info.kind, DeclKind::Def { .. }))
        .unwrap()
        .clone();
    let b0 = env.exprs.mk_bvar(0);
    changed.value = Some(
        env.exprs
            .mk_pi(0, leanker::BinderInfo::Default, changed.info.ty, b0),
    );
    let report = audit_strict_olean_equivalence(&mut env, &[], &[changed], &declarations).unwrap();
    assert!(
        !report.ok && report.violations.iter().any(|m| m.contains("body differs")),
        "{report:?}"
    );

    let mut changed = declarations
        .iter()
        .find(|d| matches!(d.info.kind, DeclKind::Def { .. }))
        .unwrap()
        .clone();
    let level = leanker::syntax::LEVEL_ONE;
    changed.value = Some(env.exprs.mk_sort(&env.levels, level));
    let next = leanker::syntax::intern_level_succ(&mut env.levels, level);
    changed.info.ty = env.exprs.mk_sort(&env.levels, next);
    let report = audit_strict_olean_equivalence(&mut env, &[], &[changed], &declarations).unwrap();
    assert!(
        !report.ok && report.violations.iter().any(|m| m.contains("type differs")),
        "{report:?}"
    );

    // A proof with the same proposition is definitionally equal by proof irrelevance,
    // but a proof that reaches an assumption must not receive a strict certificate.
    let mut env = Environment::new();
    let mut axiom_candidate = Vec::new();
    for (info, mut value) in decode_olean_path_decls(Path::new(OBJECT), &mut env).unwrap() {
        if matches!(info.kind, DeclKind::Theorem) {
            let axiom = intern_dotted_name(&mut env.names, "Assumption");
            add_decl_checked(
                &mut env,
                leanker::ConstantInfo {
                    name: axiom,
                    kind: DeclKind::Axiom,
                    ..info.clone()
                },
            )
            .unwrap();
            let assumption = env.exprs.mk_const(&env.levels, axiom, &[]);
            let helper = intern_dotted_name(&mut env.names, "Helper");
            add_theorem_checked(
                &mut env,
                helper,
                info.level_params.clone(),
                info.ty,
                assumption,
            )
            .unwrap();
            let proof = env.exprs.mk_const(&env.levels, helper, &[]);
            axiom_candidate.push(ExtractedDecl {
                info: env.get(helper).unwrap().clone(),
                value: Some(assumption),
            });
            add_theorem_checked(
                &mut env,
                info.name,
                info.level_params.clone(),
                info.ty,
                proof,
            )
            .unwrap();
            value = Some(proof);
        } else {
            add_decl_checked(&mut env, info.clone()).unwrap();
        }
        axiom_candidate.push(ExtractedDecl { info, value });
    }
    let report =
        audit_strict_olean_equivalence(&mut env, &[OBJECT.into()], &[], &axiom_candidate).unwrap();
    assert!(
        !report.ok && report.violations.iter().any(|m| m.contains("footprint")),
        "{report:?}"
    );
    axiom_candidate.retain(|d| leanker::syntax::format_name(&env.names, d.info.name) != "Helper");
    let report =
        audit_strict_olean_equivalence(&mut env, &[OBJECT.into()], &[], &axiom_candidate).unwrap();
    assert!(
        !report.ok && report.violations.iter().any(|m| m.contains("footprint")),
        "{report:?}"
    );
}
