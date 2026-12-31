// SPDX-License-Identifier: BSD-2-Clause
//! Consumer tests for binary/object admission, checked claims, and session rollback.

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use leanker::driver::run_json_cmd;
use leanker::io::cone::{AXIOM_OVERFLOW_BIT, ExtractedDecl, load_ndjson_cone};
use leanker::io::equiv::{
    ComparatorConfig, audit_against_challenge_ndjson, audit_strict_olean_equivalence,
};
use leanker::io::olean::{check_olean_paths, decode_olean_path_decls};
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
        let report = audit_against_challenge_ndjson(Path::new(CLAIM), &mut loaded, &cfg).unwrap();
        assert_eq!(report.ok, accepted, "{path}: {report:?}");
        if accepted {
            let mut untracked =
                load_ndjson_cone(Path::new(&path), &[], Some(&cfg.theorem_names), false).unwrap();
            let report =
                audit_against_challenge_ndjson(Path::new(CLAIM), &mut untracked, &cfg).unwrap();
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
        let report =
            audit_against_challenge_ndjson(Path::new(&reference), &mut loaded, &pinned).unwrap();
        assert_eq!(report.ok, accepted, "{report:?}");
    }
}

#[test]
fn cone_and_driver_check_the_proof_body_of_a_valid_proposition() {
    let bad = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/support/ill_typed.ndjson"
    );
    let error = load_ndjson_cone(Path::new(bad), &[], None, false)
        .err()
        .expect("ill-typed proof admitted");
    let mismatch = "body type does not match declared signature";
    assert!(error.to_string().contains(mismatch), "{error}");
    let verify = |path: &str| format!(r#"{{"cmd":"verify","sources":[{path:?}]}}"#);
    let result = run_json_cmd(&verify(bad));
    assert!(
        result.contains("\"error_kind\":\"proof_rejected\"") && result.contains(mismatch),
        "{result}"
    );

    // Extend the same term table with the proof's actual proposition; keep value 4.
    let good = include_str!("support/ill_typed.ndjson").replace(
        r#"{"thm":{"name":1,"type":2,"value":4}}"#,
        r#"{"ie":5,"bvar":1}
{"ie":6,"forallE":{"name":0,"type":1,"body":5,"binderInfo":"default"}}
{"ie":7,"forallE":{"name":0,"type":0,"body":6,"binderInfo":"default"}}
{"thm":{"name":1,"type":7,"value":4}}"#,
    );
    let scratch = Scratch::new();
    let good = scratch.write("well_typed.ndjson", good);
    load_ndjson_cone(Path::new(&good), &[], None, false).unwrap();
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
    // A requested companion that exists must be decoded, not just checked for existence.
    scratch.write("Proof.olean.server", b"not a Lean archive");
    reject(&verify(&server), "unsupported_format");
}

#[test]
fn cone_exact_footprints_survive_record_order_and_multiple_words() {
    let scratch = Scratch::new();
    let p = r#"{"axiom":{"name":1,"type":4}}"#;
    let p_ref = r#"{"const":{"name":1,"us":[]},"ie":9}"#;
    let names = TERMS.replace("\"Aux\"", "\"P\"");
    let mut prefix = names.clone();
    for i in 3..69 {
        writeln!(
            prefix,
            r#"{{"in":{i},"str":{{"pre":0,"str":"Unused{i}"}}}}"#
        )
        .unwrap();
        writeln!(prefix, r#"{{"axiom":{{"name":{i},"type":0}}}}"#).unwrap();
    }
    let oracle = scratch.write(
        "oracle.ndjson",
        format!("{names}{p}\n{}", r#"{"axiom":{"name":2,"type":4}}"#),
    );
    let mut cfg = ComparatorConfig {
        theorem_names: vec!["PropId".into()],
        ..Default::default()
    };
    for (first, second) in [(p_ref, p), (p, p_ref)] {
        let candidate = scratch.write(
            "ordered.ndjson",
            format!(
                r#"{prefix}{first}
{second}
{{"ie":10,"letE":{{"name":0,"type":4,"value":9,"body":1}}}}
{{"thm":{{"name":2,"type":4,"value":10}}}}"#
            ),
        );
        let mut loaded = load_ndjson_cone(Path::new(&candidate), &[], None, false).unwrap();
        assert_eq!(loaded.axiom_names.len(), 67);
        let name = leanker::syntax::lookup_dotted_name(&loaded.env.names, "PropId").unwrap();
        assert_eq!(loaded.const_axiom_masks[&name], AXIOM_OVERFLOW_BIT);
        assert_eq!(
            loaded.exact_axioms(name).unwrap().collect::<Vec<_>>(),
            ["P"]
        );
        cfg.permitted_axioms.clear();
        let report = audit_against_challenge_ndjson(Path::new(&oracle), &mut loaded, &cfg).unwrap();
        assert!(
            !report.ok
                && report
                    .violations
                    .iter()
                    .any(|v| v.contains("unpermitted axiom `P`")),
            "{report:?}"
        );
        cfg.permitted_axioms.push("P".into());
        let report = audit_against_challenge_ndjson(Path::new(&oracle), &mut loaded, &cfg).unwrap();
        assert!(report.ok, "{report:?}");
        assert_eq!(report.axiom_footprints["PropId"], ["P"]);
    }
    let forward = scratch.write(
        "forward.ndjson",
        format!(
            r#"{names}{p_ref}
{{"thm":{{"name":2,"type":4,"value":9}}}}
{p}"#
        ),
    );
    let error = load_ndjson_cone(Path::new(&forward), &[], None, false)
        .err()
        .unwrap();
    assert!(
        error.to_string().contains("unknown constant `P`"),
        "{error}"
    );
}

#[test]
fn definition_only_audits_check_kind_safety_and_exact_footprints() {
    let scratch = Scratch::new();
    let header = r#"{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":0,"str":"D"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"type":0}}
{"ie":1,"const":{"name":1,"us":[]}}
"#;
    let definition = scratch.write(
        "definition.ndjson",
        format!(r#"{header}{{"def":{{"name":2,"type":0,"value":1}}}}"#),
    );
    let axiom = scratch.write(
        "axiom.ndjson",
        format!(r#"{header}{{"axiom":{{"name":2,"type":0}}}}"#),
    );
    let partial = scratch.write(
        "partial.ndjson",
        format!(r#"{header}{{"def":{{"name":2,"type":0,"value":1,"safety":"partial"}}}}"#),
    );
    let mut cfg = ComparatorConfig {
        definition_names: vec!["D".into()],
        ..Default::default()
    };
    for path in [&axiom, &partial] {
        for (oracle, candidate) in [(path, path), (path, &definition), (&definition, path)] {
            let mut loaded = load_ndjson_cone(Path::new(candidate), &[], None, false).unwrap();
            let report =
                audit_against_challenge_ndjson(Path::new(oracle), &mut loaded, &cfg).unwrap();
            assert!(
                !report.ok
                    && report
                        .violations
                        .iter()
                        .any(|v| v.contains("safe definitions with bodies")),
                "{report:?}"
            );
        }
    }
    let mut loaded = load_ndjson_cone(Path::new(&definition), &[], None, false).unwrap();
    for allowed in [false, true] {
        if allowed {
            cfg.permitted_axioms.push("A".into());
        }
        let report =
            audit_against_challenge_ndjson(Path::new(&definition), &mut loaded, &cfg).unwrap();
        assert_eq!(report.ok, allowed, "{report:?}");
        assert_eq!(report.axiom_footprints["D"], ["A"]);
        if !allowed {
            assert!(
                report.violations[0].contains("unpermitted axiom `A`"),
                "{report:?}"
            );
        }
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
}

#[test]
fn strict_olean_audit_rejects_shared_ax_or_bodiless_theorem() {
    use leanker::{BinderInfo, ConstantInfo};
    for axiom in [true, false] {
        let mut env = Environment::new();
        let (info, proof) = decode_olean_path_decls(Path::new(OBJECT), &mut env)
            .unwrap()
            .into_iter()
            .find(|(info, _)| matches!(info.kind, DeclKind::Theorem))
            .unwrap();
        let oracle = ExtractedDecl {
            info: info.clone(),
            value: proof,
        };
        let leaf = intern_dotted_name(&mut env.names, "Leaf");
        if axiom {
            add_decl_checked(
                &mut env,
                ConstantInfo {
                    name: leaf,
                    kind: DeclKind::Axiom,
                    ..info.clone()
                },
            )
            .unwrap();
        } else {
            add_theorem_checked(
                &mut env,
                leaf,
                info.level_params.clone(),
                info.ty,
                proof.unwrap(),
            )
            .unwrap();
        }

        let vars = &mut env.exprs;
        let argument = vars.mk_bvar(0);
        let second = vars.mk_lam(0, BinderInfo::Default, info.ty, argument);
        let pair = vars.mk_lam(0, BinderInfo::Default, info.ty, second);
        let mut body = vars.mk_const(&env.levels, leaf, &[]);
        for _ in 0..30 {
            let lhs = vars.mk_app(pair, body);
            body = vars.mk_app(lhs, body);
        }
        add_theorem_checked(
            &mut env,
            info.name,
            info.level_params.clone(),
            info.ty,
            body,
        )
        .unwrap();
        let candidate = ExtractedDecl {
            info,
            value: Some(body),
        };
        let report =
            audit_strict_olean_equivalence(&mut env, &[], &[oracle], &[candidate]).unwrap();
        assert!(
            !report.ok && report.violations.iter().any(|m| m.contains("footprint")),
            "{report:?}"
        );
    }
}
