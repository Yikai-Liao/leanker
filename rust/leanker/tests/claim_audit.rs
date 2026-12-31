// SPDX-License-Identifier: BSD-2-Clause
//! Exercise the public audit boundary using complete, kernel-checked exports.

use leanker::{CheckOptions, ClaimSet, ImporterSession, check_ndjson, pack_ndjson_to_leanker};
use std::process::Command;

const SPEC: &[u8] = include_bytes!("../../../proofs/prop_id.claim.ndjson");
const SAMPLE: &[u8] = include_bytes!("../../../proofs/prop_id.leanker");
// Types 4 and 7 are ∀ P, P → P and ∀ Q : Prop, ∀ P, P → P.
// Values 6 and 8 prove the respective types.
const TERMS: &str = r#"{"in":1,"str":{"pre":0,"str":"Helper"}}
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
fn policy() -> CheckOptions {
    CheckOptions {
        jobs: 2,
        required_constants: vec!["PropId".into()],
        allowed_axioms: None,
        ..CheckOptions::default()
    }
}

#[test]
fn audit_accepts_a_new_proof_but_rejects_a_new_statement_or_kind() {
    let opts = policy();
    let claims = ClaimSet::from_bytes(SPEC, &opts).unwrap();
    let swapped = format!(r#"{TERMS}{{"thm":{{"name":2,"type":7,"value":8}}}}"#);
    let definition = format!(r#"{TERMS}{{"def":{{"name":2,"type":4,"value":6,"safety":"safe"}}}}"#);
    for candidate in [&swapped, &definition] {
        check_ndjson(candidate.as_bytes(), &opts).unwrap();
        claims.check_bytes(candidate.as_bytes()).unwrap_err();
    }
    // Neither a previous success nor the reference axiom supplies a proof.
    claims.check_bytes(SAMPLE).unwrap();
    claims.check_bytes(SPEC).unwrap_err();
    claims.check_bytes(b"").unwrap_err();
    let alternate = format!(
        r#"{TERMS}{{"thm":{{"name":1,"type":4,"value":6}}}}
{{"ie":9,"const":{{"name":1,"us":[]}}}}
{{"thm":{{"name":2,"type":4,"value":9}}}}"#
    );
    let packed = pack_ndjson_to_leanker(alternate.as_bytes(), &opts).unwrap();
    claims.check_bytes(&packed).unwrap();
}

#[test]
fn unchanged_surface_proposition_cannot_hide_a_changed_definition() {
    let candidate = |body, proof| {
        format!(
            r#"{TERMS}{{"def":{{"name":1,"type":0,"value":{body},"hints":"abbrev","safety":"safe"}}}}
{{"ie":9,"const":{{"name":1,"us":[]}}}}
{{"thm":{{"name":2,"type":9,"value":{proof}}}}}"#
        )
    };
    let opts = policy();
    let original = candidate(4, 6);
    let changed = candidate(7, 8);
    let claims = ClaimSet::from_bytes(original.as_bytes(), &opts).unwrap();
    claims.check_bytes(original.as_bytes()).unwrap();
    check_ndjson(changed.as_bytes(), &opts).unwrap();
    claims.check_bytes(changed.as_bytes()).unwrap_err();
}

#[test]
fn proof_only_axioms_need_explicit_approval_and_the_pinned_type() {
    let proof = format!(
        r#"{TERMS}{{"axiom":{{"name":1,"type":4}}}}
{{"ie":9,"const":{{"name":1,"us":[]}}}}
{{"thm":{{"name":2,"type":4,"value":9}}}}"#
    );
    let mut opts = policy();
    check_ndjson(proof.as_bytes(), &opts).unwrap();
    ClaimSet::from_bytes(SPEC, &opts)
        .unwrap()
        .check_bytes(proof.as_bytes())
        .unwrap_err();
    opts.allowed_axioms = Some(vec!["Helper".into()]);
    let reference = |ty| {
        format!(
            r#"{TERMS}{{"axiom":{{"name":1,"type":{ty}}}}}
{{"axiom":{{"name":2,"type":4}}}}"#
        )
    };
    for spec in [SPEC, reference(7).as_bytes()] {
        ClaimSet::from_bytes(spec, &opts)
            .unwrap()
            .check_bytes(proof.as_bytes())
            .unwrap_err();
    }
    ClaimSet::from_bytes(reference(4).as_bytes(), &opts)
        .unwrap()
        .check_bytes(proof.as_bytes())
        .unwrap();
}

#[test]
fn policy_names_do_not_collapse_distinct_lean_names() {
    let opts = CheckOptions {
        allowed_axioms: Some(vec!["Math.1".into()]),
        ..CheckOptions::default()
    };
    let axiom = |name| {
        format!(
            r#"{{"in":1,"str":{{"pre":0,"str":"Math"}}}}
{{"in":2,"str":{{"pre":1,"str":"1"}}}}
{{"in":3,"num":{{"pre":1,"i":1}}}}
{{"in":4,"str":{{"pre":0,"str":"Math.1"}}}}
{{"ie":0,"sort":0}}
{{"axiom":{{"name":{name},"type":0}}}}"#
        )
    };
    check_ndjson(axiom(2).as_bytes(), &opts).unwrap();
    for name in [3, 4] {
        check_ndjson(axiom(name).as_bytes(), &opts).unwrap_err();
    }
}

#[test]
fn challenge_audit_pins_exact_policy_name_and_ignores_numeric_sibling() {
    use leanker::io::cone::load_ndjson_cone;
    use leanker::io::equiv::{ComparatorConfig, audit_against_challenge_ndjson};
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("claim-policy-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let write = |name: &str, body: String| {
        let p = dir.join(name);
        std::fs::write(&p, body).unwrap();
        p
    };
    let ab_names = r#"{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":1,"str":"B"}}
{"in":3,"str":{"pre":0,"str":"A.B"}}
{"in":4,"str":{"pre":0,"str":"PropId"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"name":0,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"forallE":{"name":0,"type":0,"body":3,"binderInfo":"default"}}
"#;
    let oracle_ab = write(
        "oracle_ab.ndjson",
        format!(
            r#"{ab_names}{{"axiom":{{"name":2,"type":0}}}}
{{"axiom":{{"name":4,"type":4}}}}"#
        ),
    );
    let spoof_ab = write(
        "spoof_ab.ndjson",
        format!(
            r#"{ab_names}{{"axiom":{{"name":2,"type":0}}}}
{{"axiom":{{"name":3,"type":4}}}}
{{"ie":5,"const":{{"name":3,"us":[]}}}}
{{"thm":{{"name":4,"type":4,"value":5}}}}"#
        ),
    );
    let cfg_ab = ComparatorConfig {
        theorem_names: vec!["PropId".into()],
        permitted_axioms: vec!["A.B".into()],
        ..Default::default()
    };
    let mut loaded_spoof = load_ndjson_cone(&spoof_ab, &[], None, false).unwrap();
    let rep = audit_against_challenge_ndjson(&oracle_ab, &mut loaded_spoof, &cfg_ab).unwrap();
    assert!(
        !rep.ok
            && rep
                .violations
                .iter()
                .any(|v| v.contains("unpermitted axiom")),
        "{rep:?}"
    );

    let math_doc = r#"{"in":1,"str":{"pre":0,"str":"Math"}}
{"in":2,"str":{"pre":1,"str":"1"}}
{"in":3,"num":{"pre":1,"i":1}}
{"in":4,"str":{"pre":0,"str":"PropId"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"name":0,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"forallE":{"name":0,"type":0,"body":3,"binderInfo":"default"}}
{"axiom":{"name":2,"type":4}}
{"ie":5,"const":{"name":2,"us":[]}}
"#;
    let oracle_m = write(
        "oracle_math.ndjson",
        format!(r#"{math_doc}{{"axiom":{{"name":4,"type":4}}}}"#),
    );
    let cand_m = write(
        "cand_math.ndjson",
        format!(r#"{math_doc}{{"thm":{{"name":4,"type":4,"value":5}}}}"#),
    );
    let cfg_m = ComparatorConfig {
        theorem_names: vec!["PropId".into()],
        permitted_axioms: vec!["Math.1".into()],
        ..Default::default()
    };
    let mut loaded_m = load_ndjson_cone(&cand_m, &[], None, false).unwrap();
    let rep_m = audit_against_challenge_ndjson(&oracle_m, &mut loaded_m, &cfg_m).unwrap();
    assert!(rep_m.ok, "{rep_m:?}");
    assert_eq!(rep_m.axiom_footprints["PropId"], ["Math.1"]);

    let sibling_cone = write(
        "sibling_cone.ndjson",
        r#"{"in":1,"str":{"pre":0,"str":"Math"}}
{"in":2,"str":{"pre":1,"str":"1"}}
{"in":3,"num":{"pre":1,"i":1}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"name":0,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"forallE":{"name":0,"type":0,"body":3,"binderInfo":"default"}}
{"ie":5,"lam":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"ie":6,"lam":{"name":0,"type":0,"body":5,"binderInfo":"default"}}
{"thm":{"name":2,"type":4,"value":6}}
{"ie":7,"const":{"name":2,"us":[]}}
{"thm":{"name":3,"type":4,"value":7}}
"#
        .into(),
    );
    let sliced = load_ndjson_cone(&sibling_cone, &["Math.1".into()], Some(&[]), false).unwrap();
    let policy_cone =
        load_ndjson_cone(&sibling_cone, &[], Some(&["Math.1".into()]), false).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(sliced.extracted.len(), 1);
    assert_eq!(sliced.env.len(), 1);
    assert!(policy_cone.extracted.is_empty());
    assert_eq!(policy_cone.env.len(), 1);
}

#[test]
fn transient_axiom_checks_preserve_new_nodes_above_a_sealed_base() {
    let opts = CheckOptions::default();
    let mut session =
        ImporterSession::from_base(br#"{"in":1,"str":{"pre":0,"str":"P"}}"#, &opts).unwrap();
    let assumptions = br#"{"ie":0,"sort":0}
{"axiom":{"name":1,"type":0}}
{"ie":1,"const":{"name":1,"us":[]}}
{"in":2,"str":{"pre":0,"str":"h"}}
{"axiom":{"name":2,"type":1}}"#;
    session.ingest_ndjson(assumptions, &opts).unwrap();
    let proof = br#"{"in":3,"str":{"pre":0,"str":"byAssumption"}}
{"ie":2,"const":{"name":2,"us":[]}}
{"thm":{"name":3,"type":1,"value":2}}"#;
    session.ingest_ndjson(proof, &opts).unwrap();
}

#[test]
fn cli_audit_never_falls_back_to_a_name_check() {
    let audit = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_leanker"))
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs"))
            .args(["audit", "--json", "--require", "PropId"])
            .args(args)
            .arg("prop_id.leanker")
            .output()
            .unwrap()
    };
    assert_eq!(audit(&[]).status.code(), Some(2));
    let valid = audit(&["--against", "prop_id.claim.ndjson"]);
    assert!(valid.status.success());
    assert!(
        String::from_utf8(valid.stdout)
            .unwrap()
            .contains(r#""mode":"audit""#)
    );
    assert_eq!(
        audit(&["--against", "absent.ndjson"]).status.code(),
        Some(1)
    );
}

#[test]
fn universe_binders_compare_by_position_and_keep_their_arity() {
    let polymorphic = |param, level| {
        format!(
            r#"{TERMS}{{"in":3,"str":{{"pre":0,"str":"{param}"}}}}
{{"il":1,"param":3}}
{{"il":2,"succ":1}}
{{"ie":9,"sort":{level}}}
{{"ie":10,"forallE":{{"type":9,"body":4,"name":0,"binderInfo":"implicit"}}}}
{{"ie":11,"lam":{{"type":9,"body":6,"name":0,"binderInfo":"implicit"}}}}
{{"thm":{{"name":2,"levelParams":[3],"type":10,"value":11}}}}"#
        )
    };
    let claims = ClaimSet::from_bytes(polymorphic("u", 1).as_bytes(), &policy()).unwrap();
    claims.check_bytes(polymorphic("v", 1).as_bytes()).unwrap();
    let wrong = polymorphic("v", 2);
    check_ndjson(wrong.as_bytes(), &policy()).unwrap();
    claims.check_bytes(wrong.as_bytes()).unwrap_err();
    claims.check_bytes(SAMPLE).unwrap_err();
}

#[test]
fn packed_directory_must_locate_the_checked_records() {
    use flexser::ColumnFrameWriter;
    let mut frame = ColumnFrameWriter::new();
    frame.add_bytes_section(1, 1, SPEC.to_vec());
    // The declared first record begins inside its JSON object.
    frame.add_u32_column(2, &[1, SPEC.len() as u32]);
    let invalid = frame.finish(leanker::LEANKER_MAGIC, 1);
    assert!(ClaimSet::from_bytes(&invalid, &policy()).is_err());
}
