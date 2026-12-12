// SPDX-License-Identifier: BSD-2-Clause
//! Integration conformance test target.

use std::fs;
use std::path::PathBuf;

use leanker::{
    CheckOptions, check_bytes_auto, check_leanker_frame, check_ndjson, pack_ndjson_to_leanker,
};

const MINIMAL_GOOD: &[u8] = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"u"}}
{"il":1,"param":1}
{"ie":0,"sort":1}
{"in":2,"str":{"pre":0,"str":"idType"}}
{"in":3,"str":{"pre":0,"str":"a"}}
{"bvar":0,"ie":1}
{"il":2,"succ":1}
{"ie":4,"sort":2}
{"ie":3,"lam":{"binderInfo":"default","body":1,"name":3,"type":4}}
{"forallE":{"binderInfo":"default","body":4,"name":3,"type":4},"ie":5}
{"def":{"all":[2],"hints":"abbrev","levelParams":[1],"name":2,"safety":"safe","type":5,"value":3}}
"#;

#[test]
fn pack_and_verify_roundtrip_and_policy_gates() {
    let mut opts = CheckOptions {
        jobs: 2,
        allowed_axioms: Some(Vec::new()),
        required_constants: vec!["idType".to_owned()],
    };
    let rep = check_ndjson(MINIMAL_GOOD, &opts).expect("valid minimal export");
    assert_eq!(rep.constants, 1);
    assert!(rep.axioms.is_empty());

    let packed = pack_ndjson_to_leanker(MINIMAL_GOOD, &opts).expect("pack .leanker");
    let rep2 = check_leanker_frame(&packed, &opts).expect("verify .leanker");
    assert_eq!(rep2.constants, 1);
    let rep3 = check_bytes_auto(&packed, &opts).expect("auto-detect .leanker");
    assert_eq!(rep3.declarations, 1);

    opts.required_constants
        .push("NonExistentTheorem".to_owned());
    assert!(check_leanker_frame(&packed, &opts).is_err());
}

#[test]
#[ignore = "requires LEANKER_ARENA_DIR with the external Lean test corpus"]
fn arena_smoke() {
    let arena = PathBuf::from(std::env::var_os("LEANKER_ARENA_DIR").expect("LEANKER_ARENA_DIR"));
    let opts = CheckOptions::default();
    let good = fs::read(arena.join("good/tutorial/131_quotIndReduction.ndjson")).unwrap();
    assert!(check_ndjson(&good, &opts).is_ok());
    let bad = fs::read(arena.join("bad/tutorial/100_ruleKbad.ndjson")).unwrap();
    assert!(check_ndjson(&bad, &opts).is_err());
}

const BASE: &[u8] = br#"{"in":1,"str":{"pre":0,"str":"First"}}
{"in":2,"str":{"pre":0,"str":"Second"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"name":0,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"forallE":{"name":0,"type":0,"body":3,"binderInfo":"default"}}
{"ie":5,"lam":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"ie":6,"lam":{"name":0,"type":0,"body":5,"binderInfo":"default"}}
"#;

const FIRST: &[u8] = br#"{"thm":{"name":1,"levelParams":[],"type":4,"value":6}}"#;
const INVALID: &[u8] = br#"{"thm":{"name":1,"levelParams":[],"type":4,"value":0}}"#;
const SECOND: &[u8] = br#"{"ie":7,"const":{"name":1,"us":[]}}
{"thm":{"name":2,"levelParams":[],"type":4,"value":7}}"#;

#[test]
fn a_rejected_body_cannot_supply_a_later_proof() {
    use leanker::ImporterSession;

    let opts = CheckOptions {
        jobs: 1,
        allowed_axioms: Some(vec![]),
        required_constants: vec![],
    };
    let packed = pack_ndjson_to_leanker(BASE, &opts).unwrap();
    for base in [BASE, packed.as_slice()] {
        let mut session = ImporterSession::from_base(base, &opts).unwrap();
        session.ingest_ndjson(INVALID, &opts).unwrap_err();
        assert!(session.env.is_empty());
        session.ingest_ndjson(SECOND, &opts).unwrap_err();

        let mut clean = ImporterSession::from_base(base, &opts).unwrap();
        clean.ingest_ndjson(FIRST, &opts).unwrap();
        clean.ingest_ndjson(SECOND, &opts).unwrap();
    }
}

#[test]
fn serial_and_parallel_checks_agree_on_dependent_bodies() {
    let accepted = [BASE, FIRST, b"\n", SECOND].concat();
    let rejected = [BASE, INVALID, b"\n", SECOND].concat();
    for jobs in [1, 2] {
        let opts = CheckOptions {
            jobs,
            allowed_axioms: Some(vec![]),
            required_constants: vec!["Second".to_owned()],
        };
        check_ndjson(&accepted, &opts).unwrap();
        check_ndjson(&rejected, &opts).unwrap_err();
    }
}

#[test]
fn causal_cone_prunes_unrelated_oneshot_bodies_while_enforcing_axioms_and_sessions() {
    use leanker::{ImporterSession, check_ndjson_reader};

    let unrelated_bad_and_valid_second = [
        BASE,
        br#"{"in":3,"str":{"pre":0,"str":"Unrelated"}}"#,
        b"\n",
        br#"{"thm":{"name":3,"levelParams":[],"type":4,"value":0}}"#,
        b"\n",
        FIRST,
        b"\n",
        SECOND,
    ]
    .concat();

    let target_opts = CheckOptions {
        jobs: 2,
        allowed_axioms: Some(vec![]),
        required_constants: vec!["Second".to_owned()],
    };
    check_ndjson(&unrelated_bad_and_valid_second, &target_opts).unwrap();
    check_ndjson_reader(unrelated_bad_and_valid_second.as_slice(), &target_opts).unwrap();

    // Whole-export verification without `--require` must still reject `Unrelated`.
    let full_opts = CheckOptions {
        jobs: 2,
        allowed_axioms: Some(vec![]),
        required_constants: vec![],
    };
    check_ndjson(&unrelated_bad_and_valid_second, &full_opts).unwrap_err();

    // Multi-batch sessions and frame packing must still verify every declaration.
    let mut session = ImporterSession::new();
    session
        .ingest_ndjson(&unrelated_bad_and_valid_second, &target_opts)
        .unwrap_err();
    pack_ndjson_to_leanker(&unrelated_bad_and_valid_second, &target_opts).unwrap_err();

    // An unauthorized axiom anywhere in the export must still be rejected under `--require`.
    let with_sneaky_axiom = [
        BASE,
        FIRST,
        b"\n",
        SECOND,
        b"\n",
        br#"{"in":4,"str":{"pre":0,"str":"SneakyAx"}}"#,
        b"\n",
        br#"{"axiom":{"name":4,"levelParams":[],"type":0}}"#,
    ]
    .concat();
    check_ndjson(&with_sneaky_axiom, &target_opts).unwrap_err();
}
