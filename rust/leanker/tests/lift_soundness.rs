// SPDX-License-Identifier: BSD-2-Clause

//! Soundness regressions for kernel verification in the NDJSON foundation loader.

use std::fs;
use std::path::PathBuf;

use leanker::io::lift::load_ndjson_foundation_and_extract;

fn write_fixture(name: &str, ndjson: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "leanker-lift-soundness-{}-{}.ndjson",
        std::process::id(),
        name
    ));
    fs::write(&path, ndjson).expect("write NDJSON fixture");
    path
}

#[test]
fn rejects_ill_typed_zero_axiom_foundation_theorem() {
    let ndjson = r#"{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"FakeFalse"}}
{"in":3,"str":{"pre":0,"str":"h"}}
{"ie":0,"sort":0}
{"ie":2,"bvar":0}
{"ie":1,"forallE":{"name":1,"binderInfo":"default","type":0,"body":2}}
{"ie":3,"bvar":0}
{"ie":4,"bvar":0}
{"ie":5,"lam":{"name":3,"binderInfo":"default","type":3,"body":4}}
{"ie":6,"lam":{"name":1,"binderInfo":"default","type":0,"body":5}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"thm":{"name":2,"levelParams":[],"type":1,"value":6}}
"#;
    let path = write_fixture("fake", ndjson);
    let res = load_ndjson_foundation_and_extract(&path, &[]);
    let _ = fs::remove_file(path);
    let err = match res {
        Ok(_) => panic!("ill-typed theorem was accepted"),
        Err(err) => err,
    };
    let message = err.to_string();
    assert!(
        message.contains("type") || message.contains("Type"),
        "unexpected non-kernel error: {message}"
    );
}

#[test]
fn accepts_valid_foundation_theorem_and_axiom() {
    let ndjson = r#"{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"id_p"}}
{"in":3,"str":{"pre":0,"str":"h"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":4,"bvar":0}
{"ie":2,"forallE":{"name":3,"binderInfo":"default","type":1,"body":1}}
{"ie":3,"lam":{"name":3,"binderInfo":"default","type":1,"body":4}}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"thm":{"name":2,"levelParams":[],"type":2,"value":3}}
"#;
    let path = write_fixture("valid", ndjson);
    let res = load_ndjson_foundation_and_extract(&path, &[]);
    let _ = fs::remove_file(path);
    assert!(
        res.is_ok(),
        "valid foundation rejected: {:?}",
        res.as_ref().err().map(ToString::to_string)
    );
}
