// SPDX-License-Identifier: BSD-2-Clause

//! Regression tests for overlapping import roots, non-directory search roots, and case collisions.

use super::*;
use leanker::check_olean_paths;

#[test]
fn overlapping_roots_two_import_names_for_one_file() {
    let scratch = Scratch::new();
    let deps = scratch.path("deps");
    let pkg = deps.join("Pkg");
    std::fs::create_dir_all(&pkg).unwrap();
    let base_src = scratch.write("Base.ndjson", theorem("BaseId"));
    success(&export(&base_src, &pkg.join("Base.olean"), ""));

    let root_src = scratch.write("Own.ndjson", alias("OwnId", "BaseId"));
    let root_out = scratch.path("Own.olean");
    let roots_json = format!(r#","olean_roots":[{deps:?},{pkg:?}]"#);
    success(&export(
        &root_src,
        &root_out,
        &format!(r#","imports":["Pkg.Base","Base"]{roots_json},"require":["OwnId"]"#),
    ));

    // Sessionless verify and check succeed.
    for cmd in ["check", "verify"] {
        let res = run_json_cmd(&format!(
            r#"{{"cmd":"{cmd}","sources":[{root_out:?}],"olean_roots":[{deps:?},{pkg:?}],"require":["OwnId"]}}"#
        ));
        assert!(res.contains(r#""ok":true"#), "{cmd}: {res}");
    }

    // Session verify with overlapping roots also succeeds (no missing_import: Base).
    let opened = success(r#"{"cmd":"session_open"}"#);
    let id = opened
        .split_once(r#""session_id":"#)
        .unwrap()
        .1
        .trim_end_matches('}');
    let ok = run_json_cmd(&format!(
        r#"{{"cmd":"verify","session_id":{id},"sources":[{root_out:?}],"olean_roots":[{deps:?},{pkg:?}],"require":["OwnId"]}}"#
    ));
    assert!(ok.contains(r#""ok":true"#), "session verify: {ok}");

    // A genuinely absent import still fails under session verify.
    let missing = run_json_cmd(&format!(
        r#"{{"cmd":"verify","session_id":{id},"sources":[{root_out:?}],"olean_roots":[{deps:?}],"require":["OwnId"]}}"#
    ));
    success(&format!(r#"{{"cmd":"session_close","session_id":{id}}}"#));
    assert!(
        missing.contains("Base"),
        "expected missing import: {missing}"
    );
}

#[cfg(unix)]
#[test]
fn regular_file_in_earlier_root_does_not_block_dotted_import() {
    use std::os::unix::fs::symlink;

    let scratch = Scratch::new();
    let out = scratch.path("out");
    let deps_foo = scratch.path("deps/Foo");
    std::fs::create_dir_all(&out).unwrap();
    std::fs::create_dir_all(&deps_foo).unwrap();
    let base_src = scratch.write("Base.ndjson", theorem("BaseId"));
    success(&export(&base_src, &deps_foo.join("Base.olean"), ""));

    // Regular file at out/Foo makes out/Foo/Base.olean return NotADirectory.
    std::fs::write(out.join("Foo"), b"not a directory").unwrap();

    let derived_src = scratch.write("Derived.ndjson", alias("DerivedId", "BaseId"));
    let derived_out = out.join("Derived.olean");
    let deps = scratch.path("deps");
    let extras = format!(r#","imports":["Foo.Base"],"olean_roots":[{out:?},{deps:?}]"#);
    success(&export(&derived_src, &derived_out, &extras));
    check_olean_paths(
        std::slice::from_ref(&derived_out),
        &[out.clone(), deps.clone()],
        &policy(&["DerivedId"], &[]),
    )
    .unwrap();

    // An earlier symlink resolving to the planned output still blocks publication.
    std::fs::remove_file(out.join("Foo")).unwrap();
    std::fs::create_dir_all(out.join("Foo")).unwrap();
    let blocked = out.join("Blocked.olean");
    symlink(&blocked, out.join("Foo/Base.olean")).unwrap();
    let err = run_json_cmd(&export(&derived_src, &blocked, &extras));
    assert!(!blocked.exists(), "{err}");
    assert!(err.contains("output bundle"), "{err}");
}

#[test]
fn case_only_filename_collision_blocks_self_import() {
    let scratch = Scratch::new();
    let out = scratch.path("out");
    let deps = scratch.path("deps");
    std::fs::create_dir_all(&out).unwrap();
    std::fs::create_dir_all(&deps).unwrap();
    let base_src = scratch.write("Base.ndjson", theorem("BaseId"));
    success(&export(&base_src, &deps.join("Base.olean"), ""));

    let src = scratch.write("Derived.ndjson", alias("DerivedId", "BaseId"));
    let extras = format!(r#","imports":["Base"],"olean_roots":[{out:?},{deps:?}]"#);

    let colliding = out.join("base.olean");
    let err = run_json_cmd(&export(&src, &colliding, &extras));
    assert!(!colliding.exists(), "{err}");
    assert!(err.contains("shadow imported module Base"), "{err}");

    let distinct = out.join("Derived.olean");
    success(&export(&src, &distinct, &extras));
    check_olean_paths(
        std::slice::from_ref(&distinct),
        &[out, deps],
        &policy(&["DerivedId"], &[]),
    )
    .unwrap();
}
