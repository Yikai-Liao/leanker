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

#[test]
fn unicode_equivalent_filename_collision_matches_volume_semantics() {
    let scratch = Scratch::new();
    let out = scratch.path("out");
    let deps = scratch.path("deps");
    std::fs::create_dir_all(&out).unwrap();
    std::fs::create_dir_all(&deps).unwrap();

    let nfc = "Café";
    let nfd = "Café";
    let base_src = scratch.write("Base.ndjson", theorem("BaseId"));
    let base_out = deps.join(format!("{nfc}.olean"));
    let base_cmd = Command::new(env!("CARGO_BIN_EXE_lk"))
        .args(["export-olean", "-o"])
        .arg(&base_out)
        .arg(&base_src)
        .output()
        .unwrap();
    assert!(
        base_cmd.status.success(),
        "{}",
        String::from_utf8_lossy(&base_cmd.stdout)
    );

    // Detect whether this volume treats NFC and NFD spellings as one entry.
    let probe = scratch.path("norm-probe");
    std::fs::create_dir_all(&probe).unwrap();
    std::fs::write(probe.join(format!("{nfd}.olean")), b"").unwrap();
    let volume_normalizes = probe.join(format!("{nfc}.olean")).exists();

    let src = scratch.write("Derived.ndjson", alias("DerivedId", "BaseId"));
    let run_export = |dest: &Path| {
        Command::new(env!("CARGO_BIN_EXE_lk"))
            .args(["export-olean", "--import", nfc, "--olean-root"])
            .arg(&out)
            .arg("--olean-root")
            .arg(&deps)
            .arg("-o")
            .arg(dest)
            .arg(&src)
            .output()
            .unwrap()
    };

    let nfd_out = out.join(format!("{nfd}.olean"));
    let res = run_export(&nfd_out);
    let stdout = String::from_utf8_lossy(&res.stdout);
    if volume_normalizes {
        assert!(!res.status.success(), "{stdout}");
        assert!(!nfd_out.exists(), "{stdout}");
        assert!(stdout.contains("shadow imported module"), "{stdout}");
    } else {
        assert!(res.status.success(), "{stdout}");
        check_olean_paths(
            std::slice::from_ref(&nfd_out),
            &[out.clone(), deps.clone()],
            &policy(&["DerivedId"], &[]),
        )
        .unwrap();
    }

    let distinct = out.join("Derived.olean");
    let ok = run_export(&distinct);
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stdout)
    );
    check_olean_paths(
        std::slice::from_ref(&distinct),
        &[out.clone(), deps],
        &policy(&["DerivedId"], &[]),
    )
    .unwrap();

    // Verify no temporary alias-probe directories remain in the output directory.
    let probes: Vec<_> = std::fs::read_dir(&out)
        .unwrap()
        .filter_map(Result::ok)
        .filter(|e| {
            e.file_name()
                .to_string_lossy()
                .starts_with(".leanker-probe-")
        })
        .collect();
    assert!(probes.is_empty(), "leftover probe dirs: {probes:?}");
}

#[cfg(target_os = "linux")]
#[test]
fn bind_mount_preserves_dependency_and_blocks_shadowing() {
    let scratch = Scratch::new();
    let imports_pkg = scratch.path("imports/Pkg");
    let nested_out = imports_pkg.join("out");
    let later_pkg = scratch.path("later/Pkg");
    let out = scratch.path("out");
    std::fs::create_dir_all(&nested_out).unwrap();
    std::fs::create_dir_all(&later_pkg).unwrap();
    std::fs::create_dir_all(&out).unwrap();

    let base_src = scratch.write("Base.ndjson", theorem("BaseId"));
    let base_in_imports = imports_pkg.join("Base.olean");
    let base_in_later = later_pkg.join("Base.olean");
    success(&export(&base_src, &base_in_imports, ""));
    success(&export(&base_src, &base_in_later, ""));
    let orig_bytes = std::fs::read(&base_in_imports).unwrap();

    let derived_src = scratch.write("Derived.ndjson", alias("DerivedId", "BaseId"));
    let lk = env!("CARGO_BIN_EXE_lk");
    let imports = scratch.path("imports");
    let later = scratch.path("later");

    // Probe whether user+mount namespaces allow an unprivileged bind mount here.
    let can_mount = Command::new("unshare")
        .args(["-rm", "true"])
        .output()
        .is_ok_and(|o| o.status.success());
    if !can_mount {
        return;
    }

    let run_in_bind = |mount_dst: &Path, script: &str| {
        Command::new("unshare")
            .args(["-rm", "sh", "-eu", "-c", script, "bind-test"])
            .arg(lk)
            .arg(&imports)
            .arg(&imports_pkg)
            .arg(&later)
            .arg(mount_dst)
            .arg(&derived_src)
            .output()
            .unwrap()
    };

    // 1) Existing single-link Base.olean exposed via bind mount must exit 1 with a
    // classified collision error and leave Base.olean byte-for-byte intact.
    let r1 = run_in_bind(
        &out,
        r#"mount --bind "$3" "$5"
rc=0
resp=$("$1" export-olean --olean-root "$2" --import Pkg.Base -o "$5/Base.olean" "$6") || rc=$?
printf '%s' "$resp"
test "$rc" -eq 1"#,
    );
    let r1_out = String::from_utf8_lossy(&r1.stdout);
    assert!(
        r1.status.success(),
        "bind overwrite check failed: stdout={r1_out} stderr={}",
        String::from_utf8_lossy(&r1.stderr)
    );
    assert!(
        r1_out.contains(r#""error_kind":"unsupported_format""#)
            && (r1_out.contains("shadow imported module Pkg.Base")
                || r1_out.contains("aliases source or imported module")),
        "unexpected overwrite refusal: {r1_out}"
    );
    assert_eq!(std::fs::read(&base_in_imports).unwrap(), orig_bytes);

    // 2) Neighboring Derived.olean in the bind mount exports and replays cleanly.
    let r2 = run_in_bind(
        &out,
        r#"mount --bind "$3" "$5"
"$1" export-olean --olean-root "$2" --import Pkg.Base -o "$5/Derived.olean" "$6"
"$1" check --olean-root "$2" --require DerivedId "$5/Derived.olean""#,
    );
    assert!(
        r2.status.success(),
        "bind neighbor failed: stdout={} stderr={}",
        String::from_utf8_lossy(&r2.stdout),
        String::from_utf8_lossy(&r2.stderr)
    );

    // 3) With Base.olean absent in the earlier root and provided by a later root,
    // both separate (/out) and nested (/imports/Pkg/out) bind mounts must exit 1
    // with a classified shadow error before creating Base.olean, while Derived.olean works.
    std::fs::remove_file(&base_in_imports).unwrap();
    let _ = std::fs::remove_file(imports_pkg.join("Derived.olean"));
    for mount_dst in [&out, &nested_out] {
        let r3 = run_in_bind(
            mount_dst,
            r#"mount --bind "$3" "$5"
rc=0
resp=$("$1" export-olean --olean-root "$2" --olean-root "$4" --import Pkg.Base -o "$5/Base.olean" "$6") || rc=$?
printf '%s' "$resp"
test "$rc" -eq 1
test ! -e "$5/Base.olean""#,
        );
        let r3_out = String::from_utf8_lossy(&r3.stdout);
        assert!(
            r3.status.success(),
            "bind shadow check ({}) failed: stdout={r3_out} stderr={}",
            mount_dst.display(),
            String::from_utf8_lossy(&r3.stderr)
        );
        assert!(
            r3_out.contains(r#""error_kind":"unsupported_format""#)
                && r3_out.contains("shadow imported module Pkg.Base"),
            "unexpected shadow refusal ({}): {r3_out}",
            mount_dst.display()
        );
        assert!(!base_in_imports.exists());

        let r4 = run_in_bind(
            mount_dst,
            r#"mount --bind "$3" "$5"
"$1" export-olean --olean-root "$2" --olean-root "$4" --import Pkg.Base -o "$5/Derived.olean" "$6"
"$1" check --olean-root "$2" --olean-root "$4" --require DerivedId "$5/Derived.olean""#,
        );
        assert!(
            r4.status.success(),
            "bind nested neighbor ({}) failed: stdout={} stderr={}",
            mount_dst.display(),
            String::from_utf8_lossy(&r4.stdout),
            String::from_utf8_lossy(&r4.stderr)
        );
        let _ = std::fs::remove_file(imports_pkg.join("Derived.olean"));
    }
}
