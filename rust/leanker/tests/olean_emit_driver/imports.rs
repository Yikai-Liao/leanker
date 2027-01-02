// SPDX-License-Identifier: BSD-2-Clause

//! Import resolution and visibility on .olean export and replay.

use super::{
    CheckedModule, OleanEmitOptions, Path, Scratch, alias, export, first_import_flags,
    lookup_dotted_name, policy, run_json_cmd, success, theorem, write_olean_path,
};
use leanker::check_olean_paths;
use std::process::Command;

#[test]
fn full_import_graph_is_verified_and_protected() {
    let scratch = Scratch::new();
    let init = scratch.write(
        "Init.ndjson",
        format!(
            r#"{}
{{"in":2,"str":{{"pre":0,"str":"UnusedAx"}}}}
{{"axiom":{{"name":2,"type":4}}}}"#,
            theorem("InitId")
        ),
    );
    let init_out = scratch.path("Init.olean");
    success(&export(&init, &init_out, ""));
    let base = scratch.write("Base.ndjson", theorem("BaseId"));
    let base_out = scratch.path("Base.olean");
    success(&export(&base, &base_out, r#","imports":["Init"]"#));
    let source = scratch.write("Derived.ndjson", alias("DerivedId", "InitId"));
    let out = scratch.path("Derived.olean");
    let deny = r#","imports":["Base"],"allowed_axioms":[]"#;
    let allow = r#","imports":["Base"],"allowed_axioms":["UnusedAx"],"require":["DerivedId"]"#;
    let result = run_json_cmd(&export(&source, &out, deny));
    assert!(
        result.contains("policy_violation") && result.contains("UnusedAx"),
        "{result}"
    );
    assert!(!out.exists());
    success(&export(&source, &out, allow));
    let opts = policy(&["DerivedId"], &["UnusedAx"]);
    check_olean_paths(std::slice::from_ref(&out), &[], &opts).unwrap();
    let roots = std::slice::from_ref(&scratch.0);
    let imports = ["Base".to_owned()];
    assert!(CheckedModule::from_verified_imports(&imports, roots, &policy(&[], &[])).is_err());
    let verified = policy(&["InitId"], &["UnusedAx"]);
    let mut module = CheckedModule::from_verified_imports(&imports, roots, &verified).unwrap();
    let env = module.environment();
    let init_id = lookup_dotted_name(&env.names, "InitId").unwrap();
    let ty = env.get(init_id).unwrap().ty;
    let mut syntax = module.syntax_mut();
    let id = syntax.intern_dotted_name("FromRust");
    let proof = syntax.mk_const(init_id, &[]);
    module.admit_theorem(id, vec![], ty, proof).unwrap();
    let rust = scratch.path("FromRust.olean");
    write_olean_path(&rust, &module, &OleanEmitOptions::default()).unwrap();
    check_olean_paths(&[rust], roots, &policy(&["FromRust"], &["UnusedAx"])).unwrap();
    for dest in [&init_out, &base_out, &out] {
        let before = std::fs::read(dest).unwrap();
        let result = run_json_cmd(&export(&out, dest, ""));
        assert!(result.contains("unsupported_format"), "{result}");
        assert_eq!(std::fs::read(dest).unwrap(), before);
    }
    for dest in [&init_out, &base_out] {
        assert!(write_olean_path(dest, &module, &OleanEmitOptions::default()).is_err());
        assert!(run_json_cmd(&export(&source, dest, allow)).contains("unsupported_format"));
    }
    for bad in [
        "../Base", ".Base", "Base.", "Base..X", "/Base", "A\\B", "C:Base", "",
    ] {
        assert!(CheckedModule::from_verified_imports(&[bad.to_owned()], roots, &verified).is_err());
    }
    let duplicate = run_json_cmd(&export(&source, &out, r#","imports":["Base","Base"]"#));
    assert!(duplicate.contains("duplicate import"), "{duplicate}");
    assert!(
        CheckedModule::from_artifact_path(&out.with_extension("olean.private"), roots, &opts)
            .is_err()
    );
}

#[test]
fn default_imports_expose_public_providers_only() {
    let scratch = Scratch::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/olean/cone");
    let out = scratch.write("Alias.olean", "original");
    let source = scratch.write("Alias.ndjson", alias("Alias", "HiddenId"));
    let imports = |name: &str| format!(r#","imports":["{name}"],"olean_roots":[{root:?}]"#);
    let result = run_json_cmd(&export(&source, &out, &imports("ConeProvider")));
    assert!(result.contains("HiddenId"), "{result}");
    assert_eq!(std::fs::read(&out).unwrap(), b"original");

    let source = scratch.write("Alias.ndjson", alias("Alias", "PublicId"));
    success(&export(&source, &out, &imports("ConeMiddle")));
    check_olean_paths(&[out], &[root], &policy(&[], &[])).unwrap();
}

fn cli(cmd: &str, root: &Path, require: &str, paths: &[&Path], missing: Option<&str>) {
    let output = Command::new(env!("CARGO_BIN_EXE_lk"))
        .args([cmd, "--require", require, "--olean-root"])
        .arg(root)
        .args(paths)
        .output()
        .unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    if let Some(name) = missing {
        assert_eq!(output.status.code(), Some(1), "{stdout}");
        assert!(
            stdout.contains(&format!("missing required {name}")),
            "{stdout}"
        );
    } else {
        assert!(output.status.success(), "{stdout}");
    }
}

fn alias_and_own_id(target: &str) -> String {
    format!(
        r#"{}
{{"in":3,"str":{{"pre":0,"str":"OwnId"}}}}
{{"thm":{{"name":3,"type":4,"value":6}}}}"#,
        alias("Alias", target)
    )
}

#[test]
fn replay_expands_imports_for_every_checked_root_proof() {
    let scratch = Scratch::new();
    let base = scratch.write("Base.ndjson", theorem("BaseId"));
    success(&export(&base, &scratch.path("Base.olean"), ""));
    let source = scratch.write("Alias.ndjson", alias_and_own_id("BaseId"));
    let out = scratch.path("Alias.olean");
    success(&export(
        &source,
        &out,
        r#","imports":["Base"],"require":["OwnId"]"#,
    ));
    let report =
        check_olean_paths(std::slice::from_ref(&out), &[], &policy(&["OwnId"], &[])).unwrap();
    assert_eq!(report.declarations, 3);
    cli("check", &scratch.0, "OwnId", &[&out], None);
}

#[test]
fn public_proof_must_resolve_its_own_private_dependencies() {
    let scratch = Scratch::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/olean/cone");
    for suffix in ["", ".server", ".private"] {
        let name = format!("ConeProvider.olean{suffix}");
        std::fs::copy(root.join(&name), scratch.path(&name)).unwrap();
    }
    let mut middle = std::fs::read(root.join("ConeMiddle.olean")).unwrap();
    let flags = first_import_flags(&middle);
    assert_eq!(&middle[flags..flags + 3], &[1, 0, 0]);
    middle[flags..flags + 3].copy_from_slice(&[0, 1, 0]);
    scratch.write("ConeMiddle.olean", middle);
    let source = scratch.write("Alias.ndjson", alias_and_own_id("PublicId"));
    let out = scratch.write("Alias.olean", "original");
    // Requiring OwnId must not skip replaying the unrelated Alias proof.
    for extra in [
        r#","imports":["ConeMiddle"]"#,
        r#","imports":["ConeMiddle"],"require":["OwnId"]"#,
    ] {
        let result = run_json_cmd(&export(&source, &out, extra));
        assert!(result.contains("HiddenId"), "{result}");
        assert_eq!(std::fs::read(&out).unwrap(), b"original");
    }
}

#[test]
fn dotted_import_cannot_resolve_to_the_new_output() {
    let scratch = Scratch::new();
    let deps = scratch.path("deps");
    let out = scratch.path("out");
    for dir in [&deps, &out] {
        std::fs::create_dir_all(dir.join("Foo")).unwrap();
    }
    let base = scratch.write("Base.ndjson", theorem("BaseId"));
    success(&export(&base, &deps.join("Foo/Base.olean"), ""));
    let source = scratch.write("Derived.ndjson", alias("DerivedId", "BaseId"));
    let imports = format!(r#","imports":["Foo.Base"],"olean_roots":[{out:?},{deps:?}]"#);
    let dest = out.join("Foo/Base.olean");
    let result = run_json_cmd(&export(&source, &dest, &imports));
    assert!(result.contains("shadow"), "{result}");
    assert!(!dest.exists());
    let derived = out.join("Foo/Derived.olean");
    success(&export(&source, &derived, &imports));
    check_olean_paths(&[derived], &[out, deps], &policy(&[], &[])).unwrap();

    // With no explicit roots, the source finds deps/Foo/Base, but replay
    // would find out/Foo/Base first through the destination's ancestors.
    let middle = scratch.path("deps/Middle.olean");
    let source = scratch.write("deps/Middle.ndjson", alias("MiddleId", "BaseId"));
    success(&export(&source, &middle, r#","imports":["Foo.Base"]"#));
    let source = scratch.write("deps/Leaf.ndjson", alias("LeafId", "MiddleId"));
    std::fs::rename(middle, scratch.path("Middle.olean")).unwrap();
    let result = run_json_cmd(&export(&source, &dest, r#","imports":["Middle"]"#));
    assert!(result.contains("shadow"), "{result}");
    assert!(!dest.exists());
}

#[test]
fn destination_cannot_shadow_direct_or_transitive_imports() {
    let scratch = Scratch::new();
    let deps = scratch.path("deps");
    std::fs::create_dir(&deps).unwrap();
    std::fs::create_dir(scratch.path("out")).unwrap();
    let init = scratch.write("deps/Init.ndjson", theorem("InitId"));
    success(&export(&init, &deps.join("Init.olean"), ""));
    let base = scratch.write("deps/Base.ndjson", alias("BaseId", "InitId"));
    success(&export(
        &base,
        &deps.join("Base.olean"),
        r#","imports":["Init"]"#,
    ));
    let source = scratch.write("Derived.ndjson", alias("DerivedId", "BaseId"));
    let imports = format!(r#","imports":["Base"],"olean_roots":[{deps:?}]"#);
    let dest = scratch.write("out/Base.olean", "original");
    let other = scratch.path("out/Init.olean");
    for path in [&dest, &other] {
        let result = run_json_cmd(&export(&source, path, &imports));
        assert!(result.contains("shadow"), "{result}");
    }
    assert_eq!(std::fs::read(dest).unwrap(), b"original");
    assert!(!other.exists());
    let out = scratch.path("out/Derived.olean");
    success(&export(&source, &out, &imports));
    check_olean_paths(&[out], &[deps], &policy(&["DerivedId"], &[])).unwrap();
}

#[test]
fn replay_rejects_a_different_import_provider() {
    let scratch = Scratch::new();
    let src = scratch.path("src");
    std::fs::create_dir(&src).unwrap();
    std::fs::create_dir(scratch.path("out")).unwrap();
    for (dir, name) in [("src", "BaseId"), ("out", "OtherId")] {
        let base = scratch.write(&format!("{dir}/Base.ndjson"), theorem(name));
        success(&export(
            &base,
            &scratch.path(&format!("{dir}/Base.olean")),
            "",
        ));
    }
    let middle = scratch.write("Middle.ndjson", alias("MiddleId", "BaseId"));
    success(&export(
        &middle,
        &scratch.path("Middle.olean"),
        &format!(r#","imports":["Base"],"olean_roots":[{src:?}]"#),
    ));
    let source = scratch.write("src/Derived.ndjson", alias("DerivedId", "BaseId"));
    let dest = scratch.path("out/Derived.olean");
    for import in ["Base", "Middle"] {
        let result = run_json_cmd(&export(
            &source,
            &dest,
            &format!(r#","imports":["{import}"]"#),
        ));
        assert!(
            result.contains("provider mismatch") && result.contains("Base"),
            "{result}"
        );
        assert!(!dest.exists());
    }
    let binary = scratch.path("src/Derived.olean");
    success(&export(&source, &binary, r#","imports":["Base"]"#));
    let result = run_json_cmd(&export(&binary, &dest, ""));
    assert!(result.contains("provider mismatch"), "{result}");
    assert!(!dest.exists());

    success(&export(
        &source,
        &dest,
        &format!(r#","imports":["Base"],"olean_roots":[{src:?}]"#),
    ));
    check_olean_paths(&[dest], &[src], &policy(&["DerivedId"], &[])).unwrap();
}

#[cfg(unix)]
#[test]
fn destination_cannot_complete_a_dangling_import_link() {
    let scratch = Scratch::new();
    std::fs::create_dir(scratch.path("src")).unwrap();
    std::fs::create_dir(scratch.path("out")).unwrap();
    let base = scratch.write("src/Base.ndjson", theorem("BaseId"));
    success(&export(&base, &scratch.path("src/Base.olean"), ""));
    let source = scratch.write("src/Derived.ndjson", alias("DerivedId", "BaseId"));
    let dest = scratch.path("out/Derived.olean");
    std::os::unix::fs::symlink(&dest, scratch.path("out/Base.olean")).unwrap();
    let imports = format!(
        r#","imports":["Base"],"olean_roots":[{:?}]"#,
        scratch.path("src")
    );
    success(&export(&source, &dest, &imports));
    std::fs::remove_file(&dest).unwrap();

    // The output's ancestor must be searched before the fallback provider.
    std::fs::rename(scratch.path("src/Base.olean"), scratch.path("Base.olean")).unwrap();
    let result = run_json_cmd(&export(&source, &dest, r#","imports":["Base"]"#));
    assert!(result.contains("unresolved import link"), "{result}");
    assert!(!dest.exists());
}

#[cfg(unix)]
#[test]
fn publication_cannot_activate_a_provider_companion() {
    use std::os::unix::fs::symlink;

    let scratch = Scratch::new();
    let base = scratch.write("Base.ndjson", theorem("BaseId"));
    success(&export(&base, &scratch.path("Base.olean"), ""));
    let middle = scratch.write("Middle.ndjson", alias("MiddleId", "BaseId"));
    success(&export(
        &middle,
        &scratch.path("Middle.olean"),
        r#","imports":["Base"]"#,
    ));
    let dest = scratch.path("Derived.olean");
    symlink("Derived.olean", scratch.path("target")).unwrap();
    symlink("target", scratch.path("Base.olean.server")).unwrap();
    scratch.write("Base.olean.private", "malformed");
    for (module, id) in [("Base", "BaseId"), ("Middle", "MiddleId")] {
        let source = scratch.write("Derived.ndjson", alias("DerivedId", id));
        let imports = format!(r#","imports":["{module}"]"#);
        let result = run_json_cmd(&export(&source, &dest, &imports));
        assert!(!dest.exists(), "{result}");
        assert!(result.contains("Base.olean.server"), "{result}");

        let neighbor = scratch.path("Neighbor.olean");
        success(&export(&source, &neighbor, &imports));
        check_olean_paths(&[neighbor], &[], &policy(&["DerivedId"], &[])).unwrap();
    }
}

#[cfg(unix)]
#[test]
fn publication_protects_private_links_to_output_bundle_paths() {
    let scratch = Scratch::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/olean/cone");
    for suffix in ["", ".server"] {
        let name = format!("ConeProvider.olean{suffix}");
        std::fs::copy(root.join(&name), scratch.path(&name)).unwrap();
    }
    let source = scratch.write("Own.ndjson", theorem("OwnId"));
    let dest = scratch.path("Own.olean");
    let private = scratch.path("ConeProvider.olean.private");
    for suffix in ["", ".server", ".private"] {
        std::os::unix::fs::symlink(scratch.path(&format!("Own.olean{suffix}")), &private).unwrap();
        let result = run_json_cmd(&export(&source, &dest, r#","imports":["ConeProvider"]"#));
        assert!(!dest.exists(), "{result}");
        assert!(result.contains("ConeProvider.olean.private"), "{result}");
        std::fs::remove_file(&private).unwrap();
    }
}

#[test]
fn full_graph_checks_do_not_expose_private_proofs_as_requirements() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/olean/cone");
    let empty = root.join("ConeRoot.olean");
    cli("check", &root, "PublicId", &[&empty], None);
    cli("check", &root, "HiddenId", &[&empty], Some("HiddenId"));
    let private = root.join("ConeProvider.olean.private");
    cli("verify", &root, "HiddenId", &[&private], None);
    cli("check", &root, "HiddenId", &[&private], None);

    let opened = success(r#"{"cmd":"session_open"}"#);
    let id = opened
        .split_once("\"session_id\":")
        .unwrap()
        .1
        .trim_end_matches('}');
    let middle = root.join("ConeMiddle.olean");
    let verify = |name: &str| {
        format!(
            r#"{{"cmd":"verify","session_id":{id},"sources":[{middle:?}],"require":["{name}"]}}"#
        )
    };
    success(&verify("PublicId"));
    let result = run_json_cmd(&verify("HiddenId"));
    let priv_ok = run_json_cmd(&format!(
        r#"{{"cmd":"verify","session_id":{id},"sources":[{private:?}],"require":["HiddenId"]}}"#
    ));
    success(&format!(r#"{{"cmd":"session_close","session_id":{id}}}"#));
    assert!(result.contains("missing required HiddenId"), "{result}");
    assert!(priv_ok.contains(r#""ok":true"#), "{priv_ok}");
}

#[test]
fn replay_rejects_a_private_required_theorem() {
    let scratch = Scratch::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/olean/cone");
    let source = scratch.write("Own.ndjson", theorem("OwnId"));
    let out = scratch.path("Own.olean");
    let result = Command::new(env!("CARGO_BIN_EXE_lk"))
        .args([
            "export-olean",
            "--import",
            "ConeProvider",
            "--require",
            "HiddenId",
            "--olean-root",
        ])
        .arg(&root)
        .arg("-o")
        .arg(&out)
        .arg(&source)
        .output()
        .unwrap();
    let stdout = String::from_utf8(result.stdout).unwrap();
    assert_eq!(result.status.code(), Some(1), "{stdout}");
    assert!(
        stdout.contains("HiddenId") && stdout.contains("required constant missing"),
        "{stdout}"
    );
    assert!(!out.exists());

    // An import-all edge can load the private theorem for a public proof.
    // Even then the private theorem is not a public requirement.
    let result = run_json_cmd(&export(
        &source,
        &out,
        &format!(
            r#","imports":["ConeMiddle"],"olean_roots":[{root:?}],"require":["PublicId","HiddenId"]"#
        ),
    ));
    assert!(
        result.contains("HiddenId") && result.contains("required constant missing"),
        "{result}"
    );
    assert!(!out.exists());

    success(&export(
        &source,
        &out,
        &format!(
            r#","imports":["ConeMiddle"],"olean_roots":[{root:?}],"require":["PublicId","OwnId"]"#
        ),
    ));
    check_olean_paths(
        std::slice::from_ref(&out),
        std::slice::from_ref(&root),
        &policy(&["PublicId", "OwnId"], &[]),
    )
    .unwrap();
    let other = scratch.write("Other.ndjson", theorem("OtherId"));
    let second = scratch.path("Other.olean");
    success(&export(&other, &second, ""));
    for cmd in ["check", "verify"] {
        cli(cmd, &root, "PublicId,OwnId", &[&out], None);
        cli(cmd, &root, "PublicId,OtherId", &[&out, &second], None);
        cli(cmd, &root, "OtherId,PublicId", &[&other, &out], None);
        for name in ["MissingId", "HiddenId"] {
            cli(
                cmd,
                &root,
                &format!("PublicId,{name}"),
                &[&out, &second],
                Some(name),
            );
        }
    }
}
