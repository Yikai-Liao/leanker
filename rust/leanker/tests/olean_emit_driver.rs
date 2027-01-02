// SPDX-License-Identifier: BSD-2-Clause

//! Driver and CLI contract tests for fail-closed binary `.olean` export.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use flexser::{OleanArchive, OleanConstKind};
use leanker::driver::run_json_cmd;
use leanker::io::olean::{CheckedModule, OleanEmitOptions, emit_olean_module, write_olean_path};
use leanker::syntax::{ANON_NAME, LEVEL_ZERO, lookup_dotted_name};
use leanker::{CheckOptions, ClaimSet, check_olean_bytes, pack_ndjson_to_leanker};

const TERMS: &str = r#"{"in":1,"str":{"pre":0,"str":"PropId"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"name":0,"type":1,"body":2,"binderInfo":"default"}}
{"ie":4,"forallE":{"name":0,"type":0,"body":3,"binderInfo":"default"}}
{"ie":5,"lam":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"ie":6,"lam":{"name":0,"type":0,"body":5,"binderInfo":"default"}}
"#;
const CLAIM: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../proofs/prop_id.claim.ndjson"
);

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "olean-emit-drv-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
    fn write(&self, name: &str, bytes: impl AsRef<[u8]>) -> PathBuf {
        let path = self.path(name);
        std::fs::write(&path, bytes).unwrap();
        path
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn policy(goals: &[&str], axioms: &[&str]) -> CheckOptions {
    CheckOptions {
        jobs: 1,
        required_constants: goals.iter().map(ToString::to_string).collect(),
        allowed_axioms: Some(axioms.iter().map(ToString::to_string).collect()),
        ..Default::default()
    }
}

fn success(cmd: &str) -> String {
    let result = run_json_cmd(cmd);
    assert!(result.starts_with("{\"ok\":true"), "{cmd}: {result}");
    result
}

fn export(source: &Path, output: &Path, extra: &str) -> String {
    format!(r#"{{"cmd":"export_olean","sources":[{source:?}],"output":{output:?}{extra}}}"#)
}

#[test]
fn driver_and_cli_verify_before_writing() {
    let scratch = Scratch::new();
    let opts = policy(&["PropId"], &[]);
    let good = format!(r#"{TERMS}{{"thm":{{"name":1,"type":4,"value":6}}}}"#);
    let ndjson = scratch.write("Proof.ndjson", &good);
    let packed = scratch.write(
        "Proof.leanker",
        pack_ndjson_to_leanker(good.as_bytes(), &opts).unwrap(),
    );
    let driver = scratch.path("Driver.olean");
    let cli = scratch.path("Cli.olean");
    success(&export(
        &packed,
        &driver,
        r#", "require":["PropId"], "allowed_axioms":[]"#,
    ));
    let command = Command::new(env!("CARGO_BIN_EXE_lk"))
        .args(["export-olean", "-o"])
        .arg(&cli)
        .args(["--require", "PropId"])
        .arg(&ndjson)
        .output()
        .unwrap();
    assert!(command.status.success(), "{:?}", command);
    let missing_output = Command::new(env!("CARGO_BIN_EXE_lk"))
        .arg("export-olean")
        .arg(&ndjson)
        .output()
        .unwrap();
    assert_eq!(missing_output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing_output.stderr).contains("requires -o"));
    let bytes = std::fs::read(&cli).unwrap();
    assert_eq!(bytes, std::fs::read(&driver).unwrap());
    let claims = ClaimSet::from_path(Path::new(CLAIM), &[], &opts).unwrap();
    claims.check_bytes(&bytes).unwrap();

    let bad = scratch.write(
        "Rejected.ndjson",
        format!(r#"{TERMS}{{"thm":{{"name":1,"type":4,"value":0}}}}"#),
    );
    let missing = scratch.path("Rejected.olean");
    let result = run_json_cmd(&export(&bad, &missing, ""));
    assert!(
        result.contains(r#""error_kind":"proof_rejected""#),
        "{result}"
    );
    assert!(!missing.exists());
    let result = run_json_cmd(&export(&bad, &driver, ""));
    assert!(result.contains("proof_rejected"));
    assert_eq!(std::fs::read(&driver).unwrap(), bytes);
    let wrong = scratch.path("Rejected.bin");
    let result = run_json_cmd(&export(&ndjson, &wrong, ""));
    assert!(result.contains("unsupported_format"));
    assert!(!wrong.exists());
    let unused_bad = scratch.write(
        "UnusedBad.ndjson",
        format!(
            r#"{good}
{{"in":2,"str":{{"pre":0,"str":"UnusedBad"}}}}
{{"thm":{{"name":2,"type":4,"value":0}}}}
"#
        ),
    );
    let result = run_json_cmd(&export(&unused_bad, &missing, r#", "require":["PropId"]"#));
    assert!(result.contains("proof_rejected"), "{result}");
    assert!(!missing.exists());

    let arch = OleanArchive::open_single(&bytes).unwrap();
    let c = arch.constant_at(0).unwrap();
    let OleanConstKind::Theorem { value_ptr, .. } = c.kind else {
        panic!("expected theorem")
    };
    let opts_wire = OleanEmitOptions::default();
    let mut tampered = bytes;
    let body_off = (value_ptr - opts_wire.base_addr) as usize;
    // Replace the lambda domain with the entire proposition. The object graph remains
    // in bounds and well framed, but the proof no longer has the required type.
    tampered[body_off + 16..body_off + 24].copy_from_slice(&c.type_ptr.to_le_bytes());
    assert!(check_olean_bytes(&tampered, &opts).is_err());
    let tampered = scratch.write("Tampered.olean", tampered);
    let result = run_json_cmd(&export(&tampered, &missing, ""));
    assert!(result.contains("proof_rejected"), "{result}");
    assert!(!missing.exists());
}

fn theorem(name: &str) -> String {
    format!(
        r#"{}{{"thm":{{"name":1,"type":4,"value":6}}}}"#,
        TERMS.replace("PropId", name)
    )
}

fn alias(name: &str, target: &str) -> String {
    format!(
        r#"{}{{"in":2,"str":{{"pre":0,"str":"{target}"}}}}
{{"ie":7,"const":{{"name":2,"us":[]}}}}
{{"thm":{{"name":1,"type":4,"value":7}}}}"#,
        TERMS.replace("PropId", name)
    )
}

#[test]
fn session_wf_summaries_do_not_cross_into_imported_banks() {
    let scratch = Scratch::new();
    let mut warm = String::new();
    // Populate the same small expression IDs with parameter-free syntax.
    for i in 0..32 {
        warm.push_str(&format!("{{\"ie\":{},\"bvar\":{}}}\n", i + 10, i + 2));
    }
    warm.push_str(&theorem("Warm"));
    let session = scratch.write("Warm.ndjson", warm);
    let opened = success(&format!(r#"{{"cmd":"session_open","base":{session:?}}}"#));
    let id = opened
        .split_once("\"session_id\":")
        .unwrap()
        .1
        .trim_end_matches('}');
    // A signature (not a lazy proof) interns the unsafe constant in Base.
    let base = scratch.write(
        "Base.ndjson",
        r#"{"in":1,"str":{"pre":0,"str":"UnsafeProp"}}
{"in":2,"str":{"pre":0,"str":"Witness"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"type":0,"isUnsafe":true}}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"name":2,"type":1,"isUnsafe":true}}"#,
    );
    let base_out = scratch.path("Base.olean");
    success(&export(&base, &base_out, ""));
    let candidate = scratch.write(
        "Safe.ndjson",
        r#"{"in":1,"str":{"pre":0,"str":"UnsafeProp"}}
{"in":2,"str":{"pre":0,"str":"Safe"}}
{"ie":0,"const":{"name":1,"us":[]}}
{"ie":1,"bvar":0}
{"ie":2,"forallE":{"binderInfo":"default","body":0,"name":0,"type":0}}
{"ie":3,"lam":{"binderInfo":"default","body":1,"name":0,"type":0}}
{"thm":{"name":2,"type":2,"value":3}}"#,
    );
    let out = scratch.path("Safe.olean");
    let result = run_json_cmd(&export(
        &candidate,
        &out,
        &format!(r#","session_id":{id},"imports":["Base"]"#),
    ));
    success(&format!(r#"{{"cmd":"session_close","session_id":{id}}}"#));
    assert!(result.contains("references unsafe constant"), "{result}");
    assert!(!out.exists());
}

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
    leanker::check_olean_paths(std::slice::from_ref(&out), &[], &opts).unwrap();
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
    leanker::check_olean_paths(&[rust], roots, &policy(&["FromRust"], &["UnusedAx"])).unwrap();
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
    leanker::check_olean_paths(&[out], &[root], &policy(&[], &[])).unwrap();
}

fn first_import_flags(bytes: &[u8]) -> usize {
    let word = |i: usize| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
    let off = |p| (p - word(80)) as usize;
    let array = off(word(off(word(88)) + 8));
    off(word(array + 24)) + 16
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
    let source = scratch.write("Alias.ndjson", alias("Alias", "PublicId"));
    let out = scratch.write("Alias.olean", "original");
    let result = run_json_cmd(&export(&source, &out, r#","imports":["ConeMiddle"]"#));
    assert!(result.contains("HiddenId"), "{result}");
    assert_eq!(std::fs::read(&out).unwrap(), b"original");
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
    leanker::check_olean_paths(&[derived], &[out, deps], &policy(&[], &[])).unwrap();

    // With no explicit roots, the source finds deps/Foo/Base, but replay
    // would find out/Foo/Base first through the destination's ancestors.
    let middle = scratch.path("deps/Middle.olean");
    let source = scratch.write("deps/Middle.ndjson", alias("MiddleId", "BaseId"));
    success(&export(&source, &middle, r#","imports":["Foo.Base"]"#));
    let source = scratch.write("deps/Leaf.ndjson", alias("LeafId", "MiddleId"));
    std::fs::copy(middle, scratch.path("Middle.olean")).unwrap();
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
    leanker::check_olean_paths(&[out], &[deps], &policy(&["DerivedId"], &[])).unwrap();
}

#[test]
fn large_imported_fragment_survives_eager_inductive_check() {
    use std::fmt::Write;
    let scratch = Scratch::new();
    let base = scratch.write("Base.ndjson", theorem("BaseId"));
    success(&export(&base, &scratch.path("Base.olean"), ""));
    let mut fragment = String::new();
    for i in 0..180_000 {
        writeln!(fragment, r#"{{"ie":{i},"bvar":{i}}}"#).unwrap();
    }
    fragment.push_str(
        r#"{"in":1,"str":{"pre":0,"str":"Empty"}}
{"il":1,"succ":0}
{"ie":180000,"sort":1}
{"inductive":{"types":[{"name":1,"type":180000,"all":[1]}],"ctors":[],"recs":[]}}"#,
    );
    let path = scratch.write("Empty.ndjson", &fragment);
    let out = scratch.path("Empty.olean");
    let imports = r#","imports":["Base"]"#;
    success(&export(&path, &out, imports));
    leanker::check_olean_paths(std::slice::from_ref(&out), &[], &policy(&["Empty"], &[])).unwrap();
    let before = std::fs::read(&out).unwrap();
    scratch.write(
        "Empty.ndjson",
        fragment.replace(r#""name":1"#, r#""name":0"#),
    );
    let result = run_json_cmd(&export(&path, &out, imports));
    assert!(result.contains("anonymous declaration"), "{result}");
    assert_eq!(std::fs::read(out).unwrap(), before);
}

#[test]
fn imported_module_keeps_large_syntax_overlay_through_admission_and_replay() {
    let scratch = Scratch::new();
    let base =
        CheckedModule::from_ndjson_cone(theorem("BaseId").as_bytes(), &policy(&[], &[])).unwrap();
    let opts = OleanEmitOptions::default();
    write_olean_path(&scratch.path("Base.olean"), &base, &opts).unwrap();
    let roots = std::slice::from_ref(&scratch.0);
    let mut module = CheckedModule::from_verified_imports(
        &["Base".to_owned()],
        roots,
        &policy(&["BaseId"], &[]),
    )
    .unwrap();
    let env = module.environment();
    assert!(env.exprs.base_len() > 0);
    let base_id = lookup_dotted_name(&env.names, "BaseId").unwrap();
    let base_ty = env.get(base_id).unwrap().ty;

    let mut syntax: leanker::ModuleSyntax<'_> = module.syntax_mut();
    // Fill the overlay past the worker reset quota before interning either root.
    for index in 0..700_000 {
        syntax.mk_bvar(index);
    }
    let id = syntax.intern_dotted_name("LargeId");
    let u = syntax.intern_dotted_name("u");
    let level = syntax.intern_level_param(u);
    let sort = syntax.mk_sort(level);
    let body = syntax.mk_const(base_id, &[]);
    let bi = leanker::BinderInfo::Default;
    let ty = syntax.mk_pi(ANON_NAME, bi, sort, base_ty);
    let proof = syntax.mk_lam(ANON_NAME, bi, sort, body);
    assert!(module.environment().exprs.overlay_bytes() > 16 * 1024 * 1024);
    module.admit_theorem(id, vec![u], ty, proof).unwrap();
    let bytes = emit_olean_module(&module, &opts).unwrap();
    let path = scratch.write("Large.olean", bytes);
    CheckedModule::from_artifact_path(&path, roots, &policy(&["LargeId"], &[])).unwrap();
}

#[test]
fn core_syntax_is_available_without_fabricated_imports() {
    let mut module = CheckedModule::with_core_prelude().unwrap();
    let mut syntax = module.syntax_mut();
    assert!(syntax.lookup_dotted_name("Eq").is_some());
    let id = syntax.intern_dotted_name("CoreId");
    let prop = syntax.mk_sort(LEVEL_ZERO);
    let a = syntax.mk_bvar(0);
    let b = syntax.mk_bvar(1);
    let bi = leanker::BinderInfo::Default;
    let inner = syntax.mk_pi(0, bi, a, b);
    let ty = syntax.mk_pi(0, bi, prop, inner);
    let body = syntax.mk_lam(0, bi, a, a);
    let proof = syntax.mk_lam(0, bi, prop, body);
    module.admit_theorem(id, vec![], ty, proof).unwrap();
    let bytes = emit_olean_module(&module, &OleanEmitOptions::default()).unwrap();
    assert_eq!(
        OleanArchive::open_single(&bytes)
            .unwrap()
            .imports_len()
            .unwrap(),
        0
    );
    assert_eq!(
        check_olean_bytes(&bytes, &policy(&["CoreId"], &[]))
            .unwrap()
            .constants,
        1
    );
    let mut syntax = module.syntax_mut();
    let goal = syntax.intern_dotted_name("CoreOnly");
    let truth = syntax.mk_const(syntax.lookup_dotted_name("True").unwrap(), &[]);
    let intro = syntax.mk_const(syntax.lookup_dotted_name("True.intro").unwrap(), &[]);
    module.admit_theorem(goal, vec![], truth, intro).unwrap();
    assert!(emit_olean_module(&module, &OleanEmitOptions::default()).is_err());
}

#[test]
fn standalone_quotients_cannot_depend_on_omitted_prelude_equality() {
    use leanker::BinderInfo::{Default as D, Implicit as I};
    let mut module = CheckedModule::with_core_prelude().unwrap();
    let mut syntax = module.syntax_mut();
    let u = syntax.intern_dotted_name("u");
    let level = syntax.intern_level_param(u);
    let sort = syntax.mk_sort(level);
    let prop = syntax.mk_sort(LEVEL_ZERO);
    let [a, b, c] = [0, 1, 2].map(|i| syntax.mk_bvar(i));
    let rhs = syntax.mk_pi(0, D, b, prop);
    let relation = syntax.mk_pi(0, D, a, rhs);
    let quot = syntax.intern_dotted_name("Quot");
    let mk = syntax.intern_name_str(quot, "mk");
    let family = syntax.mk_const(quot, &[level]);
    let result = syntax.mk_app_many(family, &[c, b]);
    let ctor = syntax.mk_pi(0, D, b, result);
    let [quot_ty, mk_ty] = [sort, ctor].map(|result| {
        let body = syntax.mk_pi(0, D, relation, result);
        syntax.mk_pi(0, I, sort, body)
    });
    for (name, ty, kind) in [(quot, quot_ty, "type"), (mk, mk_ty, "ctor")] {
        module.admit_quot(name, vec![u], ty, kind).unwrap();
        let err = emit_olean_module(&module, &OleanEmitOptions::default()).unwrap_err();
        assert!(err.message.contains("canonical Eq"), "{err}");
    }
}

#[test]
fn reject_companions_and_nondefault_import_flags() {
    let scratch = Scratch::new();
    let source = scratch.write("Base.ndjson", theorem("BaseId"));
    let base = scratch.path("Base.olean");
    success(&export(&source, &base, ""));
    let dest = scratch.write("Out.olean", "old");
    for suffix in ["server", "private"] {
        let part = scratch.write(&format!("Out.olean.{suffix}"), "companion");
        let result = run_json_cmd(&export(&source, &dest, ""));
        assert!(result.contains("unsupported_format"), "{result}");
        assert_eq!(std::fs::read(&dest).unwrap(), b"old");
        std::fs::remove_file(part).unwrap();
    }
    let derived = scratch.write("Derived.ndjson", alias("Derived", "BaseId"));
    let out = scratch.path("Derived.olean");
    success(&export(&derived, &out, r#","imports":["Base"]"#));
    let bytes = std::fs::read(&out).unwrap();
    let flags = first_import_flags(&bytes);
    for flag in 0..3 {
        let mut bad = bytes.clone();
        bad[flags + flag] ^= 1;
        let input = scratch.write("Bad.olean", bad);
        let result = run_json_cmd(&export(&input, &dest, ""));
        assert!(result.contains("unsupported_format"), "{result}");
        assert_eq!(std::fs::read(&dest).unwrap(), b"old");
    }
}

#[test]
fn mutual_partial_definitions_are_not_rewritten_as_singletons() {
    let scratch = Scratch::new();
    let input = format!(
        r#"{TERMS}{{"in":2,"str":{{"pre":0,"str":"Peer"}}}}
{{"ie":7,"const":{{"name":1,"us":[]}}}}
{{"ie":8,"const":{{"name":2,"us":[]}}}}
{{"def":{{"name":1,"type":4,"value":7,"safety":"partial","all":[1]}}}}
{{"def":{{"name":2,"type":4,"value":8,"safety":"partial","all":[2]}}}}"#
    );
    let path = scratch.write("Self.ndjson", &input);
    let singleton = scratch.path("Self.olean");
    success(&export(&path, &singleton, ""));
    let mut bytes = std::fs::read(&singleton).unwrap();
    let archive = OleanArchive::open_single(&bytes).unwrap();
    let [first, second] = [0, 1].map(|i| {
        let OleanConstKind::Def { value_ptr, .. } = archive.constant_at(i).unwrap().kind else {
            panic!("expected definition")
        };
        (value_ptr - archive.header().base_addr) as usize + 8
    });
    // Swap constant references so each lazy body depends on its peer.
    for i in 0..8 {
        bytes.swap(first + i, second + i);
    }
    check_olean_bytes(&bytes, &policy(&[], &[])).unwrap();
    let binary = scratch.write("Mutual.olean", bytes);
    let text = scratch.write(
        "Mutual.ndjson",
        input.replace("\"all\":[1]", "\"all\":[1,2]"),
    );
    let dest = scratch.path("Out.olean");
    for source in [binary, text] {
        let result = run_json_cmd(&export(&source, &dest, ""));
        assert!(
            result.contains("unsupported_format") && result.contains("mutual"),
            "{result}"
        );
        assert!(!dest.exists());
    }
}

#[test]
fn artifact_quot_requires_canonical_equality() {
    let bytes = br#"{"in":1,"str":{"pre":0,"str":"Quot"}}
{"in":2,"str":{"pre":0,"str":"u"}}
{"il":1,"param":2}
{"ie":0,"sort":1}
{"ie":1,"sort":0}
{"ie":2,"bvar":0}
{"ie":3,"bvar":1}
{"ie":4,"forallE":{"name":0,"type":3,"body":1,"binderInfo":"default"}}
{"ie":5,"forallE":{"name":0,"type":2,"body":4,"binderInfo":"default"}}
{"ie":6,"forallE":{"name":0,"type":5,"body":0,"binderInfo":"default"}}
{"ie":7,"forallE":{"name":0,"type":0,"body":6,"binderInfo":"implicit"}}
{"quot":{"kind":"type","name":1,"levelParams":[2],"type":7}}"#;
    let err = CheckedModule::from_ndjson_cone(bytes, &policy(&[], &[]))
        .err()
        .unwrap();
    assert!(err.message.contains("canonical Eq"), "{err}");
}
