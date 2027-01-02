// SPDX-License-Identifier: BSD-2-Clause

//! Consumer tests for native compacted-region export and checked body retention.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use flexser::{Format, OleanArchive, OleanConstKind, OleanExprStep, OleanHints, OleanSafety};
use leanker::driver::run_json_cmd;
use leanker::induct::{RawCtor, RawIndType, RawRec};
use leanker::io::olean::{
    CheckedModule, OleanEmitOptions, decode_olean_path_decls, emit_olean_module, write_olean_path,
};
use leanker::io::prelude::build_core_prelude;
use leanker::solve::{prove_decide, prove_omega, prove_ring};
use leanker::syntax::{
    ANON_NAME, LEVEL_ONE, LEVEL_ZERO, NatLit, intern_dotted_name, intern_level_param,
    intern_name_num, lookup_dotted_name,
};
use leanker::{
    BinderInfo, CheckOptions, ClaimSet, ConstantInfo, DeclKind, Environment, ExprId, NameId,
    Reducibility, Safety, add_theorem_checked, check_olean_bytes, check_olean_paths,
};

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
const LEAN_FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/support/olean/Proof.olean"
);

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "olean-emit-{}-{}",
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
fn name(env: &mut Environment, s: &str) -> NameId {
    intern_dotted_name(&mut env.names, s)
}
fn pi(env: &mut Environment, a: ExprId, b: ExprId) -> ExprId {
    env.exprs.mk_pi(0, BinderInfo::Default, a, b)
}
fn lam(env: &mut Environment, a: ExprId, b: ExprId) -> ExprId {
    env.exprs.mk_lam(0, BinderInfo::Default, a, b)
}
fn constant(env: &mut Environment, s: &str) -> ExprId {
    let n = name(env, s);
    env.exprs.mk_const(&env.levels, n, &[])
}
fn info(name: NameId, ty: ExprId, kind: DeclKind) -> ConstantInfo {
    ConstantInfo {
        name,
        ty,
        kind,
        level_params: Vec::new(),
        safety: Safety::Safe,
        order_id: 0,
    }
}
fn def(name: NameId, ty: ExprId, value: ExprId, reducibility: Reducibility) -> ConstantInfo {
    info(
        name,
        ty,
        DeclKind::Def {
            value: Some(value),
            reducibility,
        },
    )
}
fn basic_inductive(env: &Environment, s: &str) -> (RawIndType, Vec<RawCtor>) {
    let decl = env.get(lookup_dotted_name(&env.names, s).unwrap()).unwrap();
    let DeclKind::Inductive {
        num_params,
        num_indices,
        ctors,
        all,
        is_rec,
        is_reflexive,
    } = &decl.kind
    else {
        panic!("not an inductive")
    };
    let ty = RawIndType {
        name: decl.name,
        level_params: decl.level_params.clone(),
        ty: decl.ty,
        num_params: *num_params,
        num_indices: *num_indices,
        all: all.clone(),
        ctors: ctors.clone(),
        is_rec: *is_rec,
        is_reflexive: *is_reflexive,
        ..Default::default()
    };
    let ctors = ctors
        .iter()
        .map(|&n| {
            let c = env.get(n).unwrap();
            let DeclKind::Constructor {
                induct,
                cidx,
                num_params,
                num_fields,
            } = c.kind
            else {
                panic!("not a constructor")
            };
            RawCtor {
                name: n,
                level_params: c.level_params.clone(),
                ty: c.ty,
                induct,
                cidx,
                num_params,
                num_fields,
                ..Default::default()
            }
        })
        .collect();
    (ty, ctors)
}

#[test]
fn all_constant_kinds_and_shared_syntax_roundtrip() {
    let scratch = Scratch::new();
    let mut source = build_core_prelude().unwrap();
    let (nat_ind, nat_ctors) = basic_inductive(&source, "Nat");
    let (eq_ind, eq_ctors) = basic_inductive(&source, "Eq");
    let nat = constant(&mut source, "Nat");
    let zero = constant(&mut source, "Nat.zero");
    let prop = source.exprs.mk_sort(&source.levels, LEVEL_ZERO);
    let big = source.exprs.intern_nat(NatLit::Big(Box::new([23, 0, 1])));
    let mid = source.exprs.intern_nat(NatLit::Small(1 << 63));
    let eq_name = name(&mut source, "Eq");
    let eq = source.exprs.mk_const(&source.levels, eq_name, &[LEVEL_ONE]);
    let goal = source.exprs.mk_app_many(eq, &[nat, big, big]);
    let certs = source.with_scoped_tc(|tc| {
        [
            prove_decide(tc, &[], goal).unwrap(),
            prove_omega(tc, goal, &[]).unwrap(),
            prove_ring(tc, goal, &[]).unwrap(),
        ]
    });
    let solver_names = ["Decided", "Omega", "Ring"].map(|s| name(&mut source, s));
    let names = [
        "Marker", "Big", "Mid", "Combine", "Dag", "Hidden", "Partial",
    ]
    .map(|s| name(&mut source, s));
    let [
        marker,
        big_name,
        mid_name,
        combine_name,
        dag_name,
        hidden_name,
        partial_name,
    ] = names;
    let num_name = intern_name_num(&mut source.names, big_name, u64::MAX);
    let combine = source.exprs.mk_const(&source.levels, combine_name, &[]);
    let inner = pi(&mut source, nat, nat);
    let combine_ty = pi(&mut source, nat, inner);
    let inner = lam(&mut source, nat, zero);
    let combine_body = lam(&mut source, nat, inner);
    let mut dag = big;
    for _ in 0..30 {
        dag = source.exprs.mk_app_many(combine, &[dag, dag]);
    }
    let u = name(&mut source, "u");
    let lp = intern_level_param(&mut source.levels, u);
    let sort_u = source.exprs.mk_sort(&source.levels, lp);
    let b0 = source.exprs.mk_bvar(0);
    let b1 = source.exprs.mk_bvar(1);
    let inner = pi(&mut source, b1, prop);
    let rel = pi(&mut source, b0, inner);
    let inner = pi(&mut source, rel, sort_u);
    let quot_ty = pi(&mut source, sort_u, inner);
    let quot = name(&mut source, "Quot");

    // Re-admit only the syntax dependencies actually used by the certificates.
    let mut module = CheckedModule::with_syntax(source.names, source.levels, source.exprs);
    module
        .admit_inductive(vec![nat_ind], nat_ctors, Vec::new())
        .unwrap();
    let err = module
        .admit_quot(quot, vec![u], quot_ty, "type")
        .unwrap_err();
    assert!(err.message.contains("canonical Eq"));
    assert!(!module.environment().contains(quot));
    module
        .admit_inductive(vec![eq_ind], eq_ctors, Vec::new())
        .unwrap();
    module.admit_quot(quot, vec![u], quot_ty, "type").unwrap();
    module
        .admit_decl(info(marker, prop, DeclKind::Axiom))
        .unwrap();
    module
        .admit_decl(def(big_name, nat, big, Reducibility::Abbrev))
        .unwrap();
    module
        .admit_decl(def(mid_name, nat, mid, Reducibility::Regular(1234)))
        .unwrap();
    module
        .admit_decl(def(num_name, nat, zero, Reducibility::Opaque))
        .unwrap();
    module
        .admit_decl(def(
            combine_name,
            combine_ty,
            combine_body,
            Reducibility::Opaque,
        ))
        .unwrap();
    module
        .admit_decl(def(dag_name, nat, dag, Reducibility::Regular(4)))
        .unwrap();
    let mut invalid = info(partial_name, nat, DeclKind::Axiom);
    invalid.safety = Safety::Partial;
    assert!(module.admit_decl(invalid).is_err());
    let mut partial = def(partial_name, nat, zero, Reducibility::Abbrev);
    partial.safety = Safety::Partial;
    module.admit_decl(partial).unwrap();
    let mut syntax = module.syntax_mut();
    let p = syntax.mk_const(partial_name, &[]);
    let unsafe_name = syntax.intern_dotted_name("UnsafeDef");
    let mut unsafe_def = def(unsafe_name, nat, zero, Reducibility::Regular(2));
    unsafe_def.safety = Safety::Unsafe;
    module.admit_decl(unsafe_def).unwrap();
    let env = module.environment();
    for id in [partial_name, unsafe_name] {
        assert!(matches!(
            env.get(id).unwrap().kind,
            DeclKind::Def {
                value: None,
                reducibility: Reducibility::Opaque
            }
        ));
    }
    assert!(!leanker::TypeChecker::new(env).is_def_eq(p, zero).unwrap());
    module
        .admit_opaque(hidden_name, Vec::new(), nat, big, Safety::Safe)
        .unwrap();
    for (n, proof) in solver_names.into_iter().zip(certs) {
        module.admit_theorem(n, Vec::new(), goal, proof).unwrap();
    }
    let opts = OleanEmitOptions {
        base_addr: 0x1234_0000,
        is_module: true,
        ..Default::default()
    };
    let bytes = emit_olean_module(&module, &opts).unwrap();
    assert_eq!(&bytes[..7], b"olean\x02\x01");
    assert_eq!(&bytes[80..88], &opts.base_addr.to_le_bytes());
    assert!(
        bytes.len() < 16 * 1024,
        "DAG expanded to {} bytes",
        bytes.len()
    );
    flexser::validate(&bytes, Format::Olean).unwrap();
    let arch = OleanArchive::open_single(&bytes).unwrap();
    assert!(arch.is_module());
    // Nat and Eq share the internal elimination parameter, but Eq already binds u.
    for (rec, expected) in [("Nat.rec", vec!["u"]), ("Eq.rec", vec!["u_1", "u"])] {
        let entry = (0..arch.constants_len().unwrap())
            .map(|i| arch.constant_at(i).unwrap())
            .find(|entry| arch.format_name(entry.name_ptr).unwrap() == rec)
            .unwrap();
        let mut params = Vec::new();
        arch.for_each_list(entry.level_params_list_ptr, |p| {
            params.push(arch.format_name(p)?);
            Ok(())
        })
        .unwrap();
        assert_eq!(params, expected);
    }
    let mut tags = [false; 8];
    let mut regular = false;
    let mut partial = false;
    let mut nats = Vec::new();
    for idx in 0..arch.constants_len().unwrap() {
        let entry = arch.constant_at(idx).unwrap();
        tags[match entry.kind {
            OleanConstKind::Axiom { .. } => 0,
            OleanConstKind::Def {
                value_ptr,
                hints,
                safety,
                ..
            } => {
                regular |= matches!(hints, OleanHints::Regular(1234));
                partial |= matches!(safety, OleanSafety::Partial);
                if let OleanExprStep::NatVal(n) = arch.read_expr_step(value_ptr).unwrap() {
                    nats.push(n);
                }
                1
            }
            OleanConstKind::Theorem { .. } => 2,
            OleanConstKind::Opaque { .. } => 3,
            OleanConstKind::Quot { .. } => 4,
            OleanConstKind::Inductive { .. } => 5,
            OleanConstKind::Constructor { .. } => 6,
            OleanConstKind::Recursor { .. } => 7,
        }] = true;
    }
    assert_eq!(tags, [true; 8]);
    assert!(regular && partial);
    assert_eq!(nats[0], flexser::OleanNat::Big(vec![23, 0, 0, 0, 1]));
    assert_eq!(nats[1].to_u64(), Some(1 << 63));
    let goals = policy(&["Decided", "Omega", "Ring"], &["Marker"]);
    let report = check_olean_bytes(&bytes, &goals).unwrap();
    assert_eq!(report.constants, module.environment().len());
    let file = scratch.write("Coverage.olean", &bytes);
    let retained = CheckedModule::from_artifact_path(&file, &[], &goals).unwrap();
    check_olean_bytes(&emit_olean_module(&retained, &opts).unwrap(), &goals).unwrap();

    // Compare all solver proofs against the independent reflexivity term in one bank.
    let mut source = build_core_prelude().unwrap();
    let nat = constant(&mut source, "Nat");
    let big = source.exprs.intern_nat(NatLit::Big(Box::new([23, 0, 1])));
    let refl = name(&mut source, "Eq.refl");
    let refl = source.exprs.mk_const(&source.levels, refl, &[LEVEL_ONE]);
    let expected = source.exprs.mk_app_many(refl, &[nat, big]);
    let decoded = decode_olean_path_decls(&file, &mut source).unwrap();
    let zero = constant(&mut source, "Nat.zero");
    for (s, safety) in [("Partial", Safety::Partial), ("UnsafeDef", Safety::Unsafe)] {
        let n = name(&mut source, s);
        let (info, body) = decoded.iter().find(|(i, _)| i.name == n).unwrap();
        assert_eq!(info.safety, safety);
        assert!(source.exprs.struct_eq(body.unwrap(), zero));
    }
    let mut checked = 0;
    for (info, body) in decoded {
        if matches!(info.kind, DeclKind::Theorem) {
            assert!(source.exprs.struct_eq(body.unwrap(), expected));
            add_theorem_checked(&mut source, info.name, info.level_params, info.ty, expected)
                .unwrap();
            checked += 1;
        }
    }
    assert_eq!(checked, 3);
}

#[test]
fn nested_inductive_retains_its_auxiliary_count() {
    let mut env = Environment::new();
    let type0 = env.exprs.mk_sort(&env.levels, LEVEL_ONE);
    let wrap = name(&mut env, "Wrap");
    let wrap_ctor = name(&mut env, "Wrap.mk");
    let wrap_const = env.exprs.mk_const(&env.levels, wrap, &[]);
    let wrap_ty = pi(&mut env, type0, type0);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let wrap_res = env.exprs.mk_app(wrap_const, b1);
    let ctor_ty = pi(&mut env, b0, wrap_res);
    let wrap_ctor_ty = pi(&mut env, type0, ctor_ty);
    let rose = name(&mut env, "Rose");
    let rose_ctor = name(&mut env, "Rose.mk");
    let rose_const = env.exprs.mk_const(&env.levels, rose, &[]);
    let wrap_rose = env.exprs.mk_app(wrap_const, rose_const);
    let rose_ctor_ty = pi(&mut env, wrap_rose, rose_const);
    let mut module = CheckedModule::with_syntax(env.names, env.levels, env.exprs);
    for (n, c, ty, cty, num_params, num_nested) in [
        (wrap, wrap_ctor, wrap_ty, wrap_ctor_ty, 1, 0),
        (rose, rose_ctor, type0, rose_ctor_ty, 0, 1),
    ] {
        module
            .admit_inductive(
                vec![RawIndType {
                    name: n,
                    ty,
                    ctors: vec![c],
                    all: vec![n],
                    num_params,
                    num_nested,
                    ..Default::default()
                }],
                vec![RawCtor {
                    name: c,
                    ty: cty,
                    induct: n,
                    num_params,
                    num_fields: 1,
                    ..Default::default()
                }],
                Vec::new(),
            )
            .unwrap();
    }
    let bytes = emit_olean_module(&module, &OleanEmitOptions::default()).unwrap();
    // Reload checks `numNested` against the expansion, not merely its wire type.
    check_olean_bytes(&bytes, &policy(&[], &[])).unwrap();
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
fn verify_and_audit_a_causal_module_cone() {
    let scratch = Scratch::new();
    let base_input = format!(
        r#"{}{{"thm":{{"name":1,"type":4,"value":6}}}}"#,
        TERMS.replace("PropId", "BaseId")
    );
    let base = CheckedModule::from_ndjson_cone(base_input.as_bytes(), &policy(&[], &[])).unwrap();
    let base_path = scratch.path("Base.olean");
    write_olean_path(&base_path, &base, &OleanEmitOptions::default()).unwrap();

    let fragment = format!(
        r#"{TERMS}{{"in":2,"str":{{"pre":0,"str":"BaseId"}}}}
{{"ie":7,"const":{{"name":2,"us":[]}}}}
{{"thm":{{"name":1,"type":4,"value":7}}}}
"#
    );
    let source = scratch.write("Derived.ndjson", fragment);
    let derived = scratch.path("Derived.olean");
    success(&export(
        &source,
        &derived,
        r#", "imports":["Base"], "require":["PropId"], "allowed_axioms":[]"#,
    ));
    let bytes = std::fs::read(&derived).unwrap();
    let arch = OleanArchive::open_single(&bytes).unwrap();
    let import = arch.import_at(0).unwrap();
    assert_eq!(arch.imports_len().unwrap(), 1);
    assert!(!import.runtime_only && !import.import_all);
    let word = |off: usize| u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
    let off = |ptr| (ptr - word(80)) as usize;
    let array = off(word(off(word(88)) + 8));
    let entry = off(word(array + 24));
    assert_eq!(&bytes[entry + 4..entry + 8], &[24, 0, 1, 0]);
    assert_eq!(&bytes[entry + 16..entry + 24], &[0, 1, 0, 0, 0, 0, 0, 0]);
    assert!(check_olean_bytes(&bytes, &policy(&[], &[])).is_err());
    let opts = policy(&["PropId"], &[]);
    let checked = check_olean_paths(&[derived.clone(), base_path], &[], &opts).unwrap();
    assert_eq!(checked.constants, 2);
    success(&format!(
        r#"{{"cmd":"audit_claims","against":{CLAIM:?},"candidate":{derived:?},"require":["PropId"]}}"#
    ));
    let copy = scratch.path("DerivedCopy.olean");
    success(&export(&derived, &copy, r#", "jobs":2"#));
    check_olean_paths(&[copy], &[], &opts).unwrap();
}

#[test]
fn inductive_headers_reject_anonymous_names_before_staging() {
    let mut module = CheckedModule::new();
    let mut syntax = module.syntax_mut();
    let name = syntax.intern_dotted_name("Empty");
    let ty = syntax.mk_sort(LEVEL_ONE);
    let empty = |name| RawIndType {
        name,
        all: vec![name],
        ty,
        ..Default::default()
    };
    let mut invalid = empty(name);
    invalid.level_params.push(ANON_NAME);
    let err = module
        .admit_inductive(vec![invalid], vec![], vec![])
        .unwrap_err();
    assert!(err.message.contains("universe parameter names"), "{err}");

    for (ind, ctors, recs) in [
        (empty(ANON_NAME), vec![], vec![]),
        (empty(name), vec![RawCtor::default()], vec![]),
        (empty(name), vec![], vec![RawRec::default()]),
    ] {
        let err = module.admit_inductive(vec![ind], ctors, recs).unwrap_err();
        assert!(err.message.contains("anonymous declaration name"), "{err}");
    }
    assert!(module.environment().is_empty());
    module
        .admit_inductive(vec![empty(name)], vec![], vec![])
        .unwrap();
}

#[test]
fn binary_inductive_headers_validate_unused_parameters() {
    let scratch = Scratch::new();
    let mut module = CheckedModule::new();
    let mut syntax = module.syntax_mut();
    let name = syntax.intern_dotted_name("Empty");
    let param = syntax.intern_dotted_name("v");
    let ind = RawIndType {
        name,
        level_params: vec![param],
        ty: syntax.mk_sort(LEVEL_ONE),
        all: vec![name],
        ..Default::default()
    };
    module.admit_inductive(vec![ind], vec![], vec![]).unwrap();
    let mut bytes = emit_olean_module(&module, &OleanEmitOptions::default()).unwrap();
    // Omit the generated recursor so only the inductive header supplies the parameter.
    let base = OleanEmitOptions::default().base_addr;
    let offset = |i| (u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap()) - base) as usize;
    let root = offset(88);
    let arrays = [offset(root + 16), offset(root + 24)];
    for array in arrays {
        bytes[array + 8..array + 16].copy_from_slice(&1u64.to_le_bytes());
    }
    let source = scratch.write("Named.olean", &bytes);
    let dest = scratch.path("Copy.olean");
    success(&export(&source, &dest, ""));
    let valid = std::fs::read(&dest).unwrap();
    check_olean_bytes(&valid, &policy(&["Empty"], &[])).unwrap();

    let arch = OleanArchive::open_single(&bytes).unwrap();
    let params = arch.constant_at(0).unwrap().level_params_list_ptr;
    let head = (params - arch.header().base_addr) as usize + 8;
    bytes[head..head + 8].copy_from_slice(&1u64.to_le_bytes());
    let source = scratch.write("Anonymous.olean", bytes);
    let result = run_json_cmd(&export(&source, &dest, ""));
    assert!(result.contains("universe parameter names"), "{result}");
    assert_eq!(std::fs::read(dest).unwrap(), valid);
}

#[test]
fn import_components_keep_their_lean_name_kind() {
    use flexser::OleanNameStep;
    let scratch = Scratch::new();
    std::fs::create_dir(scratch.path("Foo")).unwrap();
    let base = scratch.write(
        "Base.ndjson",
        format!(r#"{TERMS}{{"thm":{{"name":1,"type":4,"value":6}}}}"#),
    );
    success(&export(&base, &scratch.path("Foo/42.olean"), ""));
    let fragment = scratch.write(
        "Other.ndjson",
        std::fs::read_to_string(base)
            .unwrap()
            .replace("PropId", "Other"),
    );
    let source = scratch.path("Other.olean");
    let imports = r#","imports":["Foo.42"]"#;
    success(&export(&fragment, &source, imports));
    let dest = scratch.path("Copy.olean");
    success(&export(&source, &dest, imports));
    let mut bytes = std::fs::read(&dest).unwrap();
    let arch = OleanArchive::open_single(&bytes).unwrap();
    let ptr = arch.import_at(0).unwrap().module_name_ptr;
    assert!(matches!(
        arch.read_name_step(ptr).unwrap(),
        OleanNameStep::Str(_, "42")
    ));
    // Change just the last component to Name.num and a boxed small Nat.
    let off = (ptr - arch.header().base_addr) as usize;
    bytes[off + 7] = 2;
    bytes[off + 16..off + 24].copy_from_slice(&85u64.to_le_bytes());
    let numeric = scratch.write("Numeric.olean", bytes);
    let result = run_json_cmd(&export(&numeric, &dest, imports));
    assert!(result.contains("cannot change the imports"), "{result}");
    success(&export(&numeric, &dest, ""));
    let bytes = std::fs::read(&dest).unwrap();
    let arch = OleanArchive::open_single(&bytes).unwrap();
    let ptr = arch.import_at(0).unwrap().module_name_ptr;
    assert!(
        matches!(arch.read_name_step(ptr).unwrap(), OleanNameStep::Num(_, n) if n.to_u64() == Some(42))
    );
    check_olean_paths(&[dest], &[], &policy(&["Other"], &[])).unwrap();
}

#[test]
fn distinct_binders_survive_construction_and_conversion() {
    use BinderInfo::{Default as D, Implicit, InstImplicit, StrictImplicit};
    let scratch = Scratch::new();
    let mut module = CheckedModule::new();
    let mut syntax = module.syntax_mut();
    let prop = syntax.mk_sort(LEVEL_ZERO);
    let x = syntax.mk_bvar(0);
    let y = syntax.mk_bvar(1);
    let inner = syntax.mk_pi(0, D, x, y);
    let body = syntax.mk_lam(0, D, x, x);
    let cases = [
        ("P", D),
        ("Q", Implicit),
        ("R", StrictImplicit),
        ("inst", InstImplicit),
    ];
    // Construct all pairs before admitting any: no declaration boundary separates them.
    let declarations = cases.map(|(s, bi)| {
        let n = syntax.intern_dotted_name(s);
        let ty = syntax.mk_pi(n, bi, prop, inner);
        let proof = syntax.mk_lam(n, bi, prop, body);
        (n, ty, proof)
    });
    for (name, ty, proof) in declarations {
        module.admit_theorem(name, vec![], ty, proof).unwrap();
    }
    let opts = OleanEmitOptions::default();
    let original = emit_olean_module(&module, &opts).unwrap();
    let path = scratch.write("Binders.olean", &original);
    let copy = CheckedModule::from_artifact_path(&path, &[], &policy(&[], &[])).unwrap();
    let check = |bytes: &[u8], cases: &[(&str, BinderInfo)]| {
        let arch = OleanArchive::open_single(bytes).unwrap();
        assert_eq!(arch.constants_len().unwrap(), cases.len());
        for i in 0..cases.len() {
            let c = arch.constant_at(i).unwrap();
            let name = arch.format_name(c.name_ptr).unwrap();
            let bi = cases.iter().find(|(n, _)| *n == name).unwrap().1;
            let OleanConstKind::Theorem { value_ptr, .. } = c.kind else {
                panic!()
            };
            let OleanExprStep::ForallE(n, _, _, a) = arch.read_expr_step(c.type_ptr).unwrap()
            else {
                panic!()
            };
            let OleanExprStep::Lam(m, _, _, b) = arch.read_expr_step(value_ptr).unwrap() else {
                panic!()
            };
            for (ptr, tag) in [(n, a), (m, b)] {
                assert_eq!(arch.format_name(ptr).unwrap(), name);
                assert_eq!(tag, bi as u8);
            }
        }
    };
    check(&original, &cases);
    check(&emit_olean_module(&copy, &opts).unwrap(), &cases);

    let mut alias = CheckedModule::from_verified_imports(
        &["Binders".into()],
        std::slice::from_ref(&scratch.0),
        &policy(&[], &[]),
    )
    .unwrap();
    let inst = alias.syntax_mut().lookup_dotted_name("inst").unwrap();
    let ty = alias.environment().get(inst).unwrap().ty;
    let name = alias.syntax_mut().intern_dotted_name("Alias");
    let proof = alias.syntax_mut().mk_const(inst, &[]);
    alias.admit_theorem(name, vec![], ty, proof).unwrap();
    let bytes = emit_olean_module(&alias, &opts).unwrap();
    let arch = OleanArchive::open_single(&bytes).unwrap();
    let ty = arch.constant_at(0).unwrap().type_ptr;
    assert!(
        matches!(arch.read_expr_step(ty).unwrap(), OleanExprStep::ForallE(n, _, _, 3) if arch.format_name(n).unwrap() == "inst")
    );

    let text = format!(
        r#"{TERMS}{{"in":2,"str":{{"pre":0,"str":"inst"}}}}
{{"ie":7,"forallE":{{"binderInfo":"instImplicit","body":3,"name":2,"type":0}}}}
{{"ie":8,"lam":{{"name":2,"type":0,"body":5,"binderInfo":"instImplicit"}}}}
{{"thm":{{"name":2,"type":7,"value":8}}}}
{{"in":3,"str":{{"pre":0,"str":"Q"}}}}
{{"ie":9,"forallE":{{"name":3,"type":0,"body":3,"binderInfo":"implicit"}}}}
{{"ie":10,"lam":{{"binderInfo":"implicit","body":5,"name":3,"type":0}}}}
{{"thm":{{"name":3,"type":9,"value":10}}}}"#
    );
    // Exercise both the normal scanner and the sequential bulk fast path.
    for input in [text.clone(), format!("{}{}", "\n".repeat(65536), text)] {
        let module = CheckedModule::from_ndjson_cone(input.as_bytes(), &policy(&[], &[])).unwrap();
        check(
            &emit_olean_module(&module, &opts).unwrap(),
            &[("inst", InstImplicit), ("Q", Implicit)],
        );
    }
}

#[test]
fn checked_admission_rejects_open_and_missing_bodies() {
    let mut env = Environment::new();
    let type0 = env.exprs.mk_sort(&env.levels, LEVEL_ONE);
    let open = env.exprs.mk_bvar(0);
    let n = name(&mut env, "Invalid");
    let mut module = CheckedModule::with_syntax(env.names, env.levels, env.exprs);
    assert!(
        module
            .admit_opaque(n, Vec::new(), type0, open, Safety::Safe)
            .is_err()
    );
    assert!(module.admit_decl(info(n, type0, DeclKind::Opaque)).is_err());
    let missing = DeclKind::Def {
        value: None,
        reducibility: Reducibility::Opaque,
    };
    assert!(module.admit_decl(info(n, type0, missing)).is_err());
    assert!(module.environment().is_empty());
}

#[test]
fn reexports_native_lean_fixture_and_audits_independent_statement() {
    let scratch = Scratch::new();
    let opts = policy(&["PropId"], &[]);
    let module = CheckedModule::from_artifact_path(Path::new(LEAN_FIXTURE), &[], &opts).unwrap();
    let out = scratch.path("Native.olean");
    write_olean_path(&out, &module, &OleanEmitOptions::default()).unwrap();
    ClaimSet::from_path(Path::new(CLAIM), &[], &opts)
        .unwrap()
        .check_path(&out, &[])
        .unwrap();
    let mut env = Environment::new();
    let original = decode_olean_path_decls(Path::new(LEAN_FIXTURE), &mut env).unwrap();
    let emitted = decode_olean_path_decls(&out, &mut env).unwrap();
    assert!(!original.is_empty());
    assert_eq!(original.len(), emitted.len());
    for (info, body) in original {
        let (candidate, value) = emitted.iter().find(|(c, _)| c.name == info.name).unwrap();
        assert_eq!(info.level_params, candidate.level_params);
        assert_eq!(info.safety, candidate.safety);
        assert_eq!(
            std::mem::discriminant(&info.kind),
            std::mem::discriminant(&candidate.kind)
        );
        assert!(env.exprs.struct_eq(info.ty, candidate.ty));
        assert!(match (body, value) {
            (Some(a), Some(b)) => env.exprs.struct_eq(a, *b),
            (None, None) => true,
            _ => false,
        });
    }

    // The reference decoder ignores computed fields. Compare the raw values with
    // Lean's fixture as a separate oracle for native Name and Expr hashing.
    let theorem_scalars = |bytes: &[u8]| {
        let arch = OleanArchive::open_single(bytes).unwrap();
        let base = arch.header().base_addr;
        let entry = (0..arch.constants_len().unwrap())
            .map(|i| arch.constant_at(i).unwrap())
            .find(|c| matches!(c.kind, OleanConstKind::Theorem { .. }))
            .unwrap();
        let OleanConstKind::Theorem { value_ptr, .. } = entry.kind else {
            unreachable!()
        };
        [entry.name_ptr, entry.type_ptr, value_ptr].map(|ptr| {
            let off = (ptr - base) as usize;
            let fields = usize::from(bytes[off + 6]);
            let start = off + 8 + 8 * fields;
            u64::from_le_bytes(bytes[start..start + 8].try_into().unwrap())
        })
    };
    assert_eq!(
        theorem_scalars(&std::fs::read(LEAN_FIXTURE).unwrap()),
        theorem_scalars(&std::fs::read(out).unwrap())
    );
}
