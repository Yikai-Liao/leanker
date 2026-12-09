// SPDX-License-Identifier: BSD-2-Clause

//! Roundtrip tests for bijective name mangling, Python lifting, and CIC lowering.

use leanker::env::{ConstantInfo, DeclKind, Environment, Safety};
use leanker::expr::BinderInfo;
use leanker::io::lift::{ExtractedDecl, lift_decls_to_python};
use leanker::io::mangle::{decode_name, encode_name};
use leanker::lang::compile_module;
use leanker::level::LevelArena;
use leanker::{CheckOptions, ImporterSession};

#[test]
fn mangle_bijection_covers_keywords_math_hygiene_and_dots() {
    let mut env = Environment::new();
    let mut ids = vec![
        0,
        env.names.mk_str(0, ""),
        env.names.mk_str(0, "def"),
        env.names.mk_str(0, "from"),
        env.names.mk_str(0, "lk"),
        env.names.mk_str(0, "_"),
        env.names.mk_str(0, "__a"),
        env.names.mk_str(0, "1leading"),
        env.names.mk_str(0, "a.b"),
        env.names.parse_dotted("a.b"),
        env.names.parse_dotted("New.Main.star_inequality"),
        env.names.parse_dotted("DirichletCharacter.LFunction"),
        env.names.mk_str(0, "ζ'"),
        env.names.mk_str(0, "χ₀"),
        env.names.mk_str(0, "ℂ"),
    ];
    let hyg = env.names.parse_dotted("Main._hyg");
    ids.push(env.names.mk_num(hyg, 8));
    ids.push(env.names.mk_str(hyg, "8"));

    let mut seen_encoded = std::collections::HashSet::new();
    for id in ids {
        let enc = encode_name(&env.names, id);
        assert!(
            seen_encoded.insert(enc.clone()),
            "collision in encode_name: {enc}"
        );
        let dec = decode_name(&mut env.names, &enc).expect("decode_name must succeed");
        assert_eq!(dec, id, "roundtrip mismatch for `{enc}`");
    }
}

#[test]
fn lift_and_compile_roundtrip_with_dag_sharing_and_open_aliases() {
    let seed = br#"{"in":1,"str":{"pre":0,"str":"P"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
"#;
    let mut sess = ImporterSession::new();
    sess.ingest_ndjson(seed, &CheckOptions::default())
        .expect("seed");
    let mut env = sess.env;

    // Build a deep diamond DAG proof of `(Q : Prop) -> Q -> Q` and lift it to Python `lk`.
    let q_id = env.names.mk_str(0, "Q");
    let h_id = env.names.mk_str(0, "h");
    let prop_e = env.exprs.mk_sort(&env.levels, LevelArena::ZERO);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let inner_pi = env.exprs.mk_pi(h_id, BinderInfo::Default, b0, b1);
    let full_ty = env.exprs.mk_pi(q_id, BinderInfo::Default, prop_e, inner_pi);
    let inner_lam = env.exprs.mk_lam(h_id, BinderInfo::Default, b0, b0);
    let full_val = env
        .exprs
        .mk_lam(q_id, BinderInfo::Default, prop_e, inner_lam);

    let thm_name = env.names.parse_dotted("Demo.prop_id");
    let extracted = vec![ExtractedDecl {
        info: ConstantInfo {
            name: thm_name,
            level_params: Vec::new(),
            ty: full_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Theorem,
        },
        value: Some(full_val),
    }];

    let lifted_py = lift_decls_to_python(&env, &extracted);
    let rep = compile_module(&mut env, &lifted_py).expect("lifted Python must compile & verify");
    assert_eq!(rep.compiled_constants, vec!["Demo.prop_id"]);

    // Also test idiomatic HOAS + lexical DagAlias referenced inside deeper lambda binder,
    // plus `lk.requires` and `assert` syntax.
    let idiomatic_py = r#"
from __future__ import annotations
import leanker as lk

@lk.theorem
def hoas_imp_refl(A: lk.prop) -> None:
    lk.requires(h=A)
    alias = h
    sub = lk.lam(lk.prop, lambda _unused: alias)
    assert A, lk.app(sub, A)
"#;
    let rep2 = compile_module(&mut env, idiomatic_py).expect("idiomatic module must verify");
    assert_eq!(rep2.compiled_constants, vec!["hoas_imp_refl"]);

    // Negative soundness check: type-mismatched proof MUST be rejected by `TypeChecker`!
    let bogus_py = r#"
from __future__ import annotations
import leanker as lk

@lk.theorem
def bad_proof(A: lk.prop, B: lk.prop) -> None:
    lk.requires(ha=A)
    assert B, ha
"#;
    assert!(
        compile_module(&mut env, bogus_py).is_err(),
        "kernel TypeChecker must reject invalid proof"
    );
}
