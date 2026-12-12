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
        leanker::syntax::intern_name_str(&mut env.names, 0, ""),
        leanker::syntax::intern_name_str(&mut env.names, 0, "def"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "from"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "lk"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "_"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "__a"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "1leading"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "a.b"),
        leanker::syntax::intern_dotted_name(&mut env.names, "a.b"),
        leanker::syntax::intern_dotted_name(&mut env.names, "New.Main.star_inequality"),
        leanker::syntax::intern_dotted_name(&mut env.names, "DirichletCharacter.LFunction"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "ζ'"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "χ₀"),
        leanker::syntax::intern_name_str(&mut env.names, 0, "ℂ"),
    ];
    let hyg = leanker::syntax::intern_dotted_name(&mut env.names, "Main._hyg");
    ids.push(leanker::syntax::intern_name_num(&mut env.names, hyg, 8));
    ids.push(leanker::syntax::intern_name_str(&mut env.names, hyg, "8"));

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
    let q_id = leanker::syntax::intern_name_str(&mut env.names, 0, "Q");
    let h_id = leanker::syntax::intern_name_str(&mut env.names, 0, "h");
    let prop_e = env.exprs.mk_sort(&env.levels, LevelArena::ZERO);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let inner_pi = env.exprs.mk_pi(h_id, BinderInfo::Default, b0, b1);
    let full_ty = env.exprs.mk_pi(q_id, BinderInfo::Default, prop_e, inner_pi);
    let inner_lam = env.exprs.mk_lam(h_id, BinderInfo::Default, b0, b0);
    let full_val = env
        .exprs
        .mk_lam(q_id, BinderInfo::Default, prop_e, inner_lam);

    let thm_name = leanker::syntax::intern_dotted_name(&mut env.names, "Demo.prop_id");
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

#[test]
fn name_bank_iterative_format_policy_lookup_and_rewind() {
    use leanker::syntax::{
        ANON_NAME, NameBank, format_name, intern_dotted_name, intern_name_num, intern_name_str,
        lookup_dotted_name, lookup_policy_name, rewind_names,
    };

    let mut bank = NameBank::new();
    assert_eq!(format_name(&bank, ANON_NAME), "[anonymous]");

    // Policy lookup must match strictly non-empty string segments and reject numeric spoofing.
    let nat = intern_name_str(&mut bank, ANON_NAME, "Nat");
    let nat_num = intern_name_num(&mut bank, nat, 0);
    assert_eq!(lookup_dotted_name(&bank, "Nat.0"), Some(nat_num));
    assert_eq!(lookup_policy_name(&bank, "Nat.0"), None);
    assert_eq!(lookup_policy_name(&bank, "Nat..add"), None);
    let nat_str0 = intern_name_str(&mut bank, nat, "0");
    assert_eq!(lookup_policy_name(&bank, "Nat.0"), Some(nat_str0));

    // Tombstone-free rewind and deterministic re-interning.
    let mark = bank.mark();
    let tmp = intern_dotted_name(&mut bank, "Speculative.Branch.Theorem");
    assert_eq!(
        lookup_dotted_name(&bank, "Speculative.Branch.Theorem"),
        Some(tmp)
    );
    rewind_names(&mut bank, mark);
    assert_eq!(
        lookup_dotted_name(&bank, "Speculative.Branch.Theorem"),
        None
    );
    let re = intern_dotted_name(&mut bank, "Speculative.Branch.Theorem");
    assert_eq!(re, tmp);

    // 25,000-deep hierarchical chain must format in O(depth) without recursion stack overflow.
    let mut deep = ANON_NAME;
    for i in 0..25_000u64 {
        deep = if i % 2 == 0 {
            intern_name_str(&mut bank, deep, "seg")
        } else {
            intern_name_num(&mut bank, deep, i)
        };
    }
    let rendered = format_name(&bank, deep);
    assert!(rendered.starts_with("seg.1.seg.3."));
    assert!(rendered.ends_with(".seg.24999"));
}
