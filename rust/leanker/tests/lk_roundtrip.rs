// SPDX-License-Identifier: BSD-2-Clause

//! Roundtrip tests for bijective name mangling, Python lifting, and CIC lowering.

use leanker::BinderInfo;
use leanker::env::{ConstantInfo, DeclKind, Environment, Safety};
use leanker::io::lift::{ExtractedDecl, lift_decls_to_python};
use leanker::io::mangle::{decode_name, encode_name};
use leanker::lang::compile_module;
use leanker::syntax::LEVEL_ZERO;
use leanker::syntax::{mk_bvar, mk_lam, mk_pi, mk_sort};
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
    let prop_e = mk_sort(&mut env.exprs, &env.levels, LEVEL_ZERO);
    let b0 = mk_bvar(&mut env.exprs, 0);
    let b1 = mk_bvar(&mut env.exprs, 1);
    let inner_pi = mk_pi(&mut env.exprs, h_id, BinderInfo::Default, b0, b1);
    let full_ty = mk_pi(&mut env.exprs, q_id, BinderInfo::Default, prop_e, inner_pi);
    let inner_lam = mk_lam(&mut env.exprs, h_id, BinderInfo::Default, b0, b0);
    let full_val = mk_lam(&mut env.exprs, q_id, BinderInfo::Default, prop_e, inner_lam);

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

#[test]
fn level_bank_scratch_merge_imax_overflow_and_memo_table() {
    use leanker::nbe::{
        EMPTY_LEVELS, ID_LEVEL_SUB, LevelSubTable, apply_level_sub, intern_level_slice,
        level_slice, level_slices_eq, mk_level_sub, strip_motive_level,
    };
    use leanker::syntax::{
        ANON_NAME, LEVEL_ONE, LEVEL_ZERO, LevelBank, LevelScratch, LevelView, NameBank,
        check_level_params, intern_level_imax, intern_level_max, intern_level_param,
        intern_level_succ, intern_name_str, level_eq, level_is_zero, level_leq, level_param_mask,
        level_view, merge_level_scratch, rewind_levels, sync_level_scratch_base,
    };

    let mut names = NameBank::new();
    let u_nm = intern_name_str(&mut names, ANON_NAME, "u");
    let v_nm = intern_name_str(&mut names, ANON_NAME, "v");
    let w_nm = intern_name_str(&mut names, ANON_NAME, "w");

    let mut bank = LevelBank::new();
    let mark = bank.mark();
    let u = intern_level_param(&mut bank, u_nm);
    let u_mask = level_param_mask(&bank, u);
    assert_eq!(u_mask, 1);
    rewind_levels(&mut bank, mark);
    assert_eq!(bank.len() as u32, mark.nodes_len());
    // Freed parameter bit slot 0 must be deterministically reused after rewind.
    let v_first = intern_level_param(&mut bank, v_nm);
    assert_eq!(level_param_mask(&bank, v_first), 1);
    rewind_levels(&mut bank, mark);

    let u = intern_level_param(&mut bank, u_nm);
    let mut sc = LevelScratch::new(&bank);
    let v = intern_level_param(&mut (&bank, &mut sc), v_nm);
    let max_uv = intern_level_max(&mut (&bank, &mut sc), u, v);
    let imax_u_max = intern_level_imax(&mut (&bank, &mut sc), u, max_uv);
    let su = intern_level_succ(&mut (&bank, &mut sc), u);
    let imax_su_v = intern_level_imax(&mut (&bank, &mut sc), su, v);
    let s_max_uv = intern_level_succ(&mut (&bank, &mut sc), max_uv);
    let max_su_v = intern_level_max(&mut (&bank, &mut sc), su, v);
    assert!(level_eq(&bank, &mut sc, imax_u_max, max_uv));
    assert!(level_leq(&bank, &mut sc, imax_su_v, s_max_uv));
    assert!(!level_eq(&bank, &mut sc, imax_su_v, max_su_v));
    let imax_u_0 = intern_level_imax(&mut (&bank, &mut sc), u, LEVEL_ZERO);
    assert!(level_is_zero(&bank, &mut sc, imax_u_0));

    // Merge scratch overlay into permanent LevelBank: IDs and masks stay invariant.
    let pre_mask = level_param_mask(&(&bank, &sc), imax_su_v);
    merge_level_scratch(&mut bank, &mut sc);
    assert!(sc.is_empty());
    assert_eq!(level_view(&bank, v), LevelView::Param(v_nm));
    assert_eq!(level_param_mask(&bank, imax_su_v), pre_mask);

    // >63 distinct universe parameters exercise bit-63 overflow exact DAG fallback.
    let mut many_params = Vec::new();
    let mut acc = LEVEL_ZERO;
    for idx in 0..70 {
        let pnm = intern_name_str(&mut names, ANON_NAME, &format!("p{idx}"));
        many_params.push(pnm);
        let pl = intern_level_param(&mut bank, pnm);
        acc = intern_level_max(&mut bank, acc, pl);
    }
    assert!(check_level_params(&bank, acc, &many_params));
    assert!(!check_level_params(&bank, acc, &many_params[..69]));

    // LevelSubTable identity collapse, substitution memoization, and motive stripping.
    let w = intern_level_param(&mut bank, w_nm);
    let mut subs = LevelSubTable::new();
    assert!(level_slice(&subs, EMPTY_LEVELS).is_empty());
    let id_args = intern_level_slice(&mut subs, &[u, v, w]);
    assert_eq!(
        mk_level_sub(&mut subs, &bank, &[u_nm, v_nm, w_nm], id_args),
        ID_LEVEL_SUB
    );
    let concrete_args = intern_level_slice(&mut subs, &[LEVEL_ONE, LEVEL_ZERO]);
    let sub = mk_level_sub(&mut subs, &bank, &[u_nm, v_nm], concrete_args);
    assert_ne!(sub, ID_LEVEL_SUB);
    assert_eq!(
        apply_level_sub(&mut subs, &mut (&bank, &mut sc), sub, imax_su_v),
        LEVEL_ZERO
    );
    let s1 = intern_level_slice(&mut subs, &[imax_u_max]);
    let s2 = intern_level_slice(&mut subs, &[max_uv]);
    assert!(level_slices_eq(&subs, &bank, &mut sc, s1, s2));
    assert_eq!(
        strip_motive_level(&mut subs, id_args, 2),
        Some(intern_level_slice(&mut subs, &[v, w]))
    );
    assert_eq!(strip_motive_level(&mut subs, id_args, 3), Some(id_args));
    assert_eq!(strip_motive_level(&mut subs, id_args, 1), None);

    // Same-length rollback ABA hazard: rewinding LevelBank and re-populating to the identical
    // node count with inverted level meanings must invalidate stale leq_cache verdicts.
    let mut aba_bank = LevelBank::new();
    let aba_mark = aba_bank.mark();
    let a1 = intern_level_param(&mut aba_bank, u_nm);
    let b1 = intern_level_succ(&mut aba_bank, a1);
    let len_before = aba_bank.len();
    let mut aba_sc = LevelScratch::new(&aba_bank);
    assert!(level_leq(&aba_bank, &mut aba_sc, a1, b1));
    rewind_levels(&mut aba_bank, aba_mark);
    // Re-intern at the exact same LevelIds with swapped semantics: slot a1 := 1, slot b1 := Param(u)
    // Wait: slot 1 is already LEVEL_ONE, so intern slot a1 := Param(v), slot b1 := Param(u) (incomparable!).
    let a2 = intern_level_param(&mut aba_bank, v_nm);
    let b2 = intern_level_param(&mut aba_bank, u_nm);
    assert_eq!((a2, b2, aba_bank.len()), (a1, b1, len_before));
    assert!(!level_leq(&aba_bank, &mut aba_sc, a2, b2));
    assert!(!sync_level_scratch_base(&aba_bank, &mut aba_sc));
}
