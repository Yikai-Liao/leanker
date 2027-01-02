// SPDX-License-Identifier: BSD-2-Clause

//! Negative controls and regression cases for the model verifier.

mod lkir_support;
use leanker::io::prelude::build_core_prelude;
use leanker::lkir::{
    BinOp::*,
    LkExpr::{NatLit, Old, Var},
    LkTy::*,
    *,
};
use leanker::syntax::{intern_dotted_name, lookup_policy_name};
use leanker::{
    BinderInfo::Default as BI, ConstantInfo, DeclKind, ImporterSession, Reducibility, Safety,
    add_decl_checked,
};
use lkir_support::*;

#[test]
fn shared_pair_lets_do_not_expand_inferred_types() {
    let mut e = Var(VarId(30));
    for _ in 0..30 {
        e = LkExpr::Proj {
            pair: Box::new(e),
            second: true,
        };
    }
    for i in (1..=30).rev() {
        let x = Var(VarId(i - 1));
        e = LkExpr::Let {
            var: VarId(i),
            value: Box::new(LkExpr::Pair(Box::new(x.clone()), Box::new(x))),
            body: Box::new(e),
        };
    }
    let mut f = function("deep", e);
    f.params.push((VarId(0), Nat));
    f.ensures.push(eq(LkExpr::Result, Old(VarId(0))));
    f.proofs.push(derivation(Tactic::Refl));
    verify(f).unwrap();
}

fn have(proposition: LkExpr, tactic: Tactic) -> Derivation {
    Derivation {
        steps: vec![
            ProofStep::Have {
                proposition,
                tactic,
                dependencies: vec![],
            },
            ProofStep::Tactic {
                tactic: Tactic::Assumption,
                dependencies: vec![0],
            },
        ],
        conclusion: 1,
    }
}

#[test]
fn pointwise_refinement_and_goal_scoped_facts() {
    let x = VarId(3);
    let y = VarId(7);
    let mut f = function("left", bin(Add, NatLit(1), Var(x)));
    f.params.push((x, Nat));
    f.proofs.push(have(
        eq(LkExpr::Result, bin(Add, NatLit(1), Old(x))),
        Tactic::Refl,
    ));
    let mut g = function("right", bin(Add, Var(y), NatLit(1)));
    g.params.push((y, Nat));
    g.requires.push(bin(Le, Var(y), NatLit(20)));
    g.requires.push(bin(Le, NatLit(0), Var(y)));
    g.ensures.push(bin(Le, LkExpr::Result, NatLit(21)));
    g.proofs.push(have(g.ensures[0].clone(), Tactic::Omega));
    g.refines = Some("left".into());
    g.proofs.push(have(
        eq(LkExpr::Result, bin(Add, NatLit(1), Old(y))),
        Tactic::Ring,
    ));
    let mut m = LkModule {
        functions: vec![f, g],
    };
    let report = verify_lkir_module(&m).unwrap();
    assert_eq!(report.theorems.len(), 3);
    m.functions[1].proofs[1] = derivation(Tactic::Refl);
    assert_eq!(verify_lkir_module(&m).unwrap_err(), LkReject::ProofFailed);
    m.functions[1].proofs.clear();
    verify_lkir_module(&m).unwrap();
}

#[test]
fn sealed_ndjson_base_survives_both_passes_and_checkpoint_reuse() {
    let mut importer = ImporterSession::new();
    importer.env = build_core_prelude().unwrap();
    importer
        .ingest_ndjson(
            include_bytes!("../../../proofs/prop_id.claim.ndjson"),
            &Default::default(),
        )
        .unwrap();
    let mut env = importer.env;
    let pin = lookup_policy_name(&env.names, "PropId").unwrap();
    let original = env.get(pin).unwrap().ty;
    assert!(original < env.exprs.base_len());
    let _mark = env.checkpoint();
    // Force the size-based worker reset path on a dirty importer overlay.
    for i in 0..180_000 {
        env.exprs.mk_fvar(i);
    }
    assert!(env.exprs.overlay_bytes() >= 4 * 1024 * 1024);
    let mut f = function("afterImport", bin(Add, NatLit(40), NatLit(2)));
    f.ensures.push(eq(LkExpr::Result, NatLit(42)));
    let allowed = ["PropId".into()];
    let report = verify_lkir_module_with_base(env, &allowed, &module(f)).unwrap();
    let mut env = report.env;
    env.exprs.reset_worker_overlay();
    let goal = lookup_policy_name(&env.names, "LkIR.afterImport.ensures0").unwrap();
    assert_eq!(report.theorems, vec![goal]);
    assert_eq!(env.get(pin).unwrap().ty, original);
    let ty = env.get(goal).unwrap().ty;
    assert!(ty < env.exprs.base_len());
    assert_eq!(env.exprs.loose_bvar_range(ty), 0);
    let mark = env.checkpoint();
    env.rollback(&mark);
    // Reuse both the pinned syntax and the canonical arithmetic helpers.
    verify_lkir_module_with_base(env, &allowed, &module(function("again", NatLit(0)))).unwrap();
}

#[test]
fn custom_base_cannot_redefine_mod_as_the_first_argument() {
    let mut base = build_core_prelude().unwrap();
    let n = intern_dotted_name(&mut base.names, "Nat");
    let nat = base.exprs.mk_const(&base.levels, n, &[]);
    let first = base.exprs.mk_bvar(1);
    let inner = base.exprs.mk_lam(0, BI, nat, first);
    let value = base.exprs.mk_lam(0, BI, nat, inner);
    let unary = base.exprs.mk_pi(0, BI, nat, nat);
    let ty = base.exprs.mk_pi(0, BI, nat, unary);
    let name = intern_dotted_name(&mut base.names, "Nat.mod");
    add_decl_checked(
        &mut base,
        ConstantInfo {
            name,
            ty,
            level_params: vec![],
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(value),
                reducibility: Reducibility::Regular(5),
            },
        },
    )
    .unwrap();
    let m = module(function("modulo", bin(Mod, NatLit(9), NatLit(4))));
    assert_eq!(
        verify_lkir_module_with_base(base, &[], &m).unwrap_err(),
        LkReject::AuditFailed
    );
}

#[test]
fn partial_without_loop_has_no_definition_contract_or_callers() {
    let mut f = function("ghost", NatLit(0));
    f.partial = true;
    let base = build_core_prelude().unwrap();
    let count = base.len();
    let r = verify_lkir_module_with_base(base, &[], &module(f.clone())).unwrap();
    assert_eq!(r.env.len(), count);
    assert!(r.theorems.is_empty());
    assert!(r.receipts.contains_key("ghost"));
    for name in ["LkIR.ghost", "Nat.mod"] {
        assert!(
            lookup_policy_name(&r.env.names, name)
                .and_then(|id| r.env.get(id))
                .is_none()
        );
    }
    let call = function(
        "caller",
        LkExpr::Call {
            function: f.name.clone(),
            args: vec![],
        },
    );
    let mut refine = function("refiner", NatLit(0));
    refine.refines = Some(f.name.clone());
    for g in [call, refine] {
        let m = LkModule {
            functions: vec![f.clone(), g],
        };
        assert_eq!(verify_lkir_module(&m).unwrap_err(), LkReject::TypeError);
    }
    f.ensures.push(LkExpr::BoolLit(true));
    assert_eq!(verify(f).unwrap_err(), LkReject::NonTotal);
}

#[test]
fn no_goals_still_requires_a_safe_transparent_base() {
    let mut f = function("partial", NatLit(0));
    f.partial = true;
    let m = module(f);
    let env = add_checked_opaque(build_core_prelude().unwrap(), "bad");
    assert_eq!(
        verify_lkir_module_with_base(env, &[], &m).unwrap_err(),
        LkReject::AuditFailed
    );
    for safety in [Safety::Unsafe, Safety::Partial] {
        let mut env = build_core_prelude().unwrap();
        let name = intern_dotted_name(&mut env.names, "bad");
        let ty = env.exprs.mk_const(
            &env.levels,
            lookup_policy_name(&env.names, "Nat").unwrap(),
            &[],
        );
        let zero = env.exprs.intern_nat(leanker::NatLit::Small(0));
        add_decl_checked(
            &mut env,
            ConstantInfo {
                name,
                ty,
                safety,
                kind: DeclKind::Def {
                    value: Some(zero),
                    reducibility: Reducibility::Abbrev,
                },
                level_params: vec![],
                order_id: 0,
            },
        )
        .unwrap();
        assert_eq!(
            verify_lkir_module_with_base(env, &[], &m).unwrap_err(),
            LkReject::AuditFailed
        );
    }
}

#[test]
fn capability_only_returns_allow_old_but_have_no_result() {
    let x = VarId(8);
    let mut f = function("handBack", NatLit(0));
    f.params = vec![(x, Nat), (VarId(9), Cap("lock".into()))];
    f.ret_ty = Cap("lock".into());
    let give = |value| LkStmt::Return {
        exit: ExitId(0),
        value,
        caps: vec![CapId(9)],
    };
    f.body.0[0] = give(NatLit(0));
    f.ensures.push(eq(Old(x), Var(x)));
    verify(f.clone()).unwrap();
    f.body.0[0] = give(NatLit(1));
    assert_eq!(verify(f.clone()).unwrap_err(), LkReject::TypeError);
    f.body.0[0] = give(NatLit(0));
    f.ensures[0] = eq(LkExpr::Result, NatLit(0));
    assert_eq!(verify(f).unwrap_err(), LkReject::TypeError);
}

#[test]
fn only_single_policy_segments_name_models() {
    for name in ["", "a.b", "two words", "x\n", "x\u{7f}", "x\u{2000}"] {
        assert_eq!(
            verify(function(name, NatLit(0))).unwrap_err(),
            LkReject::TypeError
        );
    }
    let r = verify(function("λ", NatLit(0))).unwrap();
    for name in ["LkIR.λ", "LkIR.λ.equation"] {
        assert!(
            r.env
                .contains(lookup_policy_name(&r.env.names, name).unwrap())
        );
    }
}

#[test]
fn refinement_uses_requires_but_equation_has_no_hypotheses() {
    let x = VarId(1);
    let mut f = function("zero", NatLit(0));
    f.params.push((x, Nat));
    let mut g = function("zeroWhenRequired", Var(x));
    g.params = f.params.clone();
    g.refines = Some("zero".into());
    g.requires.push(eq(Var(x), NatLit(0)));
    g.proofs.push(derivation(Tactic::Assumption));
    let mut m = LkModule {
        functions: vec![f, g],
    };
    verify_lkir_module(&m).unwrap();
    m.functions[1].requires.clear();
    assert_eq!(verify_lkir_module(&m).unwrap_err(), LkReject::ProofFailed);
    let mut f = m.functions.remove(0);
    f.requires.push(eq(Var(x), NatLit(0)));
    f.proofs
        .push(have(f.requires[0].clone(), Tactic::Assumption));
    assert_eq!(verify(f).unwrap_err(), LkReject::ProofFailed);
}

#[test]
fn reject_excessively_nested_explicit_types_before_erasure() {
    let mut f = function("tooDeep", NatLit(0));
    for _ in 0..129 {
        f.ret_ty = Pair(Box::new(Nat), Box::new(f.ret_ty));
    }
    assert_eq!(analyze(&f), Err(LkReject::TypeError));
}

#[test]
fn canonical_digests_pin_both_literal_words_and_script_framing() {
    let mut f = function("id", NatLit((1_u128 << 64) + 42));
    f.proofs.push(derivation(Tactic::Refl));
    let m = module(f);
    let hex = |hash: LkDigest| hash.iter().map(|b| format!("{b:02x}")).collect::<String>();
    assert_eq!(
        hex(claim_digest(&m)),
        "8e60e6495e60c25f004dbc2beafd7adbbc4f640613b08a4b8ee63e0ecde7379c"
    );
    assert_eq!(
        hex(iface_digest(&m)),
        "231946ba0ef1da925d64a25846606f98b28b4e41c57b59283e3603665aa88edb"
    );
}
