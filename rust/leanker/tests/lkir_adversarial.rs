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
fn deep_models_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: u32 = 10_000;
            let check = |f: LkFnDecl| {
                let m = module(f);
                assert_ne!(claim_digest(&m), iface_digest(&m));
                match verify_lkir_module(&m) {
                    Ok(report) => assert_eq!(report.theorems.len(), 1),
                    Err(reject) => assert_eq!(reject, LkReject::TypeError),
                }
            };
            verify(function("ordinary", NatLit(1))).unwrap();
            // Source depth alone is not grounds for rejection: these lets
            // lower to a single literal.
            let mut value = NatLit(1);
            for _ in 0..DEPTH {
                value = LkExpr::Let {
                    var: VarId(0),
                    value: Box::new(value),
                    body: Box::new(Var(VarId(0))),
                };
            }
            verify(function("lets", value)).unwrap();
            let mut sum = Var(VarId(0));
            for _ in 0..DEPTH {
                sum = bin(Add, sum, NatLit(1));
            }
            let mut f = function("sum", sum);
            f.params.push((VarId(0), Nat));
            check(f);

            let mut f = function("branches", NatLit(0));
            let mut body = LkBody(vec![]);
            for i in 0..DEPTH {
                f.expected_sites.insert(SiteId(i));
                body = LkBody(vec![LkStmt::If {
                    site: SiteId(i),
                    cond: LkExpr::BoolLit(true),
                    then_br: body,
                    else_br: LkBody(vec![]),
                }]);
            }
            body.0.append(&mut f.body.0);
            f.body = body;
            analyze(&f).unwrap();
            check(f);

            let mut f = function("types", NatLit(0));
            for _ in 0..DEPTH {
                f.ret_ty = Pair(Box::new(Nat), Box::new(f.ret_ty));
            }
            check(f);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn growing_branch_scopes_and_owners() {
    use LkStmt::*;
    const DEPTH: u32 = 10_000;
    let mut f = function("growing", NatLit(0));
    // Partial models still check every statement, but need not admit a
    // 10,000-deep conditional as one kernel term.
    f.partial = true;
    f.expected_sites = (0..4 * DEPTH).map(SiteId).collect();
    let mut body = LkBody(vec![]);
    for i in 0..DEPTH {
        body = LkBody(vec![
            Let {
                site: SiteId(4 * i),
                dst: VarId(i),
                ty: Nat,
                value: NatLit(i.into()),
            },
            AcquireCap {
                site: SiteId(4 * i + 1),
                cap_tag: "file".into(),
                dst: CapId(i),
            },
            If {
                site: SiteId(4 * i + 2),
                cond: bin(Beq, Var(VarId(i)), NatLit(0)),
                then_br: body,
                else_br: LkBody(vec![]),
            },
            ReleaseCap {
                site: SiteId(4 * i + 3),
                src: CapId(i),
            },
        ]);
    }
    body.0.append(&mut f.body.0);
    f.body = body;
    let report = verify(f).unwrap();
    assert_eq!(report.receipts["growing"].covered.len(), 4 * DEPTH as usize);
}

#[test]
fn nested_early_returns_keep_the_surviving_owners() {
    use LkStmt::*;
    for size in [500, 2_000] {
        for order in 0..3 {
            let mut f = function("earlyReturns", NatLit(0));
            f.expected_sites = (0..3 * size).map(SiteId).collect();
            f.expected_exits = (0..=size).map(ExitId).collect();
            let mut body = LkBody(
                (0..size)
                    .map(|i| AcquireCap {
                        site: SiteId(size + i),
                        cap_tag: "file".into(),
                        dst: CapId(i),
                    })
                    .collect(),
            );
            for i in 0..size {
                let returning = LkBody(vec![Return {
                    exit: ExitId(i + 1),
                    value: NatLit(0),
                    caps: vec![],
                }]);
                let (then_br, else_br) = if order == 1 || (order == 2 && i % 2 == 0) {
                    (body, returning)
                } else {
                    (returning, body)
                };
                body = LkBody(vec![If {
                    site: SiteId(i),
                    cond: LkExpr::BoolLit(true),
                    then_br,
                    else_br,
                }]);
            }
            body.0.extend((0..size).map(|i| ReleaseCap {
                site: SiteId(2 * size + i),
                src: CapId(i),
            }));
            body.0.append(&mut f.body.0);
            f.body = body;

            let receipt = analyze(&f).unwrap();
            assert_eq!(receipt.covered, f.expected_sites);
            assert!(receipt.unsupported.is_empty());
            assert!(receipt.live_on_exit.keys().copied().eq(f.expected_exits));
            assert!(receipt.live_on_exit.values().all(|live| live.is_empty()));
        }
    }
    // Continuing arms with differing deltas and loops altering ownership still fail.
    let mut mismatch = function("armMismatch", NatLit(0));
    mismatch.expected_sites = [SiteId(0), SiteId(1)].into();
    mismatch.body = LkBody(vec![
        If {
            site: SiteId(0),
            cond: LkExpr::BoolLit(true),
            then_br: LkBody(vec![AcquireCap {
                site: SiteId(1),
                cap_tag: "file".into(),
                dst: CapId(0),
            }]),
            else_br: LkBody(vec![]),
        },
        returns(NatLit(0)),
    ]);
    assert_eq!(analyze(&mismatch).unwrap_err(), LkReject::CapMismatch);
}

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

#[test]
fn linarith_preserves_shared_doublings_and_checks_overflow() {
    let bound = |depth: u32| {
        let x = VarId(0);
        let mut sum = Var(VarId(depth));
        for i in (1..=depth).rev() {
            let v = VarId(i - 1);
            sum = LkExpr::Let {
                var: VarId(i),
                value: Box::new(bin(Add, Var(v), Var(v))),
                body: Box::new(sum),
            };
        }
        let mut f = function("bounded", Var(x));
        f.params.push((x, Nat));
        f.requires.push(bin(Le, sum, NatLit(1)));
        f.ensures.push(bin(Le, Var(x), NatLit(1)));
        f.proofs.push(derivation(Tactic::Linarith));
        f
    };
    for n in [1, 3, 30] {
        verify(bound(n)).unwrap();
    }
    assert_eq!(verify(bound(127)).unwrap_err(), LkReject::ProofFailed);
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
fn declared_edges_must_be_used_by_the_synthesized_term() {
    use Tactic::*;
    let mut f = function("cuts", NatLit(1));
    let goal = eq(LkExpr::Result, NatLit(1));
    f.ensures.push(goal.clone());
    let unrelated = eq(NatLit(2), NatLit(2));
    for tactic in [Refl, Decide, Omega, Simp, Ring, Linarith] {
        f.proofs = vec![derivation(tactic)];
        verify(f.clone()).unwrap();
        let mut d = have(unrelated.clone(), Refl);
        d.steps[1] = ProofStep::Tactic {
            tactic,
            dependencies: vec![0],
        };
        f.proofs = vec![d];
        assert_eq!(
            verify(f.clone()).unwrap_err(),
            LkReject::ProofFailed,
            "{tactic:?}"
        );
    }

    f.proofs = vec![have(goal.clone(), Refl)];
    verify(f.clone()).unwrap();
    let d = &mut f.proofs[0];
    d.steps.insert(
        1,
        ProofStep::Have {
            proposition: unrelated,
            tactic: Refl,
            dependencies: vec![],
        },
    );
    d.conclusion = 2;
    d.steps[2] = ProofStep::Tactic {
        tactic: Assumption,
        dependencies: vec![0, 1],
    };
    assert_eq!(verify(f.clone()).unwrap_err(), LkReject::ProofFailed);
    // Identical proofs must not make both locals look used.
    f.proofs[0].steps[1] = ProofStep::Have {
        proposition: goal.clone(),
        tactic: Refl,
        dependencies: vec![],
    };
    assert_eq!(verify(f.clone()).unwrap_err(), LkReject::ProofFailed);
    f.proofs[0].steps[1] = ProofStep::Have {
        proposition: goal,
        tactic: Assumption,
        dependencies: vec![0],
    };
    f.proofs[0].steps[2] = ProofStep::Tactic {
        tactic: Assumption,
        dependencies: vec![1],
    };
    verify(f).unwrap();
}

#[test]
fn linarith_can_use_a_derived_bound_inside_its_certificate() {
    let x = VarId(0);
    let mut f = function("prefix", Var(x));
    f.params.push((x, Nat));
    f.requires.push(bin(Le, Var(x), NatLit(1)));
    f.ensures.push(bin(Le, Var(x), NatLit(2)));
    let stronger = bin(Le, bin(Add, Var(x), NatLit(1)), NatLit(2));
    let mut d = have(stronger, Tactic::Decide);
    d.steps[1] = ProofStep::Tactic {
        tactic: Tactic::Linarith,
        dependencies: vec![0],
    };
    f.proofs.push(d);
    verify(f).unwrap();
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
