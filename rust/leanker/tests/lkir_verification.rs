// SPDX-License-Identifier: BSD-2-Clause

//! Acceptance tests through the public model verifier.

use leanker::io::prelude::build_core_prelude;
use leanker::lkir::BinOp::*;
use leanker::lkir::LkExpr::{NatLit, Old, Var};
use leanker::lkir::LkStmt::*;
use leanker::lkir::LkTy::*;
use leanker::lkir::*;
use leanker::syntax::{LEVEL_ZERO, intern_dotted_name};
use leanker::{ConstantInfo, DeclKind, Safety, add_decl_checked};

mod lkir_support;
use lkir_support::*;

#[test]
fn checked_postcondition_and_refinement() {
    let x = VarId(0);
    let mut f = function("inc", bin(Add, Var(x), NatLit(1)));
    f.params.push((x, Nat));
    f.requires.push(bin(Le, NatLit(2), Var(x)));
    f.ensures
        .push(eq(LkExpr::Result, bin(Add, Old(x), NatLit(1))));
    let mut g = f.clone();
    g.name = "same".into();
    g.refines = Some(f.name.clone());
    let mut m = LkModule {
        functions: vec![f, g],
    };
    let report = verify_lkir_module(&m).unwrap();
    assert!(report.env.axiom_names().is_empty());
    assert_eq!(report.theorems.len(), 3);
    for id in report.theorems {
        assert_eq!(report.env.get(id).unwrap().kind, DeclKind::Theorem);
    }
    m.functions[1].ensures.clear();
    m.functions[1].body = LkBody(vec![returns(Var(x))]);
    assert_eq!(verify_lkir_module(&m).unwrap_err(), LkReject::ProofFailed);
}
#[test]
fn folds_pairs_and_calls() {
    let mut f = function("sum", Var(VarId(2)));
    f.expected_sites.insert(SiteId(1));
    f.body.0.insert(
        0,
        BoundedFold {
            site: SiteId(1),
            dst: VarId(2),
            state_ty: Nat,
            init: NatLit(0),
            steps: NatLit(5),
            acc_var: VarId(0),
            idx_var: VarId(1),
            step_body: bin(Add, Var(VarId(0)), Var(VarId(1))),
        },
    );
    f.ensures.push(eq(LkExpr::Result, NatLit(10)));
    let pair = LkExpr::Pair(
        Box::new(LkExpr::BoolLit(false)),
        Box::new(LkExpr::Call {
            function: "sum".into(),
            args: vec![],
        }),
    );
    let mut g = function(
        "second",
        LkExpr::Proj {
            pair: Box::new(pair),
            second: true,
        },
    );
    g.ensures = f.ensures.clone();
    verify_lkir_module(&LkModule {
        functions: vec![f, g],
    })
    .unwrap();
}
#[test]
fn modular_arithmetic() {
    let mut functions = vec![];
    for (op, a, b, expected) in [
        (BvAdd, 255, 2, 1),
        (BvSub, 0, 1, 255),
        (BvXor, 7, 5, 2),
        (BvAnd, 7, 5, 5),
        (BvOr, 2, 5, 7),
        (BvShl, 129, 1, 2),
        (BvShr, 9, 2, 2),
        (BvAdd, u128::MAX, 1, 0),
    ] {
        let width = if a == u128::MAX { 128 } else { 8 };
        let bv = |val| LkExpr::BvLit { width, val };
        let mut f = function(&format!("{op:?}{width}"), bin(op, bv(a), bv(b)));
        f.ret_ty = BitVec(width);
        f.ensures.push(eq(LkExpr::Result, bv(expected)));
        functions.push(f);
    }
    verify_lkir_module(&LkModule { functions }).unwrap();
}
#[test]
fn linear_inventory() {
    let a = CapId(1);
    let b = CapId(2);
    let mut f = function("cap", NatLit(0));
    f.expected_sites = [SiteId(1), SiteId(2)].into();
    f.body.0 = vec![
        AcquireCap {
            site: SiteId(1),
            cap_tag: "io".into(),
            dst: a,
        },
        TransferCap {
            site: SiteId(2),
            src: a,
            dst: b,
        },
        returns(NatLit(0)),
    ];
    assert_eq!(analyze(&f), Err(LkReject::CapLeak));
    f.ret_ty = Cap("io".into());
    f.body.0[2] = Return {
        exit: ExitId(0),
        value: NatLit(0),
        caps: vec![b],
    };
    let report = verify(f.clone()).unwrap();
    assert_eq!(report.receipts["cap"].live_on_exit[&ExitId(0)], [b].into());
    f.expected_exits.clear();
    assert_eq!(analyze(&f), Err(LkReject::Gap));
    f.body.0.insert(
        2,
        ReleaseCap {
            site: SiteId(3),
            src: a,
        },
    );
    assert_eq!(analyze(&f), Err(LkReject::CapUseAfterMove));
}
#[test]
fn partial_loops_do_not_mint_theorems() {
    let mut f = function("loop", NatLit(0));
    f.body.0.insert(
        0,
        UnboundedLoop {
            site: SiteId(1),
            cond: LkExpr::BoolLit(true),
            body: LkBody(vec![]),
        },
    );
    f.expected_sites.insert(SiteId(1));
    assert_eq!(verify(f.clone()).unwrap_err(), LkReject::NonTotal);
    f.partial = true;
    assert!(verify(f.clone()).unwrap().theorems.is_empty());
    f.ensures.push(LkExpr::BoolLit(false));
    assert_eq!(verify(f).unwrap_err(), LkReject::NonTotal);
}
#[test]
fn reject_bad_types() {
    for width in [0, 1, 128, 129] {
        let ty = BitVec(width);
        let mut f = function("word", Var(VarId(0)));
        f.ret_ty = ty.clone();
        f.params.push((VarId(0), ty));
        match width {
            1 | 128 => {
                verify(f).unwrap();
            }
            _ => assert_eq!(verify(f).unwrap_err(), LkReject::TypeError),
        }
    }
    for ty in [Cap("r".into()), Bool] {
        let mut f = function("bad", Var(VarId(0)));
        f.params.push((VarId(0), ty));
        if matches!(f.params[0].1, Cap(_)) {
            f.body.0.insert(
                0,
                ReleaseCap {
                    site: SiteId(0),
                    src: CapId(0),
                },
            );
            f.expected_sites.insert(SiteId(0));
        }
        assert_eq!(verify(f).unwrap_err(), LkReject::TypeError);
    }
}
#[test]
fn search_identity_and_cuts() {
    let empty = claim_digest(&LkModule { functions: vec![] });
    let hex: String = empty.iter().map(|v| format!("{v:02x}")).collect();
    assert_eq!(
        hex,
        "3b80932227712294324be4c43771f0717cdc3d22afefc17dd68ac1cc544ad802"
    );
    let mut f = function("id", NatLit(1));
    let goal = eq(LkExpr::Result, NatLit(1));
    f.ensures.push(goal.clone());
    let before = module(f.clone());
    let mut d = derivation(Tactic::Assumption);
    d.steps.insert(
        0,
        ProofStep::Have {
            proposition: goal,
            tactic: Tactic::Refl,
            dependencies: vec![],
        },
    );
    d.conclusion = 1;
    f.proofs.push(d);
    assert_eq!(verify(f.clone()).unwrap_err(), LkReject::DeadCut);
    f.proofs[0].steps[1] = ProofStep::Tactic {
        tactic: Tactic::Assumption,
        dependencies: vec![0],
    };
    let report = verify(f.clone()).unwrap();
    assert_eq!(report.claim_digest, claim_digest(&before));
    assert_ne!(report.iface_digest, iface_digest(&before));
    f.ensures[0] = eq(LkExpr::Result, NatLit(2));
    assert_ne!(report.claim_digest, claim_digest(&module(f.clone())));
    assert_eq!(verify(f).unwrap_err(), LkReject::ProofFailed);
}
#[test]
fn explicit_procedures_and_required_hypotheses() {
    let mut f = function("procedures", NatLit(1));
    for tactic in [
        Tactic::Refl,
        Tactic::Decide,
        Tactic::Omega,
        Tactic::Simp,
        Tactic::Ring,
        Tactic::Linarith,
    ] {
        f.ensures.push(eq(LkExpr::Result, NatLit(1)));
        f.proofs.push(derivation(tactic));
    }
    verify(f.clone()).unwrap();
    f.proofs[0] = derivation(Tactic::Assumption);
    assert_eq!(verify(f).unwrap_err(), LkReject::ProofFailed);

    let x = VarId(1);
    let mut bounded = function("bounded", bin(Add, Var(x), NatLit(1)));
    bounded.params.push((x, Nat));
    bounded.requires.push(bin(Le, Var(x), NatLit(254)));
    bounded.ensures.push(bin(Le, LkExpr::Result, NatLit(255)));
    bounded.proofs.push(derivation(Tactic::Omega));
    verify(bounded.clone()).unwrap();
    bounded.requires.clear();
    assert_eq!(verify(bounded).unwrap_err(), LkReject::ProofFailed);
}

#[test]
fn nested_branch_continuation_and_inventory() {
    let mut f = function("branch", NatLit(4));
    f.expected_sites = [SiteId(0), SiteId(1)].into();
    f.expected_exits.insert(ExitId(1));
    let inner = If {
        site: SiteId(1),
        cond: LkExpr::BoolLit(false),
        then_br: LkBody(vec![Return {
            exit: ExitId(1),
            value: NatLit(8),
            caps: vec![],
        }]),
        else_br: LkBody(vec![]),
    };
    f.body.0.insert(
        0,
        If {
            site: SiteId(0),
            cond: LkExpr::BoolLit(true),
            then_br: LkBody(vec![inner]),
            else_br: LkBody(vec![]),
        },
    );
    f.ensures.push(eq(LkExpr::Result, NatLit(4)));
    verify(f.clone()).unwrap();
    f.ensures[0] = eq(LkExpr::Result, NatLit(8));
    assert_eq!(verify(f.clone()).unwrap_err(), LkReject::ProofFailed);
    f.expected_sites.remove(&SiteId(1));
    assert_eq!(analyze(&f), Err(LkReject::Gap));
    f.ensures.clear();
    f.expected_exits = [ExitId(0)].into();
    f.body.0[0] = Let {
        site: SiteId(0),
        dst: VarId(0),
        ty: Nat,
        value: NatLit(0),
    };
    verify(f.clone()).unwrap();
    f.body.0[0] = Unsupported {
        site: SiteId(0),
        reason: "opaque".into(),
    };
    assert_eq!(analyze(&f), Err(LkReject::Gap));
}

#[test]
fn nested_branches_restore_shadowed_bindings() {
    let x = VarId(0);
    let bind = |site, ty, value| Let {
        site: SiteId(site),
        dst: x,
        ty,
        value,
    };
    let mut f = function("shadow", Var(x));
    f.expected_sites = (0..7).map(SiteId).collect();
    f.body.0 = vec![
        bind(0, Nat, NatLit(7)),
        If {
            site: SiteId(1),
            cond: LkExpr::BoolLit(true),
            then_br: LkBody(vec![
                bind(2, Bool, LkExpr::BoolLit(true)),
                If {
                    site: SiteId(3),
                    cond: Var(x),
                    then_br: LkBody(vec![bind(4, Nat, NatLit(3))]),
                    else_br: LkBody(vec![bind(5, Bool, Var(x))]),
                },
                bind(6, Bool, Var(x)),
            ]),
            else_br: LkBody(vec![]),
        },
        returns(Var(x)),
    ];
    f.ensures.push(eq(LkExpr::Result, NatLit(7)));
    verify(f).unwrap();
}

#[test]
fn branch_ownership_must_join() {
    let mut f = function("ownership", NatLit(0));
    f.expected_sites = [SiteId(0), SiteId(1)].into();
    f.params.push((VarId(4), Cap("handle".into())));
    f.body.0.insert(
        0,
        If {
            site: SiteId(0),
            cond: LkExpr::BoolLit(true),
            then_br: LkBody(vec![ReleaseCap {
                site: SiteId(1),
                src: CapId(4),
            }]),
            else_br: LkBody(vec![]),
        },
    );
    assert_eq!(analyze(&f), Err(LkReject::CapMismatch));
    if let If { else_br, .. } = &mut f.body.0[0] {
        else_br.0.push(ReleaseCap {
            site: SiteId(2),
            src: CapId(4),
        });
    }
    f.expected_sites.insert(SiteId(2));
    verify(f).unwrap();
}

#[test]
fn loop_back_edge_and_branch_deltas_must_agree() {
    let mut f = function("edges", NatLit(0));
    f.partial = true;
    f.expected_sites = (0..3).map(SiteId).collect();
    let acquire = |site, tag: &str| AcquireCap {
        site: SiteId(site),
        dst: CapId(0),
        cap_tag: tag.into(),
    };
    let release = ReleaseCap {
        site: SiteId(2),
        src: CapId(0),
    };
    f.body.0 = vec![
        UnboundedLoop {
            site: SiteId(0),
            cond: LkExpr::BoolLit(true),
            body: LkBody(vec![acquire(1, "a")]),
        },
        returns(NatLit(0)),
    ];
    assert_eq!(analyze(&f), Err(LkReject::CapMismatch));
    if let UnboundedLoop { body, .. } = &mut f.body.0[0] {
        body.0.push(release.clone());
    }
    analyze(&f).unwrap();
    f.expected_sites.insert(SiteId(3));
    f.body.0 = vec![
        If {
            site: SiteId(0),
            cond: LkExpr::BoolLit(true),
            then_br: LkBody(vec![acquire(1, "a")]),
            else_br: LkBody(vec![acquire(3, "b")]),
        },
        release,
        returns(NatLit(0)),
    ];
    assert_eq!(analyze(&f), Err(LkReject::CapMismatch));
    if let If { then_br, .. } = &mut f.body.0[0] {
        then_br.0 = vec![returns(NatLit(0))];
    }
    f.expected_sites.remove(&SiteId(1));
    f.expected_exits.insert(ExitId(1));
    if let Return { exit, .. } = &mut f.body.0[2] {
        *exit = ExitId(1);
    }
    analyze(&f).unwrap();
}

#[test]
fn base_policy_is_enforced() {
    let mut base = build_core_prelude().unwrap();
    let name = intern_dotted_name(&mut base.names, "trusted");
    let ty = base.exprs.mk_sort(&base.levels, LEVEL_ZERO);
    add_decl_checked(
        &mut base,
        ConstantInfo {
            name,
            ty,
            level_params: vec![],
            order_id: 0,
            safety: Safety::Safe,
            kind: DeclKind::Axiom,
        },
    )
    .unwrap();
    let m = module(function("zero", NatLit(0)));
    assert_eq!(
        verify_lkir_module_with_base(base.clone(), &[], &m).unwrap_err(),
        LkReject::AxiomPolicy
    );
    assert_eq!(
        verify_lkir_module_with_base(base.clone(), &["sorryAx".into(), "trusted".into()], &m)
            .unwrap_err(),
        LkReject::AxiomPolicy
    );
    verify_lkir_module_with_base(base.clone(), &["trusted".into()], &m).unwrap();

    // Policy permits the base axiom, but ClaimSet cannot pin an opaque body.
    let base = add_checked_opaque(base, "hidden");
    assert_eq!(
        verify_lkir_module_with_base(base, &["trusted".into()], &m).unwrap_err(),
        LkReject::AuditFailed
    );
}

#[test]
fn fold_observes_index_order_and_accumulator_position() {
    let mut f = function("digits", Var(VarId(2)));
    f.expected_sites.insert(SiteId(1));
    f.body.0.insert(
        0,
        BoundedFold {
            site: SiteId(1),
            dst: VarId(2),
            state_ty: Nat,
            init: NatLit(7),
            steps: NatLit(3),
            acc_var: VarId(0),
            idx_var: VarId(1),
            step_body: bin(Add, bin(Mul, Var(VarId(0)), NatLit(10)), Var(VarId(1))),
        },
    );
    f.ensures.push(eq(LkExpr::Result, NatLit(7012)));
    verify(f.clone()).unwrap();
    f.ensures[0] = eq(LkExpr::Result, NatLit(7210));
    assert_eq!(verify(f).unwrap_err(), LkReject::ProofFailed);
}

#[test]
fn unsigned_min_max_compute_both_branches_and_mask_at_entry() {
    let (a, b) = (VarId(0), VarId(1));
    let bv = |val| LkExpr::BvLit { width: 32, val };
    for (name, cmp, yes, no, expected, wrong) in
        [("min", Blt, a, b, 3, 7), ("max", Ble, b, a, 7, 3)]
    {
        let mut f = function(
            name,
            LkExpr::If {
                cond: Box::new(bin(cmp, Var(a), Var(b))),
                then_expr: Box::new(Var(yes)),
                else_expr: Box::new(Var(no)),
            },
        );
        f.params = vec![(a, BitVec(32)), (b, BitVec(32))];
        f.ret_ty = BitVec(32);
        let call = |l, r| LkExpr::Call {
            function: name.into(),
            args: vec![bv(l), bv(r)],
        };
        let mut g = function("example", call(7, 3));
        g.ret_ty = BitVec(32);
        g.ensures = vec![
            eq(LkExpr::Result, bv(expected)),
            eq(call(3, 7), bv(expected)),
            eq(call(4, 4), bv(4)),
        ];
        let mut m = LkModule {
            functions: vec![f, g],
        };
        let report = verify_lkir_module(&m).unwrap();
        // Apply the checked constant to an out-of-range Nat directly. An IR
        // literal would already be masked and could conceal a missing entry mask.
        let env = report.env;
        let id = leanker::syntax::lookup_policy_name(&env.names, &format!("LkIR.{name}")).unwrap();
        let mut tc = leanker::TypeChecker::new(&env);
        tc.prepare_for_decl(env.len() as u32);
        let head = tc.exprs.mk_const(&env.levels, id, &[]);
        let first = tc
            .exprs
            .intern_nat(leanker::NatLit::Small((1u64 << 32) + 3));
        let second = tc.exprs.intern_nat(leanker::NatLit::Small(7));
        let actual = tc.exprs.mk_app_many(head, &[first, second]);
        let want = tc.exprs.intern_nat(leanker::NatLit::Small(expected as u64));
        assert!(tc.is_def_eq(actual, want).unwrap());
        m.functions[1].ensures[0] = eq(LkExpr::Result, bv(wrong));
        assert_eq!(verify_lkir_module(&m).unwrap_err(), LkReject::ProofFailed);
        let LkStmt::Return {
            value: LkExpr::If { cond, .. },
            ..
        } = &mut m.functions[0].body.0[0]
        else {
            unreachable!()
        };
        **cond = bin(Lt, Var(a), Var(b));
        assert_eq!(verify_lkir_module(&m).unwrap_err(), LkReject::TypeError);
    }
}

#[test]
fn computational_equality_and_order_return_booleans() {
    use LkExpr::BoolLit;
    let mut f = function("test", bin(Beq, NatLit(4), NatLit(4)));
    f.ret_ty = Bool;
    f.ensures.push(LkExpr::Result);
    for (op, expected) in [(Beq, true), (Blt, false), (Ble, true)] {
        f.ensures
            .push(eq(bin(op, NatLit(3), NatLit(3)), BoolLit(expected)));
    }
    for a in [true, false] {
        for b in [true, false] {
            f.ensures
                .push(eq(bin(Beq, BoolLit(a), BoolLit(b)), BoolLit(a == b)));
        }
    }
    verify(f.clone()).unwrap();
    f.ensures.push(bin(Blt, BoolLit(false), BoolLit(true)));
    assert_eq!(verify(f).unwrap_err(), LkReject::TypeError);
}

#[test]
fn explicit_solvers_build_nontrivial_certificates() {
    let (x, y) = (VarId(0), VarId(1));
    let mut f = function("bounds", bin(Add, Var(x), Var(y)));
    f.params = vec![(x, Nat), (y, Nat)];
    f.requires = vec![bin(Le, Var(x), NatLit(3)), bin(Le, Var(y), NatLit(4))];
    f.ensures.push(bin(Le, LkExpr::Result, NatLit(7)));
    f.proofs.push(derivation(Tactic::Linarith));
    verify(f.clone()).unwrap();
    f.requires.pop();
    assert_eq!(verify(f).unwrap_err(), LkReject::ProofFailed);

    let mut f = function("congruence", bin(Add, Var(x), NatLit(1)));
    f.params = vec![(x, Nat), (y, Nat)];
    f.requires.push(eq(Var(x), Var(y)));
    f.ensures
        .push(eq(LkExpr::Result, bin(Add, Var(y), NatLit(1))));
    f.proofs.push(derivation(Tactic::Simp));
    verify(f.clone()).unwrap();
    f.proofs[0] = derivation(Tactic::Refl);
    assert_eq!(verify(f).unwrap_err(), LkReject::ProofFailed);

    let mut f = function("decide", Var(x));
    f.params.push((x, Nat));
    f.requires.push(bin(Le, Var(x), NatLit(4)));
    f.ensures.push(bin(Le, LkExpr::Result, NatLit(7)));
    f.proofs.push(derivation(Tactic::Decide));
    verify(f.clone()).unwrap();
    f.ensures[0] = bin(Le, LkExpr::Result, NatLit(2));
    assert_eq!(verify(f).unwrap_err(), LkReject::ProofFailed);
}
