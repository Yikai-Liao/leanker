// SPDX-License-Identifier: BSD-2-Clause
//! End-to-end tests for the decide reflection solver.
#![forbid(unsafe_code)]

use leanker::induct::{RawCtor, RawIndType, declare_inductive};
use leanker::solve::prove_decide;
use leanker::{BinderInfo, ConstantInfo, DeclKind, Environment, Safety};

fn env() -> Environment {
    let mut e = Environment::new();
    let prop = e.exprs.mk_sort(&e.levels, leanker::syntax::LEVEL_ZERO);
    let type0 = e.exprs.mk_sort(&e.levels, leanker::syntax::LEVEL_ONE);
    let false_id = leanker::syntax::intern_dotted_name(&mut e.names, "False");
    declare_inductive(
        &mut e,
        vec![RawIndType {
            name: false_id,
            level_params: vec![],
            ty: prop,
            num_params: 0,
            num_indices: 0,
            all: vec![false_id],
            ctors: vec![],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![],
    )
    .unwrap();
    let true_id = leanker::syntax::intern_dotted_name(&mut e.names, "True");
    let true_intro = leanker::syntax::intern_dotted_name(&mut e.names, "True.intro");
    let true_c = e.exprs.mk_const(&e.levels, true_id, &[]);
    declare_inductive(
        &mut e,
        vec![RawIndType {
            name: true_id,
            level_params: vec![],
            ty: prop,
            num_params: 0,
            num_indices: 0,
            all: vec![true_id],
            ctors: vec![true_intro],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![RawCtor {
            name: true_intro,
            level_params: vec![],
            ty: true_c,
            induct: true_id,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            unsafe_decl: false,
        }],
    )
    .unwrap();
    let nat = e.exprs.mk_const(&e.levels, e.wk.nat, &[]);
    let nat_id = e.wk.nat;
    let zero_id = e.wk.nat_zero;
    let succ_id = e.wk.nat_succ;
    let succ_ty = e.exprs.mk_pi(0, BinderInfo::Default, nat, nat);
    declare_inductive(
        &mut e,
        vec![RawIndType {
            name: nat_id,
            level_params: vec![],
            ty: type0,
            num_params: 0,
            num_indices: 0,
            all: vec![nat_id],
            ctors: vec![zero_id, succ_id],
            num_nested: 0,
            is_rec: true,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![
            RawCtor {
                name: zero_id,
                level_params: vec![],
                ty: nat,
                induct: nat_id,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                unsafe_decl: false,
            },
            RawCtor {
                name: succ_id,
                level_params: vec![],
                ty: succ_ty,
                induct: nat_id,
                cidx: 1,
                num_params: 0,
                num_fields: 1,
                unsafe_decl: false,
            },
        ],
    )
    .unwrap();
    let b0 = e.exprs.mk_bvar(0);
    let b1 = e.exprs.mk_bvar(1);
    let b2 = e.exprs.mk_bvar(2);
    let u_nm = leanker::syntax::intern_dotted_name(&mut e.names, "u");
    let u = leanker::syntax::intern_level_param(&mut e.levels, u_nm);
    let sort_u = e.exprs.mk_sort(&e.levels, u);
    let eq = leanker::syntax::intern_dotted_name(&mut e.names, "Eq");
    let refl = leanker::syntax::intern_dotted_name(&mut e.names, "Eq.refl");
    let eq3 = e.exprs.mk_pi(0, BinderInfo::Default, b1, prop);
    let eq2 = e.exprs.mk_pi(0, BinderInfo::Default, b0, eq3);
    let eq_ty = e.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, eq2);
    let eq_c = e.exprs.mk_const(&e.levels, eq, &[u]);
    let refl_ret = e.exprs.mk_app_many(eq_c, &[b1, b0, b0]);
    let refl_in = e.exprs.mk_pi(0, BinderInfo::Default, b0, refl_ret);
    let refl_ty = e.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, refl_in);
    declare_inductive(
        &mut e,
        vec![RawIndType {
            name: eq,
            level_params: vec![u_nm],
            ty: eq_ty,
            num_params: 2,
            num_indices: 1,
            all: vec![eq],
            ctors: vec![refl],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![RawCtor {
            name: refl,
            level_params: vec![u_nm],
            ty: refl_ty,
            induct: eq,
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            unsafe_decl: false,
        }],
    )
    .unwrap();
    let not_id = leanker::syntax::intern_dotted_name(&mut e.names, "Not");
    let false_c = e.exprs.mk_const(&e.levels, false_id, &[]);
    let not_ty = e.exprs.mk_pi(0, BinderInfo::Default, prop, prop);
    let not_body = e.exprs.mk_pi(0, BinderInfo::Default, b0, false_c);
    let not_val = e.exprs.mk_lam(0, BinderInfo::Default, prop, not_body);
    leanker::add_decl_checked(
        &mut e,
        ConstantInfo {
            name: not_id,
            level_params: vec![],
            ty: not_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(not_val),
                reducibility: leanker::Reducibility::Abbrev,
            },
        },
    )
    .unwrap();
    let bool_id = leanker::syntax::intern_dotted_name(&mut e.names, "Bool");
    let bool_false = leanker::syntax::intern_dotted_name(&mut e.names, "Bool.false");
    let bool_c = e.exprs.mk_const(&e.levels, bool_id, &[]);
    declare_inductive(
        &mut e,
        vec![RawIndType {
            name: bool_id,
            level_params: vec![],
            ty: type0,
            num_params: 0,
            num_indices: 0,
            all: vec![bool_id],
            ctors: vec![bool_false],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![RawCtor {
            name: bool_false,
            level_params: vec![],
            ty: bool_c,
            induct: bool_id,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            unsafe_decl: false,
        }],
    )
    .unwrap();
    let beq_id = leanker::syntax::intern_dotted_name(&mut e.names, "Nat.beq");
    let beq_inner = e.exprs.mk_pi(0, BinderInfo::Default, nat, bool_c);
    let beq_ty = e.exprs.mk_pi(0, BinderInfo::Default, nat, beq_inner);
    let bfalse = e.exprs.mk_const(&e.levels, bool_false, &[]);
    let beq_inner_val = e.exprs.mk_lam(0, BinderInfo::Default, nat, bfalse);
    let beq_val = e.exprs.mk_lam(0, BinderInfo::Default, nat, beq_inner_val);
    leanker::add_decl_checked(
        &mut e,
        ConstantInfo {
            name: beq_id,
            level_params: vec![],
            ty: beq_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(beq_val),
                reducibility: leanker::Reducibility::Abbrev,
            },
        },
    )
    .unwrap();
    let lemma = leanker::syntax::intern_dotted_name(&mut e.names, "Nat.ne_of_beq_eq_false");
    let eq1 = e
        .exprs
        .mk_const(&e.levels, eq, &[leanker::syntax::LEVEL_ONE]);
    let beq_c = e.exprs.mk_const(&e.levels, beq_id, &[]);
    let not_c = e.exprs.mk_const(&e.levels, not_id, &[]);
    // Under (a : Nat) (b : Nat): a = b1, b = b0
    let beq_ab = e.exprs.mk_app_many(beq_c, &[b1, b0]);
    let h_dom = e.exprs.mk_app_many(eq1, &[bool_c, beq_ab, bfalse]);
    // Under (a : Nat) (b : Nat) (h : h_dom): a = b2, b = b1
    let eq_ab = e.exprs.mk_app_many(eq1, &[nat, b2, b1]);
    let cod = e.exprs.mk_app(not_c, eq_ab);
    let p2 = e.exprs.mk_pi(0, BinderInfo::Default, h_dom, cod);
    let p1 = e.exprs.mk_pi(0, BinderInfo::Default, nat, p2);
    let lemma_ty = e.exprs.mk_pi(0, BinderInfo::Default, nat, p1);
    leanker::add_decl_checked(
        &mut e,
        ConstantInfo {
            name: lemma,
            level_params: vec![],
            ty: lemma_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Axiom,
        },
    )
    .unwrap();
    let _ = (b2,);
    e
}

#[test]
fn decide_skips_open_machine_bounds_but_keeps_reflexivity() {
    use leanker::syntax::{LEVEL_ONE, NatLit, lookup_dotted_name};
    let mut env = leanker::io::prelude::build_core_prelude().unwrap();
    let mut constant = |s: &str, levels: &[u32]| {
        let name = lookup_dotted_name(&env.names, s).unwrap();
        env.exprs.mk_const(&env.levels, name, levels)
    };
    let nat = constant("Nat", &[]);
    let bool_ty = constant("Bool", &[]);
    let tt = constant("Bool.true", &[]);
    let eq = constant("Eq", &[LEVEL_ONE]);
    let not = constant("Not", &[]);
    let [le, lt, ble, blt, sub] =
        ["Nat.le", "Nat.lt", "Nat.ble", "Nat.blt", "Nat.sub"].map(|s| constant(s, &[]));
    let x = env.exprs.mk_bvar(0);
    let max = env.exprs.intern_nat(NatLit::Small(u64::MAX));
    let [le, lt, ble, blt, diff] =
        [le, lt, ble, blt, sub].map(|op| env.exprs.mk_app_many(op, &[x, max]));
    let [ble, blt] = [ble, blt].map(|op| env.exprs.mk_app_many(eq, &[bool_ty, op, tt]));
    let diff_eq = env.exprs.mk_app_many(eq, &[nat, diff, max]);
    let diff_ne = env.exprs.mk_app(not, diff_eq);
    let refl = env.exprs.mk_app_many(eq, &[nat, diff, diff]);
    env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        tc.push_binder_open(nat, None);
        for goal in [le, lt, ble, blt, diff_eq, diff_ne] {
            let err = prove_decide(tc, &[], goal).unwrap_err();
            assert_eq!(
                err.to_string(),
                "equality is not decidable by kernel reduction"
            );
        }
        prove_decide(tc, &[], refl).expect("identical sides do not need unfolding");
        tc.pop_binder();
    });
}

#[test]
fn decide_certifies_ground_goals() {
    let mut e = env();
    let nat = e.exprs.mk_const(&e.levels, e.wk.nat, &[]);
    let zero = e.exprs.mk_const(&e.levels, e.wk.nat_zero, &[]);
    let succ = e.exprs.mk_const(&e.levels, e.wk.nat_succ, &[]);
    let one = e.exprs.mk_app(succ, zero);
    let two = e.exprs.mk_app(succ, one);
    let eq = e.exprs.mk_const(
        &e.levels,
        leanker::syntax::intern_dotted_name(&mut e.names, "Eq"),
        &[leanker::syntax::LEVEL_ONE],
    );
    let eq22 = e.exprs.mk_app_many(eq, &[nat, two, two]);
    let eq01 = e.exprs.mk_app_many(eq, &[nat, zero, one]);
    let true_goal = e.exprs.mk_const(
        &e.levels,
        leanker::syntax::intern_dotted_name(&mut e.names, "True"),
        &[],
    );
    let not = e.exprs.mk_const(
        &e.levels,
        leanker::syntax::intern_dotted_name(&mut e.names, "Not"),
        &[],
    );
    let diseq = e.exprs.mk_app(not, eq01);
    for goal in [true_goal, eq22, diseq] {
        e.with_scoped_tc(|tc| {
            tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
            let proof = prove_decide(tc, &[], goal).expect("decidable goal");
            tc.tc
                .check_decl_body(goal, proof, true)
                .expect("kernel accepts proof");
        });
    }
    e.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        assert!(prove_decide(tc, &[], eq01).is_err());
    });
}
