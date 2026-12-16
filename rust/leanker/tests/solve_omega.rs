// SPDX-License-Identifier: BSD-2-Clause
//! Kernel-certified discrete integer omega solver tests.
#[path = "support/omega.rs"]
mod common;
use common::build_algebraic_test_env;
use leanker::solve::{HypEntry, prove_omega};

#[test]
fn omega_proves_nat_lt_one_implies_zero() {
    let mut env = build_algebraic_test_env();
    env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        let nat = tc.tc.mk_const(tc.tc.env.wk.nat, &[]);
        let zero = tc.tc.mk_const(tc.tc.env.wk.nat_zero, &[]);
        let succ = tc.tc.mk_const(tc.tc.env.wk.nat_succ, &[]);
        let one = tc.tc.exprs.mk_app(succ, zero);
        let (_, x) = tc.push_binder_open(nat, None);
        let lt = tc.tc.mk_const(
            leanker::syntax::lookup_dotted_name(&tc.tc.env.names, "Nat.lt").unwrap(),
            &[],
        );
        let hty = tc.tc.exprs.mk_app_many(lt, &[x, one]);
        let (_, h) = tc.push_binder_open(hty, None);
        let eq = tc.tc.mk_const(
            leanker::syntax::lookup_dotted_name(&tc.tc.env.names, "Eq").unwrap(),
            &[leanker::syntax::LEVEL_ONE],
        );
        let goal = tc.tc.exprs.mk_app_many(eq, &[nat, x, zero]);
        let hyps = [HypEntry {
            name: None,
            expr: h,
            ty: hty,
        }];
        let proof = prove_omega(tc, goal, &hyps).expect("omega proves x < 1 implies x = 0");
        let proof_open = tc.open_bvars(proof);
        let inferred = tc.infer_open(proof_open).expect("proof typechecks");
        let goal_open = tc.open_bvars(goal);
        assert!(
            tc.is_def_eq_open(inferred, goal_open)
                .expect("conversion succeeds")
        );
    });
}

#[test]
fn omega_refutes_discrete_gap() {
    let mut env = build_algebraic_test_env();
    env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        let nat = tc.tc.mk_const(tc.tc.env.wk.nat, &[]);
        let zero = tc.tc.mk_const(tc.tc.env.wk.nat_zero, &[]);
        let succ = tc.tc.mk_const(tc.tc.env.wk.nat_succ, &[]);
        let one = tc.tc.exprs.mk_app(succ, zero);
        let (_, a) = tc.push_binder_open(nat, None);
        let (_, b) = tc.push_binder_open(nat, None);
        let lt = tc.tc.mk_const(
            leanker::syntax::lookup_dotted_name(&tc.tc.env.names, "Nat.lt").unwrap(),
            &[],
        );
        let h1ty = tc.tc.exprs.mk_app_many(lt, &[a, b]);
        let (_, h1) = tc.push_binder_open(h1ty, None);
        let add = tc.tc.mk_const(
            leanker::syntax::lookup_dotted_name(&tc.tc.env.names, "Nat.add").unwrap(),
            &[],
        );
        let a1 = tc.tc.exprs.mk_app_many(add, &[a, one]);
        let h2ty = tc.tc.exprs.mk_app_many(lt, &[b, a1]);
        let (_, h2) = tc.push_binder_open(h2ty, None);
        let false_ty = tc.tc.mk_const(
            leanker::syntax::lookup_dotted_name(&tc.tc.env.names, "False").unwrap(),
            &[],
        );
        let hyps = [
            HypEntry {
                name: None,
                expr: h1,
                ty: h1ty,
            },
            HypEntry {
                name: None,
                expr: h2,
                ty: h2ty,
            },
        ];
        let proof = prove_omega(tc, false_ty, &hyps).expect("omega refutes discrete gap");
        let proof_open = tc.open_bvars(proof);
        let inferred = tc.infer_open(proof_open).expect("proof typechecks");
        assert!(
            tc.is_def_eq_open(inferred, false_ty)
                .expect("conversion succeeds")
        );
    });
}
