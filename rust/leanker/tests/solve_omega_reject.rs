// SPDX-License-Identifier: BSD-2-Clause
//! Rejection cases for the omega solver.
#[path = "support/omega.rs"]
mod common;
use common::build_algebraic_test_env;
use leanker::solve::{HypEntry, prove_omega};

#[test]
fn omega_rejects_unprovable_le_one() {
    let mut env = build_algebraic_test_env();
    env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        let nat = tc.tc.mk_const(tc.tc.env.wk.nat, &[]);
        let zero = tc.tc.mk_const(tc.tc.env.wk.nat_zero, &[]);
        let succ = tc.tc.mk_const(tc.tc.env.wk.nat_succ, &[]);
        let one = tc.tc.exprs.mk_app(succ, zero);
        let (_, x) = tc.push_binder_open(nat, None);
        let le = tc.tc.mk_const(
            leanker::syntax::lookup_dotted_name(&tc.tc.env.names, "Nat.le").unwrap(),
            &[],
        );
        let hty = tc.tc.exprs.mk_app_many(le, &[x, one]);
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
        assert!(prove_omega(tc, goal, &hyps).is_err());
    });
}
