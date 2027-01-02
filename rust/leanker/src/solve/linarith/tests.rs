// SPDX-License-Identifier: BSD-2-Clause

//! Work and storage bounds for DAG linearization, independent of allocator and process RSS.

use super::engine::LinEngine;
use crate::solve::mk_const_open;

#[test]
fn shared_doublings_evaluate_each_node_once() {
    let mut env = crate::io::prelude::build_core_prelude().unwrap();
    env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        let nat = mk_const_open(tc, "Nat", &[]).unwrap();
        let add = mk_const_open(tc, "Nat.add", &[]).unwrap();
        let zero = mk_const_open(tc, "Nat.zero", &[]).unwrap();
        let (_, mut sum) = tc.push_binder_open(nat, None);
        for _ in 0..30 {
            sum = tc.tc.exprs.mk_app_many(add, &[sum, sum]);
        }
        let mut engine = LinEngine::new(tc, nat, &[]).unwrap();
        let (row, offset) = engine.linear_difference(sum, zero).unwrap();
        assert_eq!((row, offset), (vec![1 << 30], 0));
        assert_eq!(engine.evaluated_nodes, 32); // 30 additions, x and zero.
    });
}

#[test]
fn wide_balanced_sum() {
    let mut env = crate::io::prelude::build_core_prelude().unwrap();
    env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        let nat = mk_const_open(tc, "Nat", &[]).unwrap();
        let add = mk_const_open(tc, "Nat.add", &[]).unwrap();
        let zero = mk_const_open(tc, "Nat.zero", &[]).unwrap();
        let vars: Vec<_> = (0..256).map(|_| tc.push_binder_open(nat, None).1).collect();
        // Distinct ordered pairs prevent hash-consing from turning the tree
        // into repeated doublings. Only the variables are shared.
        let mut level: Vec<_> = (0..8192)
            .map(|i| {
                tc.tc
                    .exprs
                    .mk_app_many(add, &[vars[i % 256], vars[i / 256]])
            })
            .collect();
        while level.len() > 1 {
            level = level
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| tc.tc.exprs.mk_app_many(add, pair))
                .collect();
        }
        let mut engine = LinEngine::new(tc, nat, &[]).unwrap();
        let (row, offset) = engine.linear_difference(level[0], zero).unwrap();
        assert_eq!(offset, 0);
        assert_eq!(row.len(), vars.len());
        for (i, var) in vars.iter().enumerate() {
            let col = engine.vars.iter().position(|v| v == var).unwrap();
            assert_eq!(row[col], if i < 32 { 288 } else { 32 });
        }
        // Allow one full sparse form per tree level plus shared leaves,
        // including hash table slack, not one dense vector per addition.
        assert!(engine.peak_slots < 64 * vars.len(), "{}", engine.peak_slots);
    });
}
