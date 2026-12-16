//! Tests typed `.pyi` generation and the raw DAG resugar fallback gate.
// SPDX-License-Identifier: BSD-2-Clause
use leanker::env::{ConstantInfo, DeclKind, Environment, Safety};
use leanker::io::lift::ExtractedDecl;
use leanker::io::resugar::{generate_pyi_stubs, lift_decls_surface};
use leanker::syntax::{LEVEL_ZERO, intern_dotted_name};

#[test]
fn typed_stubs_and_raw_fallback_gate() {
    let mut env = Environment::new();
    let nat_name = intern_dotted_name(&mut env.names, "Nat");
    let bool_name = intern_dotted_name(&mut env.names, "Bool");
    let sort = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    for name in [nat_name, bool_name] {
        leanker::add_decl_checked(
            &mut env,
            ConstantInfo {
                name,
                level_params: Vec::new(),
                ty: sort,
                safety: Safety::Safe,
                order_id: 0,
                kind: DeclKind::Axiom,
            },
        )
        .unwrap();
    }
    let nat = env.exprs.mk_const(&env.levels, nat_name, &[]);
    let boolean = env.exprs.mk_const(&env.levels, bool_name, &[]);
    for (name, ty) in [("Demo.nat", nat), ("Demo.bool", boolean)] {
        let n = intern_dotted_name(&mut env.names, name);
        leanker::add_decl_checked(
            &mut env,
            ConstantInfo {
                name: n,
                level_params: Vec::new(),
                ty,
                safety: Safety::Safe,
                order_id: 0,
                kind: DeclKind::Axiom,
            },
        )
        .unwrap();
    }
    let targets = vec!["Demo.nat".into(), "Demo.bool".into()];
    let stub = generate_pyi_stubs(&env, &targets);
    assert!(stub.contains("lk.Nat"));
    assert!(stub.contains("bool"));
    assert!(!stub.contains("Any"));
    let name = intern_dotted_name(&mut env.names, "Demo.raw");
    let sort = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let level = intern_dotted_name(&mut env.names, "u");
    let value = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let info = ConstantInfo {
        name,
        level_params: vec![level],
        ty: sort,
        safety: Safety::Safe,
        order_id: 0,
        kind: DeclKind::Def {
            value: Some(value),
            reducibility: leanker::env::Reducibility::Regular(0),
        },
    };
    let decls = [ExtractedDecl {
        info,
        value: Some(value),
    }];
    assert!(lift_decls_surface(&env, &decls, false).is_err());
    assert!(lift_decls_surface(&env, &decls, true).is_ok());
}
