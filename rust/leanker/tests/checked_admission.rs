// SPDX-License-Identifier: BSD-2-Clause

//! Tests checked declaration and theorem admission.

use leanker::syntax::{LEVEL_ONE, LEVEL_ZERO, intern_dotted_name};
use leanker::{
    BinderInfo, ConstantInfo, DeclKind, Environment, Reducibility, Safety, add_decl_checked,
    add_theorem_checked,
};

fn named(env: &mut Environment, name: &str) -> u32 {
    intern_dotted_name(&mut env.names, name)
}
fn info(name: u32, ty: u32, kind: DeclKind) -> ConstantInfo {
    ConstantInfo {
        name,
        level_params: vec![],
        ty,
        safety: Safety::Safe,
        order_id: 0,
        kind,
    }
}

#[test]
fn checked_admission_accepts_axiom_definition_and_theorem() {
    let mut env = Environment::new();
    let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let p = named(&mut env, "P");
    add_decl_checked(&mut env, info(p, prop, DeclKind::Axiom)).unwrap();
    let b0 = env.exprs.mk_bvar(0);
    let id_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, prop);
    let id_val = env.exprs.mk_lam(0, BinderInfo::Default, prop, b0);
    let id = named(&mut env, "idProp");
    add_decl_checked(
        &mut env,
        info(
            id,
            id_ty,
            DeclKind::Def {
                value: Some(id_val),
                reducibility: Reducibility::Abbrev,
            },
        ),
    )
    .unwrap();
    let b1 = env.exprs.mk_bvar(1);
    let implication = env.exprs.mk_pi(0, BinderInfo::Default, b0, b1);
    let theorem_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, implication);
    let inner_proof = env.exprs.mk_lam(0, BinderInfo::Default, b0, b0);
    let theorem_proof = env.exprs.mk_lam(0, BinderInfo::Default, prop, inner_proof);
    let theorem = named(&mut env, "identity_proof");
    add_theorem_checked(&mut env, theorem, vec![], theorem_ty, theorem_proof).unwrap();
}

#[test]
fn checked_admission_rejects_bodyless_opaque() {
    let mut env = Environment::new();
    let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let p = env.exprs.mk_bvar(0);
    let impossible = env.exprs.mk_pi(0, BinderInfo::Default, prop, p);
    let name = named(&mut env, "unproved");
    assert!(add_decl_checked(&mut env, info(name, impossible, DeclKind::Opaque)).is_err());
    assert!(env.get(name).is_none());
}

#[test]
fn well_formedness_rejects_free_variables_even_with_cached_summaries() {
    let mut env = Environment::new();
    let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let free = env.exprs.mk_fvar(0);
    let nested = env.exprs.mk_pi(0, BinderInfo::Default, prop, free);
    let mut cache = leanker::syntax::theory::WfCache::new();
    env.sync_wf_cache(&mut cache);
    for expr in [free, nested] {
        assert!(env.check_expr_wf(expr, &[], Safety::Safe).is_err());
        assert!(
            env.check_expr_wf_monotonic(expr, &[], Safety::Safe, u32::MAX, &[], &mut cache)
                .is_err()
        );
    }
}

#[test]
fn well_formedness_rejects_out_of_bounds_expression_ids() {
    let env = Environment::new();
    for invalid in [env.exprs.len() as u32, u32::MAX] {
        assert!(env.check_expr_wf(invalid, &[], Safety::Safe).is_err());
    }
}

#[test]
fn checked_admission_rejects_invalid_declarations_and_theorems() {
    let mut env = Environment::new();
    let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let type0 = env.exprs.mk_sort(&env.levels, LEVEL_ONE);
    let p = named(&mut env, "P");
    add_decl_checked(&mut env, info(p, prop, DeclKind::Axiom)).unwrap();
    let raw = named(&mut env, "rawThm");
    assert!(add_decl_checked(&mut env, info(raw, prop, DeclKind::Theorem)).is_err());
    let p_const = env.exprs.mk_const(&env.levels, p, &[]);
    let bad_body_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, type0);
    let bad_def = info(
        named(&mut env, "badBody"),
        bad_body_ty,
        DeclKind::Def {
            value: Some(p_const),
            reducibility: Reducibility::Abbrev,
        },
    );
    assert!(add_decl_checked(&mut env, bad_def).is_err());
    let missing = named(&mut env, "missing");
    let missing_c = env.exprs.mk_const(&env.levels, missing, &[]);
    let unknown = named(&mut env, "unknown");
    assert!(add_theorem_checked(&mut env, unknown, vec![], prop, missing_c).is_err());
    let loose = env.exprs.mk_bvar(0);
    let loose_name = named(&mut env, "loose");
    assert!(add_theorem_checked(&mut env, loose_name, vec![], prop, loose).is_err());
    let value_proof = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let nonprop = named(&mut env, "notProp");
    assert!(add_theorem_checked(&mut env, nonprop, vec![], type0, value_proof).is_err());
}

#[test]
fn checked_admission_rejects_recursion_negative_fields_and_self_typed_prop() {
    use leanker::induct::{RawCtor, RawIndType, declare_inductive};
    let mut env = leanker::io::prelude::build_core_prelude().unwrap();
    let nat = named(&mut env, "Nat");
    let nat = env.exprs.mk_const(&env.levels, nat, &[]);
    let function = named(&mut env, "Loop");
    let callee = env.exprs.mk_const(&env.levels, function, &[]);
    let arg = env.exprs.mk_bvar(0);
    let call = env.exprs.mk_app(callee, arg);
    let value = env.exprs.mk_lam(0, BinderInfo::Default, nat, call);
    let ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat);
    let def = |value| DeclKind::Def {
        value: Some(value),
        reducibility: Reducibility::Abbrev,
    };
    assert!(add_decl_checked(&mut env, info(function, ty, def(value))).is_err());
    assert!(env.get(function).is_none());

    let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let name = named(&mut env, "PropInProp");
    assert!(add_decl_checked(&mut env, info(name, prop, def(prop))).is_err());
    assert!(env.get(name).is_none());

    let bad = named(&mut env, "Bad");
    let ctor = named(&mut env, "Bad.mk");
    let false_name = named(&mut env, "False");
    let bad_c = env.exprs.mk_const(&env.levels, bad, &[]);
    let falsity = env.exprs.mk_const(&env.levels, false_name, &[]);
    let field = env.exprs.mk_pi(0, BinderInfo::Default, bad_c, falsity);
    let ctor_ty = env.exprs.mk_pi(0, BinderInfo::Default, field, bad_c);
    let result = declare_inductive(
        &mut env,
        vec![RawIndType {
            name: bad,
            ty: prop,
            all: vec![bad],
            ctors: vec![ctor],
            is_rec: true,
            ..Default::default()
        }],
        vec![RawCtor {
            name: ctor,
            ty: ctor_ty,
            induct: bad,
            cidx: 0,
            num_fields: 1,
            num_params: 0,
            level_params: vec![],
            unsafe_decl: false,
        }],
    );
    let error = result.unwrap_err().to_string();
    assert!(error.contains("positive"), "{error}");
    assert!(env.get(bad).is_none() && env.get(ctor).is_none());
}
