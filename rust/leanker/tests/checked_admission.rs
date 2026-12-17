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
