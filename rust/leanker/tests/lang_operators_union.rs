//! Language operator and union syntax tests.
// SPDX-License-Identifier: BSD-2-Clause
use leanker::induct::{RawCtor, RawIndType, declare_inductive};
use leanker::lang::compile_module;
use leanker::{BinderInfo, ConstantInfo, DeclKind, Environment, ParamMeta, Safety};

fn add_axiom_with_sig(
    env: &mut Environment,
    dotted: &str,
    lparams: Vec<u32>,
    ty: u32,
    bis: &[BinderInfo],
) {
    let id = leanker::syntax::intern_dotted_name(&mut env.names, dotted);
    leanker::add_decl_checked(
        env,
        ConstantInfo {
            name: id,
            level_params: lparams,
            ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Axiom,
        },
    )
    .unwrap();
    if !bis.is_empty() {
        env.set_sig_meta(
            id,
            leanker::DeclSigMeta {
                params: bis.iter().map(|&bi| ParamMeta { name: 0, bi }).collect(),
                val_binders: vec![],
            },
        );
    }
}
fn seed_env() -> Environment {
    let mut env = Environment::new();
    let prop = env.exprs.mk_sort(&env.levels, leanker::syntax::LEVEL_ZERO);
    let type0 = env.exprs.mk_sort(&env.levels, leanker::syntax::LEVEL_ONE);

    // 1. False, True, Not, Or
    let false_id = leanker::syntax::intern_dotted_name(&mut env.names, "False");
    declare_inductive(
        &mut env,
        vec![RawIndType {
            name: false_id,
            level_params: Vec::new(),
            ty: prop,
            num_params: 0,
            num_indices: 0,
            all: vec![false_id],
            ctors: Vec::new(),
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        Vec::new(),
    )
    .expect("False");
    let true_id = leanker::syntax::intern_dotted_name(&mut env.names, "True");
    let true_intro = leanker::syntax::intern_dotted_name(&mut env.names, "True.intro");
    let true_c = env.exprs.mk_const(&env.levels, true_id, &[]);
    declare_inductive(
        &mut env,
        vec![RawIndType {
            name: true_id,
            level_params: Vec::new(),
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
            level_params: Vec::new(),
            ty: true_c,
            induct: true_id,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            unsafe_decl: false,
        }],
    )
    .expect("True");

    let and_id = leanker::syntax::intern_dotted_name(&mut env.names, "And");
    let and_intro = leanker::syntax::intern_dotted_name(&mut env.names, "And.intro");
    let and_inner = env.exprs.mk_pi(0, BinderInfo::Default, prop, prop);
    let and_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, and_inner);
    let and_c = env.exprs.mk_const(&env.levels, and_id, &[]);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let b2 = env.exprs.mk_bvar(2);
    let b3 = env.exprs.mk_bvar(3);
    let and_ret = env.exprs.mk_app_many(and_c, &[b3, b2]);
    let t_hb = env.exprs.mk_pi(0, BinderInfo::Default, b1, and_ret);
    let t_ha = env.exprs.mk_pi(0, BinderInfo::Default, b1, t_hb);
    let t_b = env.exprs.mk_pi(0, BinderInfo::Default, prop, t_ha);
    let and_ctor_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, t_b);
    let _ = (b0, b1);
    declare_inductive(
        &mut env,
        vec![RawIndType {
            name: and_id,
            level_params: vec![],
            ty: and_ty,
            num_params: 2,
            num_indices: 0,
            all: vec![and_id],
            ctors: vec![and_intro],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![RawCtor {
            name: and_intro,
            level_params: vec![],
            ty: and_ctor_ty,
            induct: and_id,
            cidx: 0,
            num_params: 2,
            num_fields: 2,
            unsafe_decl: false,
        }],
    )
    .expect("And");

    // Not(P : Prop) := P -> False
    let false_c = env.exprs.mk_const(&env.levels, false_id, &[]);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let not_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, prop);
    let not_body = env.exprs.mk_pi(0, BinderInfo::Default, b0, false_c);
    let not_val = env.exprs.mk_lam(0, BinderInfo::Default, prop, not_body);
    let not_id = leanker::syntax::intern_dotted_name(&mut env.names, "Not");
    leanker::add_decl_checked(
        &mut env,
        ConstantInfo {
            name: not_id,
            level_params: Vec::new(),
            ty: not_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(not_val),
                reducibility: leanker::Reducibility::Abbrev,
            },
        },
    )
    .expect("Not");

    // 2. Nat := zero | succ(Nat)
    let nat_id = env.wk.nat;
    let zero_id = env.wk.nat_zero;
    let succ_id = env.wk.nat_succ;
    let nat_c = env.exprs.mk_const(&env.levels, nat_id, &[]);
    let succ_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat_c, nat_c);
    declare_inductive(
        &mut env,
        vec![RawIndType {
            name: nat_id,
            level_params: Vec::new(),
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
                level_params: Vec::new(),
                ty: nat_c,
                induct: nat_id,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                unsafe_decl: false,
            },
            RawCtor {
                name: succ_id,
                level_params: Vec::new(),
                ty: succ_ty,
                induct: nat_id,
                cidx: 1,
                num_params: 0,
                num_fields: 1,
                unsafe_decl: false,
            },
        ],
    )
    .expect("Nat");

    // 3. Eq.{u} : {α : Sort u} -> α -> α -> Prop
    let u_nm = leanker::syntax::intern_dotted_name(&mut env.names, "u");
    let u_lvl = leanker::syntax::intern_level_param(&mut env.levels, u_nm);
    let sort_u = env.exprs.mk_sort(&env.levels, u_lvl);
    let eq_id = leanker::syntax::intern_dotted_name(&mut env.names, "Eq");
    let eq_refl_id = leanker::syntax::intern_dotted_name(&mut env.names, "Eq.refl");
    let p_rhs = env.exprs.mk_pi(0, BinderInfo::Default, b1, prop);
    let p_lhs = env.exprs.mk_pi(0, BinderInfo::Default, b0, p_rhs);
    let eq_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, p_lhs);
    let eq_c = env.exprs.mk_const(&env.levels, eq_id, &[u_lvl]);
    let refl_ret = env.exprs.mk_app_many(eq_c, &[b1, b0, b0]);
    let refl_in = env.exprs.mk_pi(0, BinderInfo::Default, b0, refl_ret);
    let refl_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, refl_in);
    declare_inductive(
        &mut env,
        vec![RawIndType {
            name: eq_id,
            level_params: vec![u_nm],
            ty: eq_ty,
            num_params: 2,
            num_indices: 1,
            all: vec![eq_id],
            ctors: vec![eq_refl_id],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![RawCtor {
            name: eq_refl_id,
            level_params: vec![u_nm],
            ty: refl_ty,
            induct: eq_id,
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            unsafe_decl: false,
        }],
    )
    .expect("Eq");
    let or_inner = env.exprs.mk_pi(0, BinderInfo::Default, prop, prop);
    let or_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, or_inner);
    add_axiom_with_sig(&mut env, "Or", Vec::new(), or_ty, &[]);
    env
}

fn seed_nat_primitives(env: &mut Environment) {
    let nat = env.exprs.mk_const(&env.levels, env.wk.nat, &[]);
    let inner = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat);
    let ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, inner);
    for name in [
        "Nat.div",
        "Nat.mod",
        "Nat.xor",
        "Nat.land",
        "Nat.lor",
        "Nat.shiftLeft",
        "Nat.shiftRight",
    ] {
        add_axiom_with_sig(env, name, Vec::new(), ty, &[]);
    }
}

#[test]
fn operators_unions_and_float_guidance() {
    let mut env = seed_env();
    seed_nat_primitives(&mut env);
    let err = compile_module(&mut env, "x = 1.5\n").unwrap_err();
    assert!(err.message.contains("lk.Rat(p, q)"), "{err}");
    let result = compile_module(
        &mut env,
        r#"
def div(a: lk.Nat, b: lk.Nat) -> lk.Nat: return a // b
def rem(a: lk.Nat, b: lk.Nat) -> lk.Nat: return a % b
def xor(a: lk.Nat, b: lk.Nat) -> lk.Nat: return a ^ b
def land(a: lk.Nat, b: lk.Nat) -> lk.Nat: return a & b
def lor(a: lk.Nat, b: lk.Nat) -> lk.Nat: return a | b
def shl(a: lk.Nat, b: lk.Nat) -> lk.Nat: return a << b
def shr(a: lk.Nat, b: lk.Nat) -> lk.Nat: return a >> b
def prop_and(p: lk.Prop, q: lk.Prop) -> lk.Prop: return p & q
def prop_or(p: lk.Prop, q: lk.Prop) -> lk.Prop: return p | q
type OptionNat = NoneVal | SomeVal[lk.Nat]
def unwrap(x: OptionNat) -> lk.Nat:
    match x:
        case NoneVal(): return 0
        case SomeVal(n): return n
"#,
    );
    assert!(result.is_ok(), "{result:?}");
}
