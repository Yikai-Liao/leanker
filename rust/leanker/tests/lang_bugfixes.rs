// SPDX-License-Identifier: BSD-2-Clause
//! Regression tests for language compiler bug fixes.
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
    let b2 = env.exprs.mk_bvar(2);
    let b3 = env.exprs.mk_bvar(3);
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

    // Exists.{u} : {α : Sort u} -> (α -> Prop) -> Prop (Prop-only inductive, 0 universe elim!)
    let ex_id = leanker::syntax::intern_dotted_name(&mut env.names, "Exists");
    let ex_intro = leanker::syntax::intern_dotted_name(&mut env.names, "Exists.intro");
    let pred_ty = env.exprs.mk_pi(0, BinderInfo::Default, b0, prop);
    let ex_p1 = env.exprs.mk_pi(0, BinderInfo::Default, pred_ty, prop);
    let ex_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, ex_p1);
    let ex_c = env.exprs.mk_const(&env.levels, ex_id, &[u_lvl]);
    let ex_ret = env.exprs.mk_app_many(ex_c, &[b3, b2]);
    let px = env.exprs.mk_app(b1, b0);
    let ex_i3 = env.exprs.mk_pi(0, BinderInfo::Default, px, ex_ret);
    let ex_i2 = env.exprs.mk_pi(0, BinderInfo::Default, b1, ex_i3);
    let ex_i1 = env.exprs.mk_pi(0, BinderInfo::Implicit, pred_ty, ex_i2);
    let ex_ity = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, ex_i1);
    declare_inductive(
        &mut env,
        vec![RawIndType {
            name: ex_id,
            level_params: vec![u_nm],
            ty: ex_ty,
            num_params: 2,
            num_indices: 0,
            all: vec![ex_id],
            ctors: vec![ex_intro],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![RawCtor {
            name: ex_intro,
            level_params: vec![u_nm],
            ty: ex_ity,
            induct: ex_id,
            cidx: 0,
            num_params: 2,
            num_fields: 2,
            unsafe_decl: false,
        }],
    )
    .expect("Exists");

    let _ = (b2, b3);
    seed_nat_semiring_and_order_laws(&mut env);
    env
}

fn seed_nat_semiring_and_order_laws(env: &mut Environment) {
    // Define computable Peano `Nat.add` and `Nat.mul` via `Nat.rec` so literals `0, 1, 2, ...`
    // reduce definitionally in `TypeChecker`!
    let nat_c = env.exprs.mk_const(&env.levels, env.wk.nat, &[]);
    let zero_c = env.exprs.mk_const(&env.levels, env.wk.nat_zero, &[]);
    let succ_c = env.exprs.mk_const(&env.levels, env.wk.nat_succ, &[]);
    let rec1 = env.exprs.mk_const(
        &env.levels,
        leanker::syntax::intern_dotted_name(&mut env.names, "Nat.rec"),
        &[leanker::syntax::LEVEL_ONE],
    );
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let b2 = env.exprs.mk_bvar(2);
    let bin_nat_ty = {
        let p1 = env.exprs.mk_pi(0, BinderInfo::Default, nat_c, nat_c);
        env.exprs.mk_pi(0, BinderInfo::Default, nat_c, p1)
    };
    let const_nat_motive = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, nat_c);

    // Nat.add(a, b) := @Nat.rec.{1}(fun _ => Nat, a, fun _ ih => Nat.succ ih, b)
    let succ_ih = env.exprs.mk_app(succ_c, b0);
    let step_in = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, succ_ih);
    let step_add = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, step_in);
    let add_rec = env
        .exprs
        .mk_app_many(rec1, &[const_nat_motive, b1, step_add, b0]);
    let add_l1 = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, add_rec);
    let add_val = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, add_l1);
    let nat_add = env.wk.nat_add;
    leanker::add_decl_checked(
        env,
        ConstantInfo {
            name: nat_add,
            level_params: Vec::new(),
            ty: bin_nat_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(add_val),
                reducibility: leanker::Reducibility::Regular(1),
            },
        },
    )
    .expect("Nat.add");

    // Nat.mul(a, b) := @Nat.rec.{1}(fun _ => Nat, Nat.zero, fun _ ih => Nat.add ih a, b)
    let add_c = env.exprs.mk_const(&env.levels, env.wk.nat_add, &[]);
    let b3 = b3_from(&mut env.exprs);
    let ih_plus_a = env.exprs.mk_app_many(add_c, &[b0, b3]);
    let mul_in = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, ih_plus_a);
    let step_mul = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, mul_in);
    let mul_rec = env
        .exprs
        .mk_app_many(rec1, &[const_nat_motive, zero_c, step_mul, b0]);
    let mul_l1 = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, mul_rec);
    let mul_val = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, mul_l1);
    let nat_mul = env.wk.nat_mul;
    leanker::add_decl_checked(
        env,
        ConstantInfo {
            name: nat_mul,
            level_params: Vec::new(),
            ty: bin_nat_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(mul_val),
                reducibility: leanker::Reducibility::Regular(2),
            },
        },
    )
    .expect("Nat.mul");
    let _ = b2;

    let nat_laws_py = r#"
import leanker as lk

@lk.axiom(export_name="Nat.le")
def nat_le(a: lk.Nat, b: lk.Nat) -> lk.Prop: ...

@lk.axiom(export_name="Nat.lt")
def nat_lt(a: lk.Nat, b: lk.Nat) -> lk.Prop: ...

@lk.axiom(export_name="Nat.add_comm")
def nat_add_comm(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.goal_type(a + b == b + a)

@lk.axiom(export_name="Nat.add_assoc")
def nat_add_assoc(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.goal_type((a + b) + c == a + (b + c))

@lk.axiom(export_name="Nat.zero_add")
def nat_zero_add(a: lk.Nat) -> lk.Prop:
    lk.goal_type(0 + a == a)

@lk.axiom(export_name="Nat.add_zero")
def nat_add_zero(a: lk.Nat) -> lk.Prop:
    lk.goal_type(a + 0 == a)

@lk.axiom(export_name="Nat.mul_comm")
def nat_mul_comm(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.goal_type(a * b == b * a)

@lk.axiom(export_name="Nat.mul_assoc")
def nat_mul_assoc(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.goal_type((a * b) * c == a * (b * c))

@lk.axiom(export_name="Nat.one_mul")
def nat_one_mul(a: lk.Nat) -> lk.Prop:
    lk.goal_type(1 * a == a)

@lk.axiom(export_name="Nat.mul_one")
def nat_mul_one(a: lk.Nat) -> lk.Prop:
    lk.goal_type(a * 1 == a)

@lk.axiom(export_name="Nat.zero_mul")
def nat_zero_mul(a: lk.Nat) -> lk.Prop:
    lk.goal_type(0 * a == 0)

@lk.axiom(export_name="Nat.mul_zero")
def nat_mul_zero(a: lk.Nat) -> lk.Prop:
    lk.goal_type(a * 0 == 0)

@lk.axiom(export_name="Nat.right_distrib")
def nat_right_distrib(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.goal_type((a + b) * c == a * c + b * c)

@lk.axiom(export_name="Nat.le_refl")
def nat_le_refl(a: lk.Nat) -> lk.Prop:
    lk.goal_type(a <= a)

@lk.axiom(export_name="Nat.le_trans")
def nat_le_trans(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.requires(a <= b, b <= c)
    lk.goal_type(a <= c)

@lk.axiom(export_name="Nat.le_antisymm")
def nat_le_antisymm(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.requires(a <= b, b <= a)
    lk.goal_type(a == b)

@lk.axiom(export_name="Nat.le_of_lt")
def nat_le_of_lt(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.requires(a < b)
    lk.goal_type(a <= b)

@lk.axiom(export_name="Nat.lt_of_lt_of_le")
def nat_lt_of_lt_of_le(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.requires(a < b, b <= c)
    lk.goal_type(a < c)

@lk.axiom(export_name="Nat.lt_of_le_of_lt")
def nat_lt_of_le_of_lt(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.requires(a <= b, b < c)
    lk.goal_type(a < c)

@lk.axiom(export_name="Nat.add_le_add")
def nat_add_le_add(a: lk.Nat, b: lk.Nat, c: lk.Nat, d: lk.Nat) -> lk.Prop:
    lk.requires(a <= b, c <= d)
    lk.goal_type(a + c <= b + d)

@lk.axiom(export_name="Nat.add_lt_add")
def nat_add_lt_add(a: lk.Nat, b: lk.Nat, c: lk.Nat, d: lk.Nat) -> lk.Prop:
    lk.requires(a < b, c < d)
    lk.goal_type(a + c < b + d)

@lk.axiom(export_name="Nat.add_lt_add_of_lt_of_le")
def nat_add_lt_le(a: lk.Nat, b: lk.Nat, c: lk.Nat, d: lk.Nat) -> lk.Prop:
    lk.requires(a < b, c <= d)
    lk.goal_type(a + c < b + d)

@lk.axiom(export_name="Nat.add_lt_add_of_le_of_lt")
def nat_add_le_lt(a: lk.Nat, b: lk.Nat, c: lk.Nat, d: lk.Nat) -> lk.Prop:
    lk.requires(a <= b, c < d)
    lk.goal_type(a + c < b + d)

@lk.axiom(export_name="Nat.le_of_add_le_add_right")
def nat_le_cancel_r(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.requires(a + b <= c + b)
    lk.goal_type(a <= c)

@lk.axiom(export_name="Nat.lt_of_add_lt_add_right")
def nat_lt_cancel_r(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.requires(a + b < c + b)
    lk.goal_type(a < c)

@lk.axiom(export_name="Nat.zero_le")
def nat_zero_le(a: lk.Nat) -> lk.Prop:
    lk.goal_type(0 <= a)

@lk.axiom(export_name="Nat.zero_lt_one")
def nat_zero_lt_one() -> lk.Prop:
    lk.goal_type(0 < 1)

@lk.axiom(export_name="Nat.lt_irrefl")
def nat_lt_irrefl(a: lk.Nat) -> lk.Prop:
    lk.requires(a < a)
    lk.goal_type(__kwFalse__)
"#;
    let _ = add_axiom_with_sig;
    compile_module(env, nat_laws_py).expect("seed Nat semiring and order laws");
}

fn b3_from(exprs: &mut leanker::ExprArena) -> u32 {
    exprs.mk_bvar(3)
}

#[test]
fn theorem_let_does_not_leak_into_signature() {
    let mut env = seed_env();
    let report = compile_module(
        &mut env,
        "@lk.theorem\ndef clean(x: lk.Nat) -> lk.Prop:\n    y = x\n    assert y == x, lk.refl()\n",
    )
    .unwrap();
    let ty = report.compiled_decls.last().unwrap().ty;
    fn has_let(env: &Environment, e: u32) -> bool {
        matches!(env.exprs.kind(e), leanker::expr::ExprKind::Let(..))
    }
    assert!(!has_let(&env, ty));
}
#[test]
fn dependent_match_motive_abstracts_subject() {
    let mut env = seed_env();
    compile_module(&mut env,"def identity(n: lk.Nat) -> n == n:\n    match n:\n        case Nat.zero():\n            return lk.refl()\n        case Nat.succ(k):\n            return lk.refl()\n").unwrap();
}
#[test]
fn chained_comparisons_verify() {
    let mut env = seed_env();
    compile_module(&mut env, "@lk.theorem\ndef chained(x: lk.Nat) -> 0 <= x <= x:\n    return And.intro(0 <= x, x <= x, Nat.zero_le(x), Nat.le_refl(x))\n").unwrap();
}
#[test]
fn type_application_subscript_is_application() {
    let mut env = seed_env();
    compile_module(&mut env,"class Box[T](lk.Struct):\n    value: T\ndef get(b: Box[lk.Nat]) -> lk.Nat:\n    return b.value\n").unwrap();
}

#[test]
fn structural_recursive_def_uses_induction_hypothesis() {
    let mut env = seed_env();
    let report = compile_module(
        &mut env,
        r#"
import leanker as lk

def double(n: lk.Nat) -> lk.Nat:
    match n:
        case Nat.zero():
            return 0
        case Nat.succ(k):
            return Nat.succ(Nat.succ(double(k)))

@lk.theorem
def double_two():
    assert double(2) == 4, lk.refl()
"#,
    )
    .unwrap();
    assert!(
        report
            .compiled_decls
            .iter()
            .any(|d| d.export_name == "double")
    );
}
