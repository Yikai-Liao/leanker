// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! 5-category Must-Reject adversarial soundness suite and certifying
//! solver (`ring`, `linarith`, `simp`), `lk.Struct` / `match`, and `EnvMark` tests.

use leanker::syntax::{mk_app, mk_app_many, mk_bvar, mk_const, mk_lam, mk_pi, mk_sort};
use std::collections::HashMap;

static DRIVER_SESSION_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

use leanker::induct::{RawCtor, RawIndType, declare_inductive};
use leanker::lang::{CompileMode, TODO_HOLE_BIT, compile_module, compile_module_in_session};
use leanker::{BinderInfo, ConstantInfo, DeclKind, DeclSigMeta, Environment, ParamMeta, Safety};

fn add_axiom_with_sig(
    env: &mut Environment,
    dotted: &str,
    lparams: Vec<u32>,
    ty: u32,
    bis: &[BinderInfo],
) {
    let id = leanker::syntax::intern_dotted_name(&mut env.names, dotted);
    env.insert(ConstantInfo {
        name: id,
        level_params: lparams,
        ty,
        safety: Safety::Safe,
        order_id: 0,
        kind: DeclKind::Axiom,
    })
    .expect("insert seed axiom");
    if !bis.is_empty() {
        let params = bis.iter().map(|&bi| ParamMeta { name: 0, bi }).collect();
        env.set_sig_meta(
            id,
            DeclSigMeta {
                params,
                val_binders: Vec::new(),
            },
        );
    }
}

/// Seeds a minimal sound kernel foundation (`Prop` connectives, `Nat`, `Eq`, abstract
/// `CommRing` algebraic laws, and `Nat` linear order laws) with zero trusted shortcuts.
fn build_algebraic_test_env() -> Environment {
    let mut env = Environment::new();
    let prop = mk_sort(&mut env.exprs, &env.levels, leanker::syntax::LEVEL_ZERO);
    let type0 = mk_sort(&mut env.exprs, &env.levels, leanker::syntax::LEVEL_ONE);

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
    let true_c = mk_const(&mut env.exprs, &env.levels, true_id, &[]);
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

    // Not(P : Prop) := P -> False
    let false_c = mk_const(&mut env.exprs, &env.levels, false_id, &[]);
    let b0 = mk_bvar(&mut env.exprs, 0);
    let b1 = mk_bvar(&mut env.exprs, 1);
    let b2 = mk_bvar(&mut env.exprs, 2);
    let b3 = mk_bvar(&mut env.exprs, 3);
    let not_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Default, prop, prop);
    let not_body = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b0, false_c);
    let not_val = mk_lam(&mut env.exprs, 0, BinderInfo::Default, prop, not_body);
    let not_id = leanker::syntax::intern_dotted_name(&mut env.names, "Not");
    env.insert(ConstantInfo {
        name: not_id,
        level_params: Vec::new(),
        ty: not_ty,
        safety: Safety::Safe,
        order_id: 0,
        kind: DeclKind::Def {
            value: Some(not_val),
            reducibility: leanker::Reducibility::Abbrev,
        },
    })
    .expect("Not");

    // 2. Nat := zero | succ(Nat)
    let nat_id = env.wk.nat;
    let zero_id = env.wk.nat_zero;
    let succ_id = env.wk.nat_succ;
    let nat_c = mk_const(&mut env.exprs, &env.levels, nat_id, &[]);
    let succ_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Default, nat_c, nat_c);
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
    let sort_u = mk_sort(&mut env.exprs, &env.levels, u_lvl);
    let eq_id = leanker::syntax::intern_dotted_name(&mut env.names, "Eq");
    let eq_refl_id = leanker::syntax::intern_dotted_name(&mut env.names, "Eq.refl");
    let p_rhs = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b1, prop);
    let p_lhs = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b0, p_rhs);
    let eq_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Implicit, sort_u, p_lhs);
    let eq_c = mk_const(&mut env.exprs, &env.levels, eq_id, &[u_lvl]);
    let refl_ret = mk_app_many(&mut env.exprs, eq_c, &[b1, b0, b0]);
    let refl_in = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b0, refl_ret);
    let refl_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Implicit, sort_u, refl_in);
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
    let pred_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b0, prop);
    let ex_p1 = mk_pi(&mut env.exprs, 0, BinderInfo::Default, pred_ty, prop);
    let ex_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Implicit, sort_u, ex_p1);
    let ex_c = mk_const(&mut env.exprs, &env.levels, ex_id, &[u_lvl]);
    let ex_ret = mk_app_many(&mut env.exprs, ex_c, &[b3, b2]);
    let px = mk_app(&mut env.exprs, b1, b0);
    let ex_i3 = mk_pi(&mut env.exprs, 0, BinderInfo::Default, px, ex_ret);
    let ex_i2 = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b1, ex_i3);
    let ex_i1 = mk_pi(&mut env.exprs, 0, BinderInfo::Implicit, pred_ty, ex_i2);
    let ex_ity = mk_pi(&mut env.exprs, 0, BinderInfo::Implicit, sort_u, ex_i1);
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

fn build_comm_ring_test_env() -> Environment {
    let mut env = build_algebraic_test_env();
    seed_abstract_comm_ring_laws(&mut env);
    env
}

fn has_const(env: &Environment, dotted: &str) -> bool {
    leanker::syntax::lookup_dotted_name(&env.names, dotted).is_some_and(|id| env.contains(id))
}

fn seed_nat_semiring_and_order_laws(env: &mut Environment) {
    // Define computable Peano `Nat.add` and `Nat.mul` via `Nat.rec` so literals `0, 1, 2, ...`
    // reduce definitionally in `TypeChecker`!
    let nat_c = mk_const(&mut env.exprs, &env.levels, env.wk.nat, &[]);
    let zero_c = mk_const(&mut env.exprs, &env.levels, env.wk.nat_zero, &[]);
    let succ_c = mk_const(&mut env.exprs, &env.levels, env.wk.nat_succ, &[]);
    let rec1 = mk_const(
        &mut env.exprs,
        &env.levels,
        leanker::syntax::intern_dotted_name(&mut env.names, "Nat.rec"),
        &[leanker::syntax::LEVEL_ONE],
    );
    let b0 = mk_bvar(&mut env.exprs, 0);
    let b1 = mk_bvar(&mut env.exprs, 1);
    let b2 = mk_bvar(&mut env.exprs, 2);
    let bin_nat_ty = {
        let p1 = mk_pi(&mut env.exprs, 0, BinderInfo::Default, nat_c, nat_c);
        mk_pi(&mut env.exprs, 0, BinderInfo::Default, nat_c, p1)
    };
    let const_nat_motive = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, nat_c);

    // Nat.add(a, b) := @Nat.rec.{1}(fun _ => Nat, a, fun _ ih => Nat.succ ih, b)
    let succ_ih = mk_app(&mut env.exprs, succ_c, b0);
    let step_in = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, succ_ih);
    let step_add = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, step_in);
    let add_rec = mk_app_many(&mut env.exprs, rec1, &[const_nat_motive, b1, step_add, b0]);
    let add_l1 = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, add_rec);
    let add_val = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, add_l1);
    env.insert(ConstantInfo {
        name: env.wk.nat_add,
        level_params: Vec::new(),
        ty: bin_nat_ty,
        safety: Safety::Safe,
        order_id: 0,
        kind: DeclKind::Def {
            value: Some(add_val),
            reducibility: leanker::Reducibility::Regular(1),
        },
    })
    .expect("Nat.add");

    // Nat.mul(a, b) := @Nat.rec.{1}(fun _ => Nat, Nat.zero, fun _ ih => Nat.add ih a, b)
    let add_c = mk_const(&mut env.exprs, &env.levels, env.wk.nat_add, &[]);
    let b3 = b3_from(&mut env.exprs);
    let ih_plus_a = mk_app_many(&mut env.exprs, add_c, &[b0, b3]);
    let mul_in = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, ih_plus_a);
    let step_mul = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, mul_in);
    let mul_rec = mk_app_many(
        &mut env.exprs,
        rec1,
        &[const_nat_motive, zero_c, step_mul, b0],
    );
    let mul_l1 = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, mul_rec);
    let mul_val = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, mul_l1);
    env.insert(ConstantInfo {
        name: env.wk.nat_mul,
        level_params: Vec::new(),
        ty: bin_nat_ty,
        safety: Safety::Safe,
        order_id: 0,
        kind: DeclKind::Def {
            value: Some(mul_val),
            reducibility: leanker::Reducibility::Regular(2),
        },
    })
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

fn b3_from(exprs: &mut leanker::ExprBank) -> u32 {
    mk_bvar(exprs, 3)
}

fn seed_abstract_comm_ring_laws(env: &mut Environment) {
    let ring_py = r#"
import leanker as lk

@lk.axiom(export_name="Add", levels=["u"])
def cls_add(R: lk._raw.sort(lk._raw.lsucc("u"))) -> lk._raw.sort(lk._raw.lsucc("u")): ...

@lk.axiom(export_name="Sub", levels=["u"])
def cls_sub(R: lk._raw.sort(lk._raw.lsucc("u"))) -> lk._raw.sort(lk._raw.lsucc("u")): ...

@lk.axiom(export_name="Mul", levels=["u"])
def cls_mul(R: lk._raw.sort(lk._raw.lsucc("u"))) -> lk._raw.sort(lk._raw.lsucc("u")): ...

@lk.axiom(export_name="Neg", levels=["u"])
def cls_neg(R: lk._raw.sort(lk._raw.lsucc("u"))) -> lk._raw.sort(lk._raw.lsucc("u")): ...

@lk.axiom(export_name="Zero", levels=["u"])
def cls_zero(R: lk._raw.sort(lk._raw.lsucc("u"))) -> lk._raw.sort(lk._raw.lsucc("u")): ...

@lk.axiom(export_name="One", levels=["u"])
def cls_one(R: lk._raw.sort(lk._raw.lsucc("u"))) -> lk._raw.sort(lk._raw.lsucc("u")): ...

@lk.axiom(export_name="OfNat", levels=["u"])
def cls_ofnat(R: lk._raw.sort(lk._raw.lsucc("u")), n: lk.Nat) -> lk._raw.sort(lk._raw.lsucc("u")): ...

@lk.axiom(export_name="OfNat.ofNat", levels=["u"])
def ofnat_fn(R: lk._raw.sort(lk._raw.lsucc("u")), n: lk.Nat, inst: lk.Inst[OfNat["u"](R, n)]) -> R: ...

@lk.axiom(export_name="Zero.toOfNat0", levels=["u"])
def zero_to_ofnat(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[Zero["u"](R)]) -> OfNat["u"](R, lk._raw.nat_lit(0)): ...

@lk.axiom(export_name="One.toOfNat1", levels=["u"])
def one_to_ofnat(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[One["u"](R)]) -> OfNat["u"](R, lk._raw.nat_lit(1)): ...

@lk.axiom(export_name="HAdd", levels=["u1", "u2", "u3"])
def cls_hadd(A: lk._raw.sort(lk._raw.lsucc("u1")), B: lk._raw.sort(lk._raw.lsucc("u2")), C: lk._raw.sort(lk._raw.lsucc("u3"))) -> lk._raw.sort(lk._raw.lsucc("u1")): ...

@lk.axiom(export_name="HSub", levels=["u1", "u2", "u3"])
def cls_hsub(A: lk._raw.sort(lk._raw.lsucc("u1")), B: lk._raw.sort(lk._raw.lsucc("u2")), C: lk._raw.sort(lk._raw.lsucc("u3"))) -> lk._raw.sort(lk._raw.lsucc("u1")): ...

@lk.axiom(export_name="HMul", levels=["u1", "u2", "u3"])
def cls_hmul(A: lk._raw.sort(lk._raw.lsucc("u1")), B: lk._raw.sort(lk._raw.lsucc("u2")), C: lk._raw.sort(lk._raw.lsucc("u3"))) -> lk._raw.sort(lk._raw.lsucc("u1")): ...

@lk.axiom(export_name="instHAdd", levels=["u"])
def inst_hadd(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[Add["u"](R)]) -> HAdd["u", "u", "u"](R, R, R): ...

@lk.axiom(export_name="instHSub", levels=["u"])
def inst_hsub(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[Sub["u"](R)]) -> HSub["u", "u", "u"](R, R, R): ...

@lk.axiom(export_name="instHMul", levels=["u"])
def inst_hmul(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[Mul["u"](R)]) -> HMul["u", "u", "u"](R, R, R): ...

@lk.axiom(export_name="HAdd.hAdd", levels=["u1", "u2", "u3"])
def hadd_fn(A: lk.Impl[lk._raw.sort(lk._raw.lsucc("u1"))], B: lk.Impl[lk._raw.sort(lk._raw.lsucc("u2"))], C: lk.Impl[lk._raw.sort(lk._raw.lsucc("u3"))], inst: lk.Inst[HAdd["u1", "u2", "u3"](A, B, C)], a: A, b: B) -> C: ...

@lk.axiom(export_name="HSub.hSub", levels=["u1", "u2", "u3"])
def hsub_fn(A: lk.Impl[lk._raw.sort(lk._raw.lsucc("u1"))], B: lk.Impl[lk._raw.sort(lk._raw.lsucc("u2"))], C: lk.Impl[lk._raw.sort(lk._raw.lsucc("u3"))], inst: lk.Inst[HSub["u1", "u2", "u3"](A, B, C)], a: A, b: B) -> C: ...

@lk.axiom(export_name="HMul.hMul", levels=["u1", "u2", "u3"])
def hmul_fn(A: lk.Impl[lk._raw.sort(lk._raw.lsucc("u1"))], B: lk.Impl[lk._raw.sort(lk._raw.lsucc("u2"))], C: lk.Impl[lk._raw.sort(lk._raw.lsucc("u3"))], inst: lk.Inst[HMul["u1", "u2", "u3"](A, B, C)], a: A, b: B) -> C: ...

@lk.axiom(export_name="Neg.neg", levels=["u"])
def neg_fn(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[Neg["u"](R)], a: R) -> R: ...

@lk.axiom(export_name="CommRing", levels=["u"])
def cls_comm_ring(R: lk._raw.sort(lk._raw.lsucc("u"))) -> lk._raw.sort(lk._raw.lsucc("u")): ...

@lk.axiom(export_name="CommRing.toAdd", levels=["u"])
def cr_to_add(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[CommRing["u"](R)]) -> Add["u"](R): ...

@lk.axiom(export_name="CommRing.toSub", levels=["u"])
def cr_to_sub(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[CommRing["u"](R)]) -> Sub["u"](R): ...

@lk.axiom(export_name="CommRing.toMul", levels=["u"])
def cr_to_mul(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[CommRing["u"](R)]) -> Mul["u"](R): ...

@lk.axiom(export_name="CommRing.toNeg", levels=["u"])
def cr_to_neg(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[CommRing["u"](R)]) -> Neg["u"](R): ...

@lk.axiom(export_name="CommRing.toZero", levels=["u"])
def cr_to_zero(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[CommRing["u"](R)]) -> Zero["u"](R): ...

@lk.axiom(export_name="CommRing.toOne", levels=["u"])
def cr_to_one(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], inst: lk.Inst[CommRing["u"](R)]) -> One["u"](R): ...

@lk.axiom(export_name="add_comm", levels=["u"])
def r_add_comm(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R, b: R) -> lk.Prop:
    lk.goal_type(a + b == b + a)

@lk.axiom(export_name="add_assoc", levels=["u"])
def r_add_assoc(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R, b: R, c: R) -> lk.Prop:
    lk.goal_type((a + b) + c == a + (b + c))

@lk.axiom(export_name="zero_add", levels=["u"])
def r_zero_add(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type(0 + a == a)

@lk.axiom(export_name="add_zero", levels=["u"])
def r_add_zero(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type(a + 0 == a)

@lk.axiom(export_name="add_neg_cancel", levels=["u"])
def r_add_neg(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type(a + (-a) == 0)

@lk.axiom(export_name="neg_add_cancel", levels=["u"])
def r_neg_add(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type((-a) + a == 0)

@lk.axiom(export_name="sub_eq_add_neg", levels=["u"])
def r_sub_eq(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R, b: R) -> lk.Prop:
    lk.goal_type(a - b == a + (-b))

@lk.axiom(export_name="neg_add", levels=["u"])
def r_neg_add_dist(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R, b: R) -> lk.Prop:
    lk.goal_type(-(a + b) == (-a) + (-b))

@lk.axiom(export_name="neg_neg", levels=["u"])
def r_neg_neg(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type(-(-a) == a)

@lk.axiom(export_name="neg_mul", levels=["u"])
def r_neg_mul(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R, b: R) -> lk.Prop:
    lk.goal_type(-(a * b) == (-a) * b)

@lk.axiom(export_name="mul_comm", levels=["u"])
def r_mul_comm(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R, b: R) -> lk.Prop:
    lk.goal_type(a * b == b * a)

@lk.axiom(export_name="mul_assoc", levels=["u"])
def r_mul_assoc(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R, b: R, c: R) -> lk.Prop:
    lk.goal_type((a * b) * c == a * (b * c))

@lk.axiom(export_name="one_mul", levels=["u"])
def r_one_mul(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type(1 * a == a)

@lk.axiom(export_name="mul_one", levels=["u"])
def r_mul_one(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type(a * 1 == a)

@lk.axiom(export_name="zero_mul", levels=["u"])
def r_zero_mul(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type(0 * a == 0)

@lk.axiom(export_name="mul_zero", levels=["u"])
def r_mul_zero(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R) -> lk.Prop:
    lk.goal_type(a * 0 == 0)

@lk.axiom(export_name="right_distrib", levels=["u"])
def r_right_distrib(R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))], cr: lk.Inst[CommRing["u"](R)], a: R, b: R, c: R) -> lk.Prop:
    lk.goal_type((a + b) * c == a * c + b * c)
"#;
    compile_module(env, ring_py).expect("seed abstract CommRing laws");
}
// ============================================================================
// Category 1: Trust Footprint & Hole Rejection (`lk.todo`, unauthorized axioms)
// ============================================================================

#[test]
fn cat1_todo_rejected_in_verify_but_tainted_in_check() {
    let _driver_guard = DRIVER_SESSION_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let mut env = build_algebraic_test_env();
    let mark = env.checkpoint();
    let src = r#"
import leanker as lk

@lk.theorem(export_name="TodoBogus")
def todo_bogus(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.goal_type(a == b)
    return lk.todo()
"#;

    // 1. Strict `Verify` mode MUST reject `lk.todo()` and roll back cleanly.
    let mut masks = HashMap::new();
    let mut ax_names = Vec::new();
    let err = compile_module_in_session(
        &mut env,
        &mut masks,
        &mut ax_names,
        src,
        CompileMode::Verify,
    )
    .expect_err("Verify mode must reject lk.todo()");
    assert!(
        err.to_string().contains("lk.todo"),
        "unexpected error: {err}"
    );
    env.rollback(&mark);
    assert!(!has_const(&env, "TodoBogus"));

    // 2. Fast `Check` mode admits with `TODO_HOLE_BIT` taint propagated to dependents.
    let src_chain = r#"
import leanker as lk

@lk.theorem(export_name="TodoStep")
def todo_step(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.goal_type(a == b)
    return lk.todo()

@lk.theorem(export_name="TodoDownstream")
def todo_downstream(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.goal_type(a == b)
    return TodoStep(a, b)
"#;
    let compiled = compile_module_in_session(
        &mut env,
        &mut masks,
        &mut ax_names,
        src_chain,
        CompileMode::Check,
    )
    .expect("Check mode must type-check downstream of lk.todo()");
    assert_eq!(compiled.compiled_constants.len(), 2);
    let step_id = leanker::syntax::lookup_dotted_name(&env.names, "TodoStep").expect("TodoStep");
    let down_id =
        leanker::syntax::lookup_dotted_name(&env.names, "TodoDownstream").expect("TodoDownstream");
    assert_ne!(
        masks.get(&step_id).copied().unwrap_or(0) & TODO_HOLE_BIT,
        0,
        "TodoStep must carry TODO_HOLE_BIT"
    );
    assert_ne!(
        masks.get(&down_id).copied().unwrap_or(0) & TODO_HOLE_BIT,
        0,
        "TodoDownstream must inherit TODO_HOLE_BIT taint"
    );
}

#[test]
fn cat1_unauthorized_axiom_and_missing_constant_detected() {
    let mut env = build_algebraic_test_env();
    let mut masks = HashMap::new();
    let mut ax_names = Vec::new();
    let smuggle_src = r#"
import leanker as lk

@lk.axiom(export_name="SmuggledCheat")
def smuggled_cheat() -> lk.Prop:
    lk.goal_type(__kwFalse__)

@lk.theorem(export_name="FakeFalse")
def fake_false() -> lk.Prop:
    lk.goal_type(__kwFalse__)
    return SmuggledCheat
"#;
    compile_module_in_session(
        &mut env,
        &mut masks,
        &mut ax_names,
        smuggle_src,
        CompileMode::Verify,
    )
    .expect("compile with axiom mask tracking");
    let fake_id = leanker::syntax::lookup_dotted_name(&env.names, "FakeFalse").expect("FakeFalse");
    // Bit 31 (custom axiom mask bit) must flag unauthorized `@lk.axiom` dependencies!
    assert_ne!(
        masks.get(&fake_id).copied().unwrap_or(0),
        0,
        "custom @lk.axiom must taint dependent theorem bitmask"
    );

    let unknown_src = r#"
import leanker as lk

@lk.theorem(export_name="UseGhost")
def use_ghost() -> lk.Prop:
    lk.goal_type(__kwTrue__)
    return NonExistentOracleConst()
"#;
    assert!(
        compile_module(&mut env, unknown_src).is_err(),
        "must reject undeclared constant reference"
    );
}

// ============================================================================
// Category 2: Termination, Positivity & Universe Paradoxes
// ============================================================================

#[test]
fn cat2_self_recursion_non_positive_inductive_and_girard_rejected() {
    let mut env = build_algebraic_test_env();
    let mark = env.checkpoint();

    // 1. General self-recursive function definition (`def bad(n): return bad(n)`) MUST fail.
    let rec_src = r#"
import leanker as lk

def loop_forever(n: lk.Nat) -> lk.Nat:
    return loop_forever(n)
"#;
    assert!(
        compile_module(&mut env, rec_src).is_err(),
        "general non-structural self-recursion must be rejected"
    );
    env.rollback(&mark);

    // 2. Non-strictly-positive inductive `type Bad = Mk(f=lk.implies(Bad, __kwFalse__))` MUST fail.
    let non_pos_src = r#"
import leanker as lk

type Bad = Mk(f=lk.implies(Bad, __kwFalse__))
"#;
    assert!(
        compile_module(&mut env, non_pos_src).is_err(),
        "non-strictly-positive inductive occurrence must be rejected by kernel"
    );
    env.rollback(&mark);

    // 3. Universe inconsistency (`Prop : Prop`, i.e., `Sort(0)` inhabited as `Sort(0)`) MUST fail.
    let girard_src = r#"
import leanker as lk

def prop_in_prop() -> lk.Prop:
    return lk.Prop
"#;
    assert!(
        compile_module(&mut env, girard_src).is_err(),
        "Sort(0) : Sort(1) cannot inhabit Sort(0)"
    );
}

// ============================================================================
// Category 3: Restricted `lk.Struct` & Exhaustive `match` Enforcement
// ============================================================================

#[test]
fn cat3_arbitrary_oop_class_and_unsound_match_rejected() {
    let mut env = build_algebraic_test_env();
    let mark = env.checkpoint();

    // 1. `class` without `(lk.Struct)` base MUST fail.
    let bare_class = r#"
import leanker as lk

class BareClass:
    x: lk.Nat
"#;
    assert!(
        compile_module(&mut env, bare_class).is_err(),
        "class without lk.Struct base must be rejected"
    );
    env.rollback(&mark);

    // 2. `class S(lk.Struct)` containing OOP `def` method MUST fail.
    let method_class = r#"
import leanker as lk

class BadStruct(lk.Struct):
    x: lk.Nat
    def mutate(self) -> lk.Nat:
        return self.x
"#;
    assert!(
        compile_module(&mut env, method_class).is_err(),
        "OOP methods inside lk.Struct must be rejected"
    );
    env.rollback(&mark);

    // 3. Non-exhaustive `match` missing a constructor arm MUST fail.
    let missing_arm = r#"
import leanker as lk

type Bit = ZeroBit | OneBit

def broken_match(b: Bit) -> lk.Nat:
    match b:
        case Bit.ZeroBit():
            return 0
"#;
    assert!(
        compile_module(&mut env, missing_arm).is_err(),
        "non-exhaustive match must be rejected"
    );
    env.rollback(&mark);

    // 4. Wildcard `case _:` in `match` MUST fail.
    let wildcard_arm = r#"
import leanker as lk

type Bit = ZeroBit | OneBit

def wildcard_match(b: Bit) -> lk.Nat:
    match b:
        case _:
            return 0
"#;
    assert!(
        compile_module(&mut env, wildcard_arm).is_err(),
        "wildcard match arm must be rejected"
    );
    env.rollback(&mark);

    // 5. Large elimination from `Prop`-valued `Exists` into `Type 0` (`lk.Nat`) MUST fail!
    let prop_elim = r#"
import leanker as lk

def extract_witness_from_prop(h: Exists[1](lk.Nat, lambda n: n == n)) -> lk.Nat:
    match h:
        case Exists.intro(w, hw):
            return w
"#;
    assert!(
        compile_module(&mut env, prop_elim).is_err(),
        "Prop -> Type large elimination on Exists must be rejected by recursor universe levels"
    );
    env.rollback(&mark);
}

// ============================================================================
// Category 4: Invalid Solver Claims Must Be Rejected (`ring`, `linarith`, `simp`, `refl`)
// ============================================================================

#[test]
fn cat4_invalid_ring_linarith_simp_and_refl_rejected() {
    let mut env = build_algebraic_test_env();
    let mark = env.checkpoint();

    let bad_ring_nat = r#"
import leanker as lk

@lk.theorem(export_name="BogusRingNat")
def bogus_ring_nat(x: lk.Nat, y: lk.Nat) -> lk.Prop:
    lk.goal_type((x + y) * (x + y) == x * x + y * y)
    return lk.ring()
"#;
    assert!(
        compile_module(&mut env, bad_ring_nat).is_err(),
        "lk.ring() must reject non-identity over Nat"
    );
    env.rollback(&mark);

    let bad_ring_abs = r#"
import leanker as lk

@lk.theorem(export_name="BogusRingAbs", levels=["u"])
def bogus_ring_abs(
    R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))],
    cr: lk.Inst[CommRing["u"](R)],
    a: R,
    b: R,
) -> lk.Prop:
    lk.goal_type((a + b) * (a - b) == a * a + b * b)
    return lk.ring()
"#;
    assert!(
        compile_module(&mut build_comm_ring_test_env(), bad_ring_abs).is_err(),
        "lk.ring() must reject non-identity over abstract CommRing"
    );
    env.rollback(&mark);

    let bad_linarith = r#"
import leanker as lk

@lk.theorem(export_name="BogusLinarith")
def bogus_linarith(x: lk.Nat, y: lk.Nat) -> lk.Prop:
    lk.requires(x <= y)
    lk.goal_type(x < y)
    return lk.linarith()
"#;
    assert!(
        compile_module(&mut env, bad_linarith).is_err(),
        "lk.linarith() must reject unentailed strict inequality"
    );
    env.rollback(&mark);

    let bad_simp = r#"
import leanker as lk

@lk.theorem(export_name="BogusSimp")
def bogus_simp(x: lk.Nat, y: lk.Nat) -> lk.Prop:
    lk.goal_type(x + 1 == y + 1)
    return lk.simp()
"#;
    assert!(
        compile_module(&mut env, bad_simp).is_err(),
        "lk.simp() must reject unproved equality"
    );
    env.rollback(&mark);

    let bad_refl = r#"
import leanker as lk

@lk.theorem(export_name="BogusRefl")
def bogus_refl(x: lk.Nat) -> lk.Prop:
    lk.goal_type(x == x + 1)
    return lk.refl()
"#;
    assert!(
        compile_module(&mut env, bad_refl).is_err(),
        "lk.refl() must reject non-definitional equality"
    );
    env.rollback(&mark);
}

// ============================================================================
// Category 5: `EnvMark` Single-Table Rollback & `VerifierSession` Isolation
// ============================================================================

#[test]
fn cat5_envmark_rollback_and_driver_session_isolation() {
    let _driver_guard = DRIVER_SESSION_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    let mut env = build_algebraic_test_env();
    let mark = env.checkpoint();

    let transient_mod = r#"
import leanker as lk

class TempPair(lk.Struct):
    a: lk.Nat
    b: lk.Nat

type TempOpt = NoneOpt | SomeOpt(v=lk.Nat)

@lk.theorem(export_name="TempThm")
def temp_thm(x: lk.Nat) -> lk.Prop:
    lk.goal_type(x == x)
    return lk.refl()
"#;
    compile_module(&mut env, transient_mod).expect("compile transient declarations");
    assert!(has_const(&env, "TempPair"));
    assert!(has_const(&env, "TempPair.rec"));
    assert!(has_const(&env, "TempOpt"));
    assert!(has_const(&env, "TempThm"));

    // Roll back single-owner `Environment` + `NameBank` + `ExprBank` + `LevelBank`.
    env.rollback(&mark);
    assert!(!has_const(&env, "TempPair"));
    assert!(!has_const(&env, "TempPair.mk"));
    assert!(!has_const(&env, "TempPair.rec"));
    assert!(!has_const(&env, "TempOpt"));
    assert!(!has_const(&env, "TempThm"));
    assert!(leanker::syntax::lookup_dotted_name(&env.names, "TempThm").is_none());

    // Re-declare `TempPair` with incompatible field types to prove zero ghost collisions.
    let incompat_mod = r#"
import leanker as lk

class TempPair(lk.Struct):
    only_prop: lk.Prop
"#;
    compile_module(&mut env, incompat_mod).expect("re-declare TempPair cleanly after rollback");
    env.rollback(&mark);

    // Exercise `driver::run_json_cmd` warm `VerifierSession` cache & cross-run isolation.
    let r1 = leanker::driver::run_json_cmd(
        r#"{"cmd":"verify","inline_sources":["import leanker as lk\n@lk.axiom(export_name=\"EphemeralAx\")\ndef eph() -> lk.Prop: ...\n"]}"#,
    );
    assert!(r1.contains("\"ok\":true"), "driver run 1 failed: {r1}");

    let r2 = leanker::driver::run_json_cmd(
        r#"{"cmd":"verify","inline_sources":["import leanker as lk\n@lk.theorem(export_name=\"LeakProbe\")\ndef probe() -> lk.Prop:\n    lk.goal_type(EphemeralAx)\n    return EphemeralAx\n"]}"#,
    );
    assert!(
        r2.contains("\"ok\":false"),
        "EphemeralAx leaked across VerifierSession runs: {r2}"
    );
    let r3 = leanker::driver::run_json_cmd(
        r#"{"cmd":"check","inline_sources":["import leanker as lk\n"]}"#,
    );
    assert!(
        r3.contains("\"ok\":true") && r3.contains("\"sessionHit\":true"),
        "third run must hit cached VerifierSession: {r3}"
    );
}

// ============================================================================
// Positive Certifying Suite: certifying `ring`, `linarith`, `simp`,
// `lk.Struct` projections, and `type ... match/case`
// ============================================================================

#[test]
fn positive_solvers_struct_and_match_under_arena_rollback_pressure() {
    let mut env = build_comm_ring_test_env();
    let mut masks = HashMap::new();
    let mut ax_names = Vec::new();

    let verified_src = r#"
import leanker as lk

class NatPair(lk.Struct):
    fst: lk.Nat
    snd: lk.Nat

type OptNat = NoneNat | SomeNat(val=lk.Nat)

def unwrap_or_zero(o: OptNat) -> lk.Nat:
    match o:
        case OptNat.NoneNat():
            return 0
        case OptNat.SomeNat(v):
            return v

@lk.theorem(export_name="StructAndMatchCert")
def struct_and_match_cert() -> lk.Prop:
    lk.goal_type(NatPair(7, 9).fst == unwrap_or_zero(OptNat.SomeNat(7)))
    return lk.refl()

@lk.theorem(export_name="SimpCongrCert")
def simp_congr_cert(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.goal_type((a + 0) + (0 + b) == a + b)
    return lk.simp(Nat.add_zero, Nat.zero_add)

@lk.theorem(export_name="RingNatBinomialCert")
def ring_nat_binomial(x: lk.Nat, y: lk.Nat) -> lk.Prop:
    lk.goal_type((x + y) * (x + y) == x * x + 2 * x * y + y * y)
    return lk.ring()

@lk.theorem(export_name="RingSharedDagCert")
def ring_shared_dag(x: lk.Nat) -> lk.Prop:
    d0 = x + 1
    d1 = d0 + d0
    d2 = d1 + d1
    d3 = d2 + d2
    d4 = d3 + d3
    d5 = d4 + d4
    d6 = d5 + d5
    d7 = d6 + d6
    d8 = d7 + d7
    d9 = d8 + d8
    lk.goal_type(d9 == 512 * x + 512)
    return lk.ring()

@lk.theorem(export_name="RingAbstractCommRingCert", levels=["u"])
def ring_abstract_comm_ring(
    R: lk.Impl[lk._raw.sort(lk._raw.lsucc("u"))],
    cr: lk.Inst[CommRing["u"](R)],
    a: R,
    b: R,
) -> lk.Prop:
    lk.goal_type((a + b) * (a - b) == a * a - b * b)
    return lk.ring()

@lk.theorem(export_name="LinarithChainWithDistractorsCert")
def linarith_chain(
    x: lk.Nat,
    y: lk.Nat,
    z: lk.Nat,
    w: lk.Nat,
    u0: lk.Nat,
    u1: lk.Nat,
    u2: lk.Nat,
    u3: lk.Nat,
    u4: lk.Nat,
    u5: lk.Nat,
) -> lk.Prop:
    lk.requires(x <= y, y < z, z <= w, u0 <= u1, u1 <= u2, u2 <= u3, u3 <= u4, u4 <= u5)
    lk.goal_type(x < w)
    return lk.linarith()

@lk.theorem(export_name="LinarithContradictionCert")
def linarith_contradiction(a: lk.Nat, b: lk.Nat) -> lk.Prop:
    lk.requires(a < b, b <= a)
    lk.goal_type(__kwFalse__)
    return lk.linarith()
"#;

    let compiled = compile_module_in_session(
        &mut env,
        &mut masks,
        &mut ax_names,
        verified_src,
        CompileMode::Verify,
    )
    .expect("all positive certifying theorems must compile and type-check in kernel");
    assert!(
        compiled.compiled_constants.len() >= 9,
        "compiled count: {}",
        compiled.compiled_constants.len()
    );

    // Zero sorryAx or custom unauthorized axiom bits on purely constructive proofs
    for thm in [
        "StructAndMatchCert",
        "SimpCongrCert",
        "RingNatBinomialCert",
        "RingSharedDagCert",
    ] {
        let id = leanker::syntax::lookup_dotted_name(&env.names, thm).expect(thm);
        assert_eq!(
            masks.get(&id).copied().unwrap_or(0) & TODO_HOLE_BIT,
            0,
            "{thm} must not carry TODO_HOLE_BIT"
        );
    }
    assert!(
        !has_const(&env, "sorryAx"),
        "kernel environment must contain zero sorryAx"
    );
}

#[test]
fn cat5_warm_session_70_round_axiom_loop_zero_wraparound_or_leak() {
    let _driver_guard = DRIVER_SESSION_TEST_LOCK
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    for round in 0..70 {
        let req = format!(
            "{{\"cmd\":\"verify\",\"inline_sources\":[\"import leanker as lk\\n@lk.axiom(export_name=\\\"RoundAx_{round}\\\")\\ndef rax() -> lk.Prop: ...\\n\"]}}"
        );
        let resp = leanker::driver::run_json_cmd(&req);
        assert!(resp.contains("\"ok\":true"), "round {round} failed: {resp}");
        if round > 0 {
            assert!(
                resp.contains("\"sessionHit\":true"),
                "round {round} missed cache: {resp}"
            );
        }
    }
    let probe = leanker::driver::run_json_cmd(
        r#"{"cmd":"verify","inline_sources":["import leanker as lk\n@lk.theorem(export_name=\"Probe70\")\ndef p() -> lk.Prop:\n    lk.goal_type(RoundAx_0)\n    return RoundAx_0\n"]}"#,
    );
    assert!(
        probe.contains("\"ok\":false"),
        "RoundAx_0 leaked after 70 warm sessions: {probe}"
    );
}

#[test]
#[should_panic(expected = "nested checkpoint with dirty")]
fn cat5_nested_dirty_checkpoint_traps_deterministically() {
    let mut env = build_algebraic_test_env();
    let _m0 = env.checkpoint();
    let dirty_src =
        "import leanker as lk\n@lk.axiom(export_name=\"DirtyAx\")\ndef d() -> lk.Prop: ...\n";
    compile_module(&mut env, dirty_src).expect("compile dirty overlay decl");
    let _m1 = env.checkpoint();
}

#[test]
#[should_panic(expected = "dirty LevelScratch")]
fn cat6_dirty_level_scratch_imax_split_monotonic_bank_growth_traps() {
    use leanker::syntax::{
        ANON_NAME, LEVEL_ONE, LevelBank, LevelScratch, NameBank, intern_level_imax,
        intern_level_param, intern_name_str, level_leq,
    };
    let mut names = NameBank::new();
    let name_p = intern_name_str(&mut names, ANON_NAME, "p");
    let name_q = intern_name_str(&mut names, ANON_NAME, "q");
    let mut bank = LevelBank::new();
    let p = intern_level_param(&mut bank, name_p);
    let im = intern_level_imax(&mut bank, LEVEL_ONE, p);
    let mut scratch = LevelScratch::new(&bank);
    let _ = level_leq(&bank, &mut scratch, im, p);
    let q = intern_level_param(&mut bank, name_q);
    // Must trap rather than letting scratch overlay Succ(p) shadow permanent Param(q)!
    let _ = level_leq(&bank, &mut scratch, LEVEL_ONE, q);
}

#[test]
#[should_panic(expected = "dirty LevelScratch")]
fn cat6_dirty_level_scratch_param_bit_growth_merge_traps() {
    use leanker::syntax::{
        ANON_NAME, LevelBank, LevelMut, LevelScratch, NameBank, intern_level_param,
        intern_name_str, merge_level_scratch,
    };
    let mut names = NameBank::new();
    let name_p = intern_name_str(&mut names, ANON_NAME, "p");
    let name_q = intern_name_str(&mut names, ANON_NAME, "q");
    let mut bank = LevelBank::new();
    let mut scratch = LevelScratch::new(&bank);
    let _ = intern_level_param(&mut (&bank, &mut scratch), name_p);
    // Mutating bank's parameter table alone (without adding a node) still invalidates base_mark.
    let _ = bank.bit_for_param(name_q);
    merge_level_scratch(&mut bank, &mut scratch);
}

#[test]
#[should_panic(expected = "subst_level arity mismatch")]
fn cat6_subst_level_arity_mismatch_traps() {
    use leanker::syntax::{
        ANON_NAME, LEVEL_ZERO, LevelBank, NameBank, intern_name_str, subst_level,
    };
    let mut names = NameBank::new();
    let p = intern_name_str(&mut names, ANON_NAME, "p");
    let mut bank = LevelBank::new();
    let _ = subst_level(&mut bank, LEVEL_ZERO, &[p], &[]);
}

#[test]
fn cat6_level_scratch_sync_monotonic_growth_and_unnormalized_imax_zero() {
    use leanker::syntax::{
        ANON_NAME, LEVEL_ONE, LEVEL_ZERO, LevelBank, LevelMut, LevelScratch, LevelView, NameBank,
        intern_level_imax, intern_level_max, intern_level_param, intern_level_succ,
        intern_name_str, level_eq, level_leq, level_view, subst_level, sync_level_scratch_base,
    };
    let mut names = NameBank::new();
    let name_p = intern_name_str(&mut names, ANON_NAME, "p");
    let name_q = intern_name_str(&mut names, ANON_NAME, "q");
    let mut bank = LevelBank::new();
    // Empty scratch survives monotonic LevelBank growth across read, subst, intern, and leq.
    let mut empty_sc = LevelScratch::new(&bank);
    let p = intern_level_param(&mut bank, name_p);
    let sp = intern_level_succ(&mut bank, p);
    assert_eq!(level_view(&(&bank, &empty_sc), p), LevelView::Param(name_p));
    assert!(level_leq(&bank, &mut empty_sc, p, sp));
    assert_eq!(
        subst_level(&mut (&bank, &mut empty_sc), sp, &[name_p], &[LEVEL_ZERO]),
        LEVEL_ONE
    );
    let _ = intern_level_max(&mut (&bank, &mut empty_sc), p, LEVEL_ONE);

    // Dirty scratch after imax-split resets cleanly via sync_level_scratch_base and rejects 1 <= q.
    let im = intern_level_imax(&mut bank, LEVEL_ONE, p);
    let mut dirty_sc = LevelScratch::new(&bank);
    assert!(level_leq(&bank, &mut dirty_sc, im, p));
    assert!(!dirty_sc.is_empty());
    let q = intern_level_param(&mut bank, name_q);
    assert!(sync_level_scratch_base(&bank, &mut dirty_sc));
    assert!(!level_leq(&bank, &mut dirty_sc, LEVEL_ONE, q));

    // Unnormalized Max(0, 0) and IMax(1, 0) via LevelMut::intern_view remain equal to 0.
    let raw_m00 = bank.intern_view(LevelView::Max(LEVEL_ZERO, LEVEL_ZERO));
    let raw_im10 = bank.intern_view(LevelView::IMax(LEVEL_ONE, LEVEL_ZERO));
    let mut sc = LevelScratch::new(&bank);
    assert!(level_eq(&bank, &mut sc, raw_m00, raw_im10));
    assert!(level_eq(&bank, &mut sc, raw_im10, LEVEL_ZERO));
}

// ============================================================================
// Category 7: `ExprBank` / `OpenExprScratch` / `WfExpr` / `ValBank` Isolation
// ============================================================================

#[test]
fn cat7_wf_expr_rejects_loose_bvar_oob_and_open_scratch_ids() {
    use leanker::Safety;
    use leanker::syntax::{ANON_NAME, LEVEL_ZERO, intern_level_param, intern_name_str};

    let mut env = build_algebraic_test_env();
    let prop = mk_sort(&mut env.exprs, &env.levels, LEVEL_ZERO);
    let wf = env
        .mint_wf(prop, &[], Safety::Safe)
        .expect("closed Prop is well-formed");
    assert_eq!(wf.id(), prop);

    let loose = mk_bvar(&mut env.exprs, 0);
    assert!(env.mint_wf(loose, &[], Safety::Safe).is_err());
    assert!(
        env.mint_wf(env.exprs.len() as u32, &[], Safety::Safe)
            .is_err()
    );
    assert!(env.mint_wf(0x8000_0000, &[], Safety::Safe).is_err());
    assert!(env.mint_wf(u32::MAX, &[], Safety::Safe).is_err());

    let p = intern_name_str(&mut env.names, ANON_NAME, "u_ghost");
    let up = intern_level_param(&mut env.levels, p);
    let bad_sort = mk_sort(&mut env.exprs, &env.levels, up);
    assert!(env.mint_wf(bad_sort, &[], Safety::Safe).is_err());
    assert!(env.mint_wf(bad_sort, &[p], Safety::Safe).is_ok());
}

#[test]
fn cat7_expr_bank_rewind_cleans_hashcons_bvar_lut_and_literals() {
    use leanker::syntax::{
        ExprBank, ExprView, LEVEL_ONE, LEVEL_ZERO, LevelBank, NatLit, expr_nat, expr_str,
        expr_view, intern_nat_expr, intern_str_expr, nat_shl, rewind_exprs,
    };

    let lvls = LevelBank::new();
    let mut bank = ExprBank::new();
    let base_sort = mk_sort(&mut bank, &lvls, LEVEL_ZERO);
    let mark = bank.mark();
    let ep0 = bank.epoch();

    let b7 = mk_bvar(&mut bank, 7);
    let big = nat_shl(&NatLit::ONE, &NatLit::from_u64(130)).expect("big nat");
    let en = intern_nat_expr(&mut bank, big);
    let es = intern_str_expr(&mut bank, "ephemeral_str");
    let ea = mk_app(&mut bank, es, b7);
    assert!(ea > base_sort);

    rewind_exprs(&mut bank, mark);
    assert_eq!(bank.len(), 1);
    assert!(bank.epoch() > ep0);

    // Recycled slot at index 1 must hold the newly interned term with zero stale LUT/table hit.
    let s1 = mk_sort(&mut bank, &lvls, LEVEL_ONE);
    assert_eq!(s1, b7);
    assert_eq!(expr_view(&bank, s1), ExprView::Sort(LEVEL_ONE));
    let b7_fresh = mk_bvar(&mut bank, 7);
    assert_ne!(b7_fresh, s1);
    assert_eq!(expr_view(&bank, b7_fresh), ExprView::BVar(7));

    let en2 = intern_nat_expr(&mut bank, NatLit::from_u64(99));
    let ExprView::NatVal(nid2) = expr_view(&bank, en2) else {
        panic!("expected NatVal");
    };
    assert_eq!(expr_nat(&bank, nid2).as_u64(), Some(99));
    let es2 = intern_str_expr(&mut bank, "fresh_str");
    let ExprView::StrVal(sid2) = expr_view(&bank, es2) else {
        panic!("expected StrVal");
    };
    assert_eq!(expr_str(&bank, sid2), "fresh_str");
    let _ = en;
}

#[test]
#[should_panic(expected = "unabstracted TAG_FVAR")]
fn cat7_unabstracted_fvar_escape_from_scoped_expr_traps() {
    let mut env = build_algebraic_test_env();
    let prop = mk_sort(&mut env.exprs, &env.levels, leanker::syntax::LEVEL_ZERO);
    let _ = env.with_scoped_expr(|sess| {
        let (_fv, fv_e) = sess.push_binder_open(prop, None);
        Ok::<_, ()>(fv_e)
    });
}

#[test]
fn cat7_open_scratch_survives_rollback_without_stale_epoch_collision() {
    use leanker::Safety;
    use leanker::syntax::LEVEL_ZERO;

    let mut env = build_algebraic_test_env();
    let mark = env.checkpoint();

    let e1 = env
        .with_scoped_expr(|sess| {
            let prop = sess.tc.mk_sort(LEVEL_ZERO);
            let (_fv, fv_e) = sess.push_binder_open(prop, None);
            let closed_body = sess.close_to_bvars(fv_e);
            sess.pop_binder();
            Ok::<_, ()>(
                sess.tc
                    .exprs
                    .mk_lam(0, BinderInfo::Default, prop, closed_body),
            )
        })
        .expect("commit first scoped expr");
    assert_eq!(e1 & 0x8000_0000, 0);
    assert!(env.check_expr_wf(e1, &[], Safety::Safe).is_ok());

    env.rollback(&mark);

    let e2 = env
        .with_scoped_expr(|sess| {
            let prop = sess.tc.mk_sort(LEVEL_ZERO);
            let (_fv, fv_e) = sess.push_binder_open(prop, None);
            let closed_body = sess.close_to_bvars(fv_e);
            sess.pop_binder();
            Ok::<_, ()>(
                sess.tc
                    .exprs
                    .mk_pi(0, BinderInfo::Default, prop, closed_body),
            )
        })
        .expect("commit second scoped expr after rollback");
    assert_eq!(e2 & 0x8000_0000, 0);
    assert!(env.check_expr_wf(e2, &[], Safety::Safe).is_ok());
}
