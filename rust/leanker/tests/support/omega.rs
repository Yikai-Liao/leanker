//! Shared minimal kernel environment for omega integration tests.
// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! 5-category Must-Reject adversarial soundness suite and certifying
//! solver (`ring`, `linarith`, `simp`), `lk.Struct` / `match`, and `EnvMark` tests.

use leanker::induct::{RawCtor, RawIndType, declare_inductive};
use leanker::{BinderInfo, ConstantInfo, DeclKind, DeclSigMeta, Environment, ParamMeta, Safety};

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
pub(crate) fn build_algebraic_test_env() -> Environment {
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
    let b3 = env.exprs.mk_bvar(3);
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
    seed_order_and_algebra_axioms(env, nat_c, add_c);
}

fn seed_order_and_algebra_axioms(env: &mut Environment, nat: u32, add: u32) {
    use leanker::syntax::{LEVEL_ONE, LEVEL_ZERO, intern_dotted_name};
    let explicit = BinderInfo::Default;
    let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let nat_prop = env.exprs.mk_pi(0, explicit, nat, prop);
    let relation = env.exprs.mk_pi(0, explicit, nat, nat_prop);
    for name in ["Nat.le", "Nat.lt"] {
        add_axiom_with_sig(env, name, vec![], relation, &[explicit; 2]);
    }
    let [mul, le, lt, zero, succ, eq, falsity] = [
        ("Nat.mul", &[][..]),
        ("Nat.le", &[]),
        ("Nat.lt", &[]),
        ("Nat.zero", &[]),
        ("Nat.succ", &[]),
        ("Eq", &[LEVEL_ONE]),
        ("False", &[]),
    ]
    .map(|(name, levels)| {
        let id = intern_dotted_name(&mut env.names, name);
        env.exprs.mk_const(&env.levels, id, levels)
    });
    let eq = env.exprs.mk_app(eq, nat);
    let one = env.exprs.mk_app(succ, zero);
    // Each proposition below starts in the Nat parameter context. Shift it
    // under the preceding hypotheses when constructing the final telescope.
    macro_rules! term {
        (($head:ident $lhs:tt $rhs:tt)) => {{
            let lhs = term!($lhs);
            let rhs = term!($rhs);
            env.exprs.mk_app_many($head, &[lhs, rhs])
        }};
        ($atom:ident) => {
            $atom
        };
    }
    macro_rules! law {
        ($name:literal [$($param:ident),*] [$($hyp:tt),*] $goal:tt) => {{
            let params: &[&str] = &[$(stringify!($param)),*];
            let count = params.len();
            let mut indices = (0..count as u32).rev();
            $(let $param = env.exprs.mk_bvar(indices.next().unwrap());)*
            assert!(indices.next().is_none());
            let hyps: &[u32] = &[$(term!($hyp)),*];
            let goal = term!($goal);
            let mut ty = env.exprs.lift_loose_bvars(goal, 0, hyps.len() as u32);
            for (i, &hyp) in hyps.iter().enumerate().rev() {
                let hyp = env.exprs.lift_loose_bvars(hyp, 0, i as u32);
                ty = env.exprs.mk_pi(0, explicit, hyp, ty);
            }
            for _ in 0..count {
                ty = env.exprs.mk_pi(0, explicit, nat, ty);
            }
            add_axiom_with_sig(env, concat!("Nat.", $name), vec![], ty,
                &vec![explicit; count + hyps.len()]);
        }};
    }
    law!("add_comm" [a,b] [] (eq (add a b) (add b a)));
    law!("add_assoc" [a,b,c] [] (eq (add (add a b) c) (add a (add b c))));
    law!("zero_add" [a] [] (eq (add zero a) a));
    law!("add_zero" [a] [] (eq (add a zero) a));
    law!("mul_comm" [a,b] [] (eq (mul a b) (mul b a)));
    law!("mul_assoc" [a,b,c] [] (eq (mul (mul a b) c) (mul a (mul b c))));
    law!("one_mul" [a] [] (eq (mul one a) a));
    law!("mul_one" [a] [] (eq (mul a one) a));
    law!("zero_mul" [a] [] (eq (mul zero a) zero));
    law!("mul_zero" [a] [] (eq (mul a zero) zero));
    law!("right_distrib" [a,b,c] [] (eq (mul (add a b) c) (add (mul a c) (mul b c))));
    law!("le_refl" [a] [] (le a a));
    law!("le_trans" [a,b,c] [(le a b),(le b c)] (le a c));
    law!("le_antisymm" [a,b] [(le a b),(le b a)] (eq a b));
    law!("le_of_lt" [a,b] [(lt a b)] (le a b));
    law!("lt_of_lt_of_le" [a,b,c] [(lt a b),(le b c)] (lt a c));
    law!("lt_of_le_of_lt" [a,b,c] [(le a b),(lt b c)] (lt a c));
    law!("add_le_add" [a,b,c,d] [(le a b),(le c d)] (le (add a c) (add b d)));
    law!("add_lt_add" [a,b,c,d] [(lt a b),(lt c d)] (lt (add a c) (add b d)));
    law!("add_lt_add_of_lt_of_le" [a,b,c,d] [(lt a b),(le c d)] (lt (add a c) (add b d)));
    law!("add_lt_add_of_le_of_lt" [a,b,c,d] [(le a b),(lt c d)] (lt (add a c) (add b d)));
    law!("le_of_add_le_add_right" [a,b,c] [(le (add a b) (add c b))] (le a c));
    law!("lt_of_add_lt_add_right" [a,b,c] [(lt (add a b) (add c b))] (lt a c));
    law!("succ_le_of_lt" [a,b] [(lt a b)] (le (add a one) b));
    law!("zero_le" [a] [] (le zero a));
    law!("zero_lt_one" [] [] (lt zero one));
    law!("lt_irrefl" [a] [(lt a a)] falsity);
}
