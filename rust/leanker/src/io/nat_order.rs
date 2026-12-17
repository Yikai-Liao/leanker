// SPDX-License-Identifier: BSD-2-Clause

use crate::{BinderInfo, ConstantInfo, DeclKind, Environment, Reducibility, Safety};

fn name(env: &mut Environment, value: &str) -> u32 {
    crate::syntax::intern_dotted_name(&mut env.names, value)
}

fn constant(env: &mut Environment, value: &str) -> u32 {
    let id = name(env, value);
    env.exprs.mk_const(&env.levels, id, &[])
}

fn add_def(
    env: &mut Environment,
    value: &str,
    ty: u32,
    body: u32,
    reducibility: Reducibility,
) -> Result<(), String> {
    let id = name(env, value);
    crate::add_decl_checked(
        env,
        ConstantInfo {
            name: id,
            level_params: Vec::new(),
            ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(body),
                reducibility,
            },
        },
    )
}

pub(super) fn register_nat_order_and_pow(env: &mut Environment) -> Result<(), String> {
    let nat = env.exprs.mk_const(&env.levels, env.wk.nat, &[]);
    let zero = env.exprs.mk_const(&env.levels, env.wk.nat_zero, &[]);
    let succ = env.exprs.mk_const(&env.levels, env.wk.nat_succ, &[]);
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let b2 = env.exprs.mk_bvar(2);
    let b3 = env.exprs.mk_bvar(3);
    let nat_to_nat = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat);
    let bin_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat_to_nat);
    let rec_id = name(env, "Nat.rec");
    let rec = env
        .exprs
        .mk_const(&env.levels, rec_id, &[crate::syntax::LEVEL_ONE]);
    let motive = env.exprs.mk_lam(0, BinderInfo::Default, nat, nat);
    let one = env.exprs.mk_app(succ, zero);
    let mul = constant(env, "Nat.mul");
    let step_body = env.exprs.mk_app_many(mul, &[b0, b3]);
    let step_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat, step_body);
    let step = env.exprs.mk_lam(0, BinderInfo::Default, nat, step_inner);
    let rec_body = env.exprs.mk_app_many(rec, &[motive, one, step, b0]);
    let pow_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, rec_body);
    let pow_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, pow_a);
    add_def(env, "Nat.pow", bin_ty, pow_body, Reducibility::Regular(3))?;

    let bool_ty = constant(env, "Bool");
    let beq = constant(env, "Nat.beq");
    let sub = constant(env, "Nat.sub");
    let difference = env.exprs.mk_app_many(sub, &[b1, b0]);
    let beq_body = env.exprs.mk_app_many(beq, &[difference, zero]);
    let ble_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, beq_body);
    let ble_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, ble_a);
    let nat_to_bool = env.exprs.mk_pi(0, BinderInfo::Default, nat, bool_ty);
    let bool_bin_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat_to_bool);
    add_def(
        env,
        "Nat.ble",
        bool_bin_ty,
        ble_body,
        Reducibility::Regular(3),
    )?;

    let ble = constant(env, "Nat.ble");
    let succ_a = env.exprs.mk_app(succ, b1);
    let blt_call = env.exprs.mk_app_many(ble, &[succ_a, b0]);
    let blt_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, blt_call);
    let blt_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, blt_a);
    add_def(
        env,
        "Nat.blt",
        bool_bin_ty,
        blt_body,
        Reducibility::Regular(4),
    )?;

    let prop = env.exprs.mk_sort(&env.levels, crate::syntax::LEVEL_ZERO);
    let eq_id = name(env, "Eq");
    let eq = env
        .exprs
        .mk_const(&env.levels, eq_id, &[crate::syntax::LEVEL_ONE]);
    let true_c = constant(env, "Bool.true");
    let ble = constant(env, "Nat.ble");
    let le_bool = env.exprs.mk_app_many(ble, &[b1, b0]);
    let le_prop = env.exprs.mk_app_many(eq, &[bool_ty, le_bool, true_c]);
    let le_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, le_prop);
    let le_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, le_a);
    let nat_to_prop = env.exprs.mk_pi(0, BinderInfo::Default, nat, prop);
    let prop_bin_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, nat_to_prop);
    add_def(env, "Nat.le", prop_bin_ty, le_body, Reducibility::Abbrev)?;

    let le = constant(env, "Nat.le");
    let succ_a = env.exprs.mk_app(succ, b1);
    let lt_call = env.exprs.mk_app_many(le, &[succ_a, b0]);
    let lt_a = env.exprs.mk_lam(0, BinderInfo::Default, nat, lt_call);
    let lt_body = env.exprs.mk_lam(0, BinderInfo::Default, nat, lt_a);
    add_def(env, "Nat.lt", prop_bin_ty, lt_body, Reducibility::Abbrev)?;

    let lt = constant(env, "Nat.lt");
    let le = constant(env, "Nat.le");
    let lt_d2 = env.exprs.mk_app_many(lt, &[b1, b0]);
    let succ_d2 = env.exprs.mk_app(succ, b1);
    let le_succ_d2 = env.exprs.mk_app_many(le, &[succ_d2, b0]);
    let lt_d3 = env.exprs.mk_app_many(lt, &[b2, b1]);
    let succ_d3 = env.exprs.mk_app(succ, b2);
    let le_succ_d3 = env.exprs.mk_app_many(le, &[succ_d3, b1]);
    let succ_le_inner = env.exprs.mk_pi(0, BinderInfo::Default, lt_d2, le_succ_d3);
    let succ_le_mid = env.exprs.mk_pi(0, BinderInfo::Default, nat, succ_le_inner);
    let succ_le_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, succ_le_mid);
    let h = env.exprs.mk_bvar(0);
    let h_lam = env.exprs.mk_lam(0, BinderInfo::Default, lt_d2, h);
    let b_lam = env.exprs.mk_lam(0, BinderInfo::Default, nat, h_lam);
    let succ_le_proof = env.exprs.mk_lam(0, BinderInfo::Default, nat, b_lam);
    let succ_le_name = name(env, "Nat.succ_le_of_lt");
    crate::add_theorem_checked(env, succ_le_name, Vec::new(), succ_le_ty, succ_le_proof)?;

    let lt_of_inner = env.exprs.mk_pi(0, BinderInfo::Default, le_succ_d2, lt_d3);
    let lt_of_mid = env.exprs.mk_pi(0, BinderInfo::Default, nat, lt_of_inner);
    let lt_of_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat, lt_of_mid);
    let h_lam = env.exprs.mk_lam(0, BinderInfo::Default, le_succ_d2, h);
    let b_lam = env.exprs.mk_lam(0, BinderInfo::Default, nat, h_lam);
    let lt_of_proof = env.exprs.mk_lam(0, BinderInfo::Default, nat, b_lam);
    let lt_of_name = name(env, "Nat.lt_of_succ_le");
    crate::add_theorem_checked(env, lt_of_name, Vec::new(), lt_of_ty, lt_of_proof)?;
    Ok(())
}
