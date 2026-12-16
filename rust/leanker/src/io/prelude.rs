// SPDX-License-Identifier: BSD-2-Clause

//! Construction of the verified core micro-prelude.

use crate::induct::{RawCtor, RawIndType, declare_inductive};
use crate::{BinderInfo, ConstantInfo, DeclKind, Environment, Reducibility, Safety};

fn pis(env: &mut Environment, bs: &[(BinderInfo, u32)], ret: u32) -> u32 {
    bs.iter()
        .rev()
        .fold(ret, |body, &(bi, dom)| env.exprs.mk_pi(0, bi, dom, body))
}

fn add_ind(env: &mut Environment, ty: RawIndType, ctors: Vec<RawCtor>) -> Result<(), String> {
    declare_inductive(env, vec![ty], ctors).map_err(|e| e.to_string())
}

/// Builds the zero-axiom core logic and equality prelude.
pub fn build_core_prelude() -> Result<Environment, String> {
    let mut env = Environment::new();
    let prop = env.exprs.mk_sort(&env.levels, crate::syntax::LEVEL_ZERO);
    let type0 = env.exprs.mk_sort(&env.levels, crate::syntax::LEVEL_ONE);

    let false_id = crate::syntax::intern_dotted_name(&mut env.names, "False");
    add_ind(
        &mut env,
        RawIndType {
            name: false_id,
            level_params: vec![],
            ty: prop,
            num_params: 0,
            num_indices: 0,
            all: vec![false_id],
            ctors: vec![],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![],
    )?;

    let true_id = crate::syntax::intern_dotted_name(&mut env.names, "True");
    let true_intro = crate::syntax::intern_dotted_name(&mut env.names, "True.intro");
    let true_c = env.exprs.mk_const(&env.levels, true_id, &[]);
    add_ind(
        &mut env,
        RawIndType {
            name: true_id,
            level_params: vec![],
            ty: prop,
            num_params: 0,
            num_indices: 0,
            all: vec![true_id],
            ctors: vec![true_intro],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![RawCtor {
            name: true_intro,
            level_params: vec![],
            ty: true_c,
            induct: true_id,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
            unsafe_decl: false,
        }],
    )?;

    let nat_id = env.wk.nat;
    let zero = env.wk.nat_zero;
    let succ = env.wk.nat_succ;
    let nat_c = env.exprs.mk_const(&env.levels, nat_id, &[]);
    let succ_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat_c, nat_c);
    add_ind(
        &mut env,
        RawIndType {
            name: nat_id,
            level_params: vec![],
            ty: type0,
            num_params: 0,
            num_indices: 0,
            all: vec![nat_id],
            ctors: vec![zero, succ],
            num_nested: 0,
            is_rec: true,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![
            RawCtor {
                name: zero,
                level_params: vec![],
                ty: nat_c,
                induct: nat_id,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                unsafe_decl: false,
            },
            RawCtor {
                name: succ,
                level_params: vec![],
                ty: succ_ty,
                induct: nat_id,
                cidx: 1,
                num_params: 0,
                num_fields: 1,
                unsafe_decl: false,
            },
        ],
    )?;

    let false_c = env.exprs.mk_const(&env.levels, false_id, &[]);
    let not_id = crate::syntax::intern_dotted_name(&mut env.names, "Not");
    let not_arg = env.exprs.mk_bvar(0);
    let not_body = env.exprs.mk_pi(0, BinderInfo::Default, not_arg, false_c);
    let not_val = env.exprs.mk_lam(0, BinderInfo::Default, prop, not_body);
    let not_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, prop);
    crate::add_decl_checked(
        &mut env,
        ConstantInfo {
            name: not_id,
            level_params: vec![],
            ty: not_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(not_val),
                reducibility: Reducibility::Abbrev,
            },
        },
    )?;

    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let b2 = env.exprs.mk_bvar(2);
    let b3 = env.exprs.mk_bvar(3);

    let and_id = crate::syntax::intern_dotted_name(&mut env.names, "And");
    let and_intro = crate::syntax::intern_dotted_name(&mut env.names, "And.intro");
    let and_c = env.exprs.mk_const(&env.levels, and_id, &[]);
    let and_ty = pis(
        &mut env,
        &[(BinderInfo::Default, prop), (BinderInfo::Default, prop)],
        prop,
    );
    let and_ret = env.exprs.mk_app_many(and_c, &[b3, b2]);
    let and_ctor = pis(
        &mut env,
        &[
            (BinderInfo::Implicit, prop),
            (BinderInfo::Implicit, prop),
            (BinderInfo::Default, b1),
            (BinderInfo::Default, b1),
        ],
        and_ret,
    );
    add_ind(
        &mut env,
        RawIndType {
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
        },
        vec![RawCtor {
            name: and_intro,
            level_params: vec![],
            ty: and_ctor,
            induct: and_id,
            cidx: 0,
            num_params: 2,
            num_fields: 2,
            unsafe_decl: false,
        }],
    )?;

    let or_id = crate::syntax::intern_dotted_name(&mut env.names, "Or");
    let inl = crate::syntax::intern_dotted_name(&mut env.names, "Or.inl");
    let inr = crate::syntax::intern_dotted_name(&mut env.names, "Or.inr");
    let or_c = env.exprs.mk_const(&env.levels, or_id, &[]);
    let or_ty = pis(
        &mut env,
        &[(BinderInfo::Default, prop), (BinderInfo::Default, prop)],
        prop,
    );
    let inl_ret = env.exprs.mk_app_many(or_c, &[b2, b1]);
    let inr_ret = env.exprs.mk_app_many(or_c, &[b2, b1]);
    let inl_ty = pis(
        &mut env,
        &[
            (BinderInfo::Implicit, prop),
            (BinderInfo::Implicit, prop),
            (BinderInfo::Default, b1),
        ],
        inl_ret,
    );
    let inr_ty = pis(
        &mut env,
        &[
            (BinderInfo::Implicit, prop),
            (BinderInfo::Implicit, prop),
            (BinderInfo::Default, b0),
        ],
        inr_ret,
    );
    add_ind(
        &mut env,
        RawIndType {
            name: or_id,
            level_params: vec![],
            ty: or_ty,
            num_params: 2,
            num_indices: 0,
            all: vec![or_id],
            ctors: vec![inl, inr],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![
            RawCtor {
                name: inl,
                level_params: vec![],
                ty: inl_ty,
                induct: or_id,
                cidx: 0,
                num_params: 2,
                num_fields: 1,
                unsafe_decl: false,
            },
            RawCtor {
                name: inr,
                level_params: vec![],
                ty: inr_ty,
                induct: or_id,
                cidx: 1,
                num_params: 2,
                num_fields: 1,
                unsafe_decl: false,
            },
        ],
    )?;

    let iff_id = crate::syntax::intern_dotted_name(&mut env.names, "Iff");
    let iff_intro = crate::syntax::intern_dotted_name(&mut env.names, "Iff.intro");
    let iff_c = env.exprs.mk_const(&env.levels, iff_id, &[]);
    let iff_ty = pis(
        &mut env,
        &[(BinderInfo::Default, prop), (BinderInfo::Default, prop)],
        prop,
    );
    let iff_ret = env.exprs.mk_app_many(iff_c, &[b3, b2]);
    let ab = env.exprs.mk_pi(0, BinderInfo::Default, b1, b1);
    let ba = env.exprs.mk_pi(0, BinderInfo::Default, b1, b3);
    let iff_ctor = pis(
        &mut env,
        &[
            (BinderInfo::Implicit, prop),
            (BinderInfo::Implicit, prop),
            (BinderInfo::Default, ab),
            (BinderInfo::Default, ba),
        ],
        iff_ret,
    );
    add_ind(
        &mut env,
        RawIndType {
            name: iff_id,
            level_params: vec![],
            ty: iff_ty,
            num_params: 2,
            num_indices: 0,
            all: vec![iff_id],
            ctors: vec![iff_intro],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![RawCtor {
            name: iff_intro,
            level_params: vec![],
            ty: iff_ctor,
            induct: iff_id,
            cidx: 0,
            num_params: 2,
            num_fields: 2,
            unsafe_decl: false,
        }],
    )?;

    let u_nm = crate::syntax::intern_dotted_name(&mut env.names, "u");
    let u = crate::syntax::intern_level_param(&mut env.levels, u_nm);
    let sort_u = env.exprs.mk_sort(&env.levels, u);
    let eq_id = crate::syntax::intern_dotted_name(&mut env.names, "Eq");
    let refl = crate::syntax::intern_dotted_name(&mut env.names, "Eq.refl");
    let p_rhs = env.exprs.mk_pi(0, BinderInfo::Default, b1, prop);
    let p_lhs = env.exprs.mk_pi(0, BinderInfo::Default, b0, p_rhs);
    let eq_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, p_lhs);
    let eq_c = env.exprs.mk_const(&env.levels, eq_id, &[u]);
    let refl_ret = env.exprs.mk_app_many(eq_c, &[b1, b0, b0]);
    let refl_in = env.exprs.mk_pi(0, BinderInfo::Default, b0, refl_ret);
    let refl_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, refl_in);
    add_ind(
        &mut env,
        RawIndType {
            name: eq_id,
            level_params: vec![u_nm],
            ty: eq_ty,
            num_params: 2,
            num_indices: 1,
            all: vec![eq_id],
            ctors: vec![refl],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![RawCtor {
            name: refl,
            level_params: vec![u_nm],
            ty: refl_ty,
            induct: eq_id,
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            unsafe_decl: false,
        }],
    )?;

    let ex_id = crate::syntax::intern_dotted_name(&mut env.names, "Exists");
    let ex_intro = crate::syntax::intern_dotted_name(&mut env.names, "Exists.intro");
    let pred_ty = env.exprs.mk_pi(0, BinderInfo::Default, b0, prop);
    let ex_p1 = env.exprs.mk_pi(0, BinderInfo::Default, pred_ty, prop);
    let ex_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, ex_p1);
    let ex_c = env.exprs.mk_const(&env.levels, ex_id, &[u]);
    let ex_ret = env.exprs.mk_app_many(ex_c, &[b3, b2]);
    let px = env.exprs.mk_app(b1, b0);
    let ex_i3 = env.exprs.mk_pi(0, BinderInfo::Default, px, ex_ret);
    let ex_i2 = env.exprs.mk_pi(0, BinderInfo::Default, b1, ex_i3);
    let ex_i1 = env.exprs.mk_pi(0, BinderInfo::Implicit, pred_ty, ex_i2);
    let ex_ity = env.exprs.mk_pi(0, BinderInfo::Implicit, sort_u, ex_i1);
    add_ind(
        &mut env,
        RawIndType {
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
        },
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
    )?;

    let bool_id = env.wk.bool_ty;
    let bf = env.wk.bool_false;
    let bt = env.wk.bool_true;
    let bool_c = env.exprs.mk_const(&env.levels, bool_id, &[]);
    add_ind(
        &mut env,
        RawIndType {
            name: bool_id,
            level_params: vec![],
            ty: type0,
            num_params: 0,
            num_indices: 0,
            all: vec![bool_id],
            ctors: vec![bf, bt],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![
            RawCtor {
                name: bf,
                level_params: vec![],
                ty: bool_c,
                induct: bool_id,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                unsafe_decl: false,
            },
            RawCtor {
                name: bt,
                level_params: vec![],
                ty: bool_c,
                induct: bool_id,
                cidx: 1,
                num_params: 0,
                num_fields: 0,
                unsafe_decl: false,
            },
        ],
    )?;

    let decidable_id = crate::syntax::intern_dotted_name(&mut env.names, "Decidable");
    let is_false = crate::syntax::intern_dotted_name(&mut env.names, "Decidable.isFalse");
    let is_true = crate::syntax::intern_dotted_name(&mut env.names, "Decidable.isTrue");
    let decidable_c = env.exprs.mk_const(&env.levels, decidable_id, &[]);
    let decidable_ty = env.exprs.mk_pi(0, BinderInfo::Default, prop, type0);
    let not_c = env.exprs.mk_const(&env.levels, not_id, &[]);
    let not_p = env.exprs.mk_app(not_c, b0);
    let false_ret = env.exprs.mk_app(decidable_c, b1);
    let false_arg = env.exprs.mk_pi(0, BinderInfo::Default, not_p, false_ret);
    let false_ctor = env.exprs.mk_pi(0, BinderInfo::Implicit, prop, false_arg);
    let true_ret = env.exprs.mk_app(decidable_c, b1);
    let true_arg = env.exprs.mk_pi(0, BinderInfo::Default, b0, true_ret);
    let true_ctor = env.exprs.mk_pi(0, BinderInfo::Implicit, prop, true_arg);
    add_ind(
        &mut env,
        RawIndType {
            name: decidable_id,
            level_params: vec![],
            ty: decidable_ty,
            num_params: 1,
            num_indices: 0,
            all: vec![decidable_id],
            ctors: vec![is_false, is_true],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![
            RawCtor {
                name: is_false,
                level_params: vec![],
                ty: false_ctor,
                induct: decidable_id,
                cidx: 0,
                num_params: 1,
                num_fields: 1,
                unsafe_decl: false,
            },
            RawCtor {
                name: is_true,
                level_params: vec![],
                ty: true_ctor,
                induct: decidable_id,
                cidx: 1,
                num_params: 1,
                num_fields: 1,
                unsafe_decl: false,
            },
        ],
    )?;

    let rec1 = env.exprs.mk_const(
        &env.levels,
        crate::syntax::intern_dotted_name(&mut env.names, "Nat.rec"),
        &[crate::syntax::LEVEL_ONE],
    );
    let motive = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, nat_c);
    let bin_nat_ty = pis(
        &mut env,
        &[(BinderInfo::Default, nat_c), (BinderInfo::Default, nat_c)],
        nat_c,
    );
    let zero_c = env.exprs.mk_const(&env.levels, zero, &[]);
    let succ_c = env.exprs.mk_const(&env.levels, succ, &[]);
    let succ_ih = env.exprs.mk_app(succ_c, b0);
    let add_step_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, succ_ih);
    let add_step = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, add_step_inner);
    let add_rec = env.exprs.mk_app_many(rec1, &[motive, b1, add_step, b0]);
    let add_val_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, add_rec);
    let add_val = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, add_val_inner);
    let nat_add = env.wk.nat_add;
    crate::add_decl_checked(
        &mut env,
        ConstantInfo {
            name: nat_add,
            level_params: vec![],
            ty: bin_nat_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(add_val),
                reducibility: Reducibility::Regular(1),
            },
        },
    )?;

    let add_c = env.exprs.mk_const(&env.levels, env.wk.nat_add, &[]);
    let ih_plus_a = env.exprs.mk_app_many(add_c, &[b0, b3]);
    let mul_step_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, ih_plus_a);
    let mul_step = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, mul_step_inner);
    let mul_rec = env.exprs.mk_app_many(rec1, &[motive, zero_c, mul_step, b0]);
    let mul_val_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, mul_rec);
    let mul_val = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, mul_val_inner);
    let nat_mul = env.wk.nat_mul;
    crate::add_decl_checked(
        &mut env,
        ConstantInfo {
            name: nat_mul,
            level_params: vec![],
            ty: bin_nat_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(mul_val),
                reducibility: Reducibility::Regular(2),
            },
        },
    )?;

    let pred_step_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, b1);
    let pred_step = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, pred_step_inner);
    let pred_rec = env
        .exprs
        .mk_app_many(rec1, &[motive, zero_c, pred_step, b0]);
    let pred_val = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, pred_rec);
    let nat_pred = crate::syntax::intern_dotted_name(&mut env.names, "Nat.pred");
    let unary_nat_ty = env.exprs.mk_pi(0, BinderInfo::Default, nat_c, nat_c);
    crate::add_decl_checked(
        &mut env,
        ConstantInfo {
            name: nat_pred,
            level_params: vec![],
            ty: unary_nat_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(pred_val),
                reducibility: Reducibility::Regular(1),
            },
        },
    )
    .map_err(|e| format!("pred: {e}"))?;

    let pred_c = env.exprs.mk_const(&env.levels, nat_pred, &[]);
    let pred_ih = env.exprs.mk_app(pred_c, b0);
    let sub_step_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, pred_ih);
    let sub_step = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, sub_step_inner);
    let sub_rec = env.exprs.mk_app_many(rec1, &[motive, b1, sub_step, b0]);
    let sub_val_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, sub_rec);
    let sub_val = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, sub_val_inner);
    let nat_sub = env.wk.nat_sub;
    crate::add_decl_checked(
        &mut env,
        ConstantInfo {
            name: nat_sub,
            level_params: vec![],
            ty: bin_nat_ty,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(sub_val),
                reducibility: Reducibility::Regular(2),
            },
        },
    )
    .map_err(|e| format!("sub: {e}"))?;

    let bool_c = env.exprs.mk_const(&env.levels, env.wk.bool_ty, &[]);
    let bool_true = env.exprs.mk_const(&env.levels, env.wk.bool_true, &[]);
    let bool_false = env.exprs.mk_const(&env.levels, env.wk.bool_false, &[]);
    let bool_motive = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, bool_c);
    let false_step_inner = env.exprs.mk_lam(0, BinderInfo::Default, bool_c, bool_false);
    let false_step = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, false_step_inner);
    let eq_rec = env
        .exprs
        .mk_app_many(rec1, &[bool_motive, bool_true, false_step, b0]);
    let eq_zero_fn = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, eq_rec);
    let nat_to_bool = env.exprs.mk_pi(0, BinderInfo::Default, nat_c, bool_c);
    let beq_outer_motive = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, nat_to_bool);
    let ih_at_k = env.exprs.mk_app(b3, b1);
    let cs_in = env.exprs.mk_lam(0, BinderInfo::Default, bool_c, ih_at_k);
    let compare_step = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, cs_in);
    let compare_rec = env
        .exprs
        .mk_app_many(rec1, &[bool_motive, bool_false, compare_step, b0]);
    let compare_with_m = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, compare_rec);
    let beq_step_inner = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_to_bool, compare_with_m);
    let beq_step = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, beq_step_inner);
    let beq_outer = env
        .exprs
        .mk_app_many(rec1, &[beq_outer_motive, eq_zero_fn, beq_step, b1]);
    let beq_app = env.exprs.mk_app(beq_outer, b0);
    let beq_val_inner = env.exprs.mk_lam(0, BinderInfo::Default, nat_c, beq_app);
    let beq_val = env
        .exprs
        .mk_lam(0, BinderInfo::Default, nat_c, beq_val_inner);
    let nat_beq = env.wk.nat_beq;
    let nat_to_bool_to_bool = pis(
        &mut env,
        &[(BinderInfo::Default, nat_c), (BinderInfo::Default, nat_c)],
        bool_c,
    );
    crate::add_decl_checked(
        &mut env,
        ConstantInfo {
            name: nat_beq,
            level_params: vec![],
            ty: nat_to_bool_to_bool,
            safety: Safety::Safe,
            order_id: 0,
            kind: DeclKind::Def {
                value: Some(beq_val),
                reducibility: Reducibility::Regular(2),
            },
        },
    )
    .map_err(|e| format!("beq: {e}"))?;

    let u_succ = crate::syntax::intern_level_succ(&mut env.levels, u);
    let type_u = env.exprs.mk_sort(&env.levels, u_succ);
    let option_id = crate::syntax::intern_dotted_name(&mut env.names, "Option");
    let option_none = crate::syntax::intern_dotted_name(&mut env.names, "Option.none");
    let option_some = crate::syntax::intern_dotted_name(&mut env.names, "Option.some");
    let option_c = env.exprs.mk_const(&env.levels, option_id, &[u]);
    let option_ty = env.exprs.mk_pi(0, BinderInfo::Default, type_u, type_u);
    let option_ret = env.exprs.mk_app(option_c, b0);
    let option_none_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, type_u, option_ret);
    let option_some_ret = env.exprs.mk_app(option_c, b1);
    let option_some_arg = env.exprs.mk_pi(0, BinderInfo::Default, b0, option_some_ret);
    let option_some_ty = env
        .exprs
        .mk_pi(0, BinderInfo::Implicit, type_u, option_some_arg);
    add_ind(
        &mut env,
        RawIndType {
            name: option_id,
            level_params: vec![u_nm],
            ty: option_ty,
            num_params: 1,
            num_indices: 0,
            all: vec![option_id],
            ctors: vec![option_none, option_some],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![
            RawCtor {
                name: option_none,
                level_params: vec![u_nm],
                ty: option_none_ty,
                induct: option_id,
                cidx: 0,
                num_params: 1,
                num_fields: 0,
                unsafe_decl: false,
            },
            RawCtor {
                name: option_some,
                level_params: vec![u_nm],
                ty: option_some_ty,
                induct: option_id,
                cidx: 1,
                num_params: 1,
                num_fields: 1,
                unsafe_decl: false,
            },
        ],
    )?;

    let v_nm = crate::syntax::intern_dotted_name(&mut env.names, "v");
    let v_lvl = crate::syntax::intern_level_param(&mut env.levels, v_nm);
    let v_succ = crate::syntax::intern_level_succ(&mut env.levels, v_lvl);
    let type_v = env.exprs.mk_sort(&env.levels, v_succ);
    let max_uv = crate::syntax::intern_level_max(&mut env.levels, u, v_lvl);
    let max_succ = crate::syntax::intern_level_succ(&mut env.levels, max_uv);
    let ret_sort = env.exprs.mk_sort(&env.levels, max_succ);
    let prod_id = crate::syntax::intern_dotted_name(&mut env.names, "Prod");
    let prod_mk = crate::syntax::intern_dotted_name(&mut env.names, "Prod.mk");
    let prod_c = env.exprs.mk_const(&env.levels, prod_id, &[u, v_lvl]);
    let prod_ty = pis(
        &mut env,
        &[(BinderInfo::Default, type_u), (BinderInfo::Default, type_v)],
        ret_sort,
    );
    let prod_ret = env.exprs.mk_app_many(prod_c, &[b3, b2]);
    let prod_b = env.exprs.mk_pi(0, BinderInfo::Default, b1, prod_ret);
    let prod_a = env.exprs.mk_pi(0, BinderInfo::Default, b1, prod_b);
    let prod_beta = env.exprs.mk_pi(0, BinderInfo::Implicit, type_v, prod_a);
    let prod_ctor = env.exprs.mk_pi(0, BinderInfo::Implicit, type_u, prod_beta);
    add_ind(
        &mut env,
        RawIndType {
            name: prod_id,
            level_params: vec![u_nm, v_nm],
            ty: prod_ty,
            num_params: 2,
            num_indices: 0,
            all: vec![prod_id],
            ctors: vec![prod_mk],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![RawCtor {
            name: prod_mk,
            level_params: vec![u_nm, v_nm],
            ty: prod_ctor,
            induct: prod_id,
            cidx: 0,
            num_params: 2,
            num_fields: 2,
            unsafe_decl: false,
        }],
    )?;

    let list_id = crate::syntax::intern_dotted_name(&mut env.names, "List");
    let list_nil = crate::syntax::intern_dotted_name(&mut env.names, "List.nil");
    let list_cons = crate::syntax::intern_dotted_name(&mut env.names, "List.cons");
    let list_c = env.exprs.mk_const(&env.levels, list_id, &[u]);
    let list_ty = env.exprs.mk_pi(0, BinderInfo::Default, type_u, type_u);
    let list_ret = env.exprs.mk_app(list_c, b0);
    let list_nil_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, type_u, list_ret);
    let list_cons_ret = env.exprs.mk_app(list_c, b2);
    let list_field_type = env.exprs.mk_app(list_c, b1);
    let list_field_list = env
        .exprs
        .mk_pi(0, BinderInfo::Default, list_field_type, list_cons_ret);
    let list_field_head = env.exprs.mk_pi(0, BinderInfo::Default, b0, list_field_list);
    let list_cons_ty = env
        .exprs
        .mk_pi(0, BinderInfo::Implicit, type_u, list_field_head);
    add_ind(
        &mut env,
        RawIndType {
            name: list_id,
            level_params: vec![u_nm],
            ty: list_ty,
            num_params: 1,
            num_indices: 0,
            all: vec![list_id],
            ctors: vec![list_nil, list_cons],
            num_nested: 0,
            is_rec: true,
            is_reflexive: false,
            unsafe_decl: false,
        },
        vec![
            RawCtor {
                name: list_nil,
                level_params: vec![u_nm],
                ty: list_nil_ty,
                induct: list_id,
                cidx: 0,
                num_params: 1,
                num_fields: 0,
                unsafe_decl: false,
            },
            RawCtor {
                name: list_cons,
                level_params: vec![u_nm],
                ty: list_cons_ty,
                induct: list_id,
                cidx: 1,
                num_params: 1,
                num_fields: 2,
                unsafe_decl: false,
            },
        ],
    )?;

    if !env.axiom_names().is_empty() {
        return Err("prelude contains axioms".into());
    }

    if !env.axiom_names().is_empty() {
        return Err("prelude contains axioms".into());
    }
    Ok(env)
}
