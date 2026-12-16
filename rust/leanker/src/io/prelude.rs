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

    if !env.axiom_names().is_empty() {
        return Err("prelude contains axioms".into());
    }
    Ok(env)
}
