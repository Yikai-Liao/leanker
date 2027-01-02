// SPDX-License-Identifier: BSD-2-Clause

use crate::check::induct::{RawCtor, RawIndType, declare_inductive};
use crate::{BinderInfo, Environment};

fn pis(env: &mut Environment, bs: &[(BinderInfo, u32)], ret: u32) -> u32 {
    bs.iter()
        .rev()
        .fold(ret, |body, &(bi, dom)| env.exprs.mk_pi(0, bi, dom, body))
}

fn add_ind(env: &mut Environment, ty: RawIndType, ctors: Vec<RawCtor>) -> Result<(), String> {
    declare_inductive(env, vec![ty], ctors).map_err(|e| e.to_string())
}

pub(super) fn add_containers(
    env: &mut Environment,
    u_nm: crate::syntax::NameId,
    u: crate::syntax::LevelId,
) -> Result<(), String> {
    let b0 = env.exprs.mk_bvar(0);
    let b1 = env.exprs.mk_bvar(1);
    let b2 = env.exprs.mk_bvar(2);
    let b3 = env.exprs.mk_bvar(3);
    let u_succ = crate::syntax::intern_level_succ(&mut env.levels, u);
    let type_u = env.exprs.mk_sort(&&mut env.levels, u_succ);
    let option_id = crate::syntax::intern_dotted_name(&mut env.names, "Option");
    let option_none = crate::syntax::intern_dotted_name(&mut env.names, "Option.none");
    let option_some = crate::syntax::intern_dotted_name(&mut env.names, "Option.some");
    let option_c = env.exprs.mk_const(&&mut env.levels, option_id, &[u]);
    let option_ty = env.exprs.mk_pi(0, BinderInfo::Default, type_u, type_u);
    let option_ret = env.exprs.mk_app(option_c, b0);
    let option_none_ty = env.exprs.mk_pi(0, BinderInfo::Implicit, type_u, option_ret);
    let option_some_ret = env.exprs.mk_app(option_c, b1);
    let option_some_arg = env.exprs.mk_pi(0, BinderInfo::Default, b0, option_some_ret);
    let option_some_ty = env
        .exprs
        .mk_pi(0, BinderInfo::Implicit, type_u, option_some_arg);
    add_ind(
        env,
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
    let type_v = env.exprs.mk_sort(&&mut env.levels, v_succ);
    let max_uv = crate::syntax::intern_level_max(&mut env.levels, u, v_lvl);
    let max_succ = crate::syntax::intern_level_succ(&mut env.levels, max_uv);
    let ret_sort = env.exprs.mk_sort(&&mut env.levels, max_succ);
    let prod_id = crate::syntax::intern_dotted_name(&mut env.names, "Prod");
    let prod_mk = crate::syntax::intern_dotted_name(&mut env.names, "Prod.mk");
    let prod_c = env.exprs.mk_const(&&mut env.levels, prod_id, &[u, v_lvl]);
    let prod_ty = pis(
        env,
        &[(BinderInfo::Default, type_u), (BinderInfo::Default, type_v)],
        ret_sort,
    );
    let prod_ret = env.exprs.mk_app_many(prod_c, &[b3, b2]);
    let prod_b = env.exprs.mk_pi(0, BinderInfo::Default, b1, prod_ret);
    let prod_a = env.exprs.mk_pi(0, BinderInfo::Default, b1, prod_b);
    let prod_beta = env.exprs.mk_pi(0, BinderInfo::Implicit, type_v, prod_a);
    let prod_ctor = env.exprs.mk_pi(0, BinderInfo::Implicit, type_u, prod_beta);
    add_ind(
        env,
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
    let list_c = env.exprs.mk_const(&&mut env.levels, list_id, &[u]);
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
        env,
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

    Ok(())
}
