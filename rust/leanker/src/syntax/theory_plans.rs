// SPDX-License-Identifier: BSD-2-Clause

//! Environment sealed reduction plans derived from admitted declarations.

use std::sync::atomic::{AtomicU8, AtomicU64};

use crate::syntax::expr::{TAG_CONST, TAG_LAM, TAG_PI, TAG_PROJ, TAG_SORT};
use crate::syntax::level_is_always_nonzero;

use crate::syntax::theory::{
    DeclKind, DefProjPlan, Environment, Safety, SealedPlans, StructFieldPlan,
};

impl Environment {
    pub(crate) fn build_sealed_plans(&self) -> SealedPlans {
        let n = self.const_vec.len();
        let mut ind_total_arity = vec![u16::MAX; n];
        let mut def_lam_arity = vec![0u8; n];
        let mut def_projs = vec![
            DefProjPlan {
                struct_name: 0,
                fields_start: u32::MAX,
                arity: 0,
                num_fields: 0,
                proj_idx: 0,
            };
            n
        ];
        let mut def_proj_fields = Vec::new();
        let mut struct_plans = vec![
            StructFieldPlan {
                ctor_name: 0,
                num_params: 0,
                num_fields: 0,
                always_nonzero_sort: false,
                fields_start: u32::MAX,
            };
            n
        ];
        let mut struct_fields = Vec::new();
        let mut args_buf = Vec::with_capacity(16);

        for (oid, info) in self.const_vec.iter().enumerate() {
            if let DeclKind::Inductive {
                num_params,
                num_indices,
                ref ctors,
                ref all,
                ..
            } = info.kind
            {
                let tot = num_params.saturating_add(num_indices);
                if tot < u32::from(u16::MAX) {
                    ind_total_arity[oid] = tot as u16;
                }
                if num_indices == 0
                    && num_params <= 16
                    && all.len() == 1
                    && ctors.len() == 1
                    && let Some(cinfo) = self.get(ctors[0])
                    && let DeclKind::Constructor {
                        num_params: c_np,
                        num_fields: nf,
                        ..
                    } = cinfo.kind
                    && c_np == num_params
                    && nf > 0
                    && nf <= 48
                    && cinfo.level_params == info.level_params
                {
                    let mut ity = info.ty;
                    let mut ok_ind = true;
                    for _ in 0..num_params {
                        let ie = self.exprs.entry(ity);
                        if (ie.w0 & 0xF) as u8 != TAG_PI {
                            ok_ind = false;
                            break;
                        }
                        ity = ie.w2;
                    }
                    let ie = self.exprs.entry(ity);
                    let always_nz = ok_ind
                        && (ie.w0 & 0xF) as u8 == TAG_SORT
                        && level_is_always_nonzero(&self.levels, ie.w1);
                    let mut cty = cinfo.ty;
                    let mut ok_c = true;
                    for _ in 0..num_params {
                        let ce = self.exprs.entry(cty);
                        if (ce.w0 & 0xF) as u8 != TAG_PI {
                            ok_c = false;
                            break;
                        }
                        cty = ce.w2;
                    }
                    if ok_c {
                        let sf_start = struct_fields.len() as u32;
                        let mut tmp = Vec::with_capacity(nf as usize);
                        for fi in 0..nf {
                            let ce = self.exprs.entry(cty);
                            if (ce.w0 & 0xF) as u8 != TAG_PI {
                                ok_c = false;
                                break;
                            }
                            let fdom = ce.w1;
                            let non_dep = fi == 0
                                || ((num_params + fi) < 63
                                    && self.exprs.loose_bvar_range(fdom) <= num_params + fi
                                    && self
                                        .exprs
                                        .bvar_mask63(fdom)
                                        .is_some_and(|m| (m & ((1u64 << fi) - 1)) == 0));
                            tmp.push((fdom, non_dep));
                            cty = ce.w2;
                        }
                        if ok_c {
                            struct_fields.extend_from_slice(&tmp);
                            struct_plans[oid] = StructFieldPlan {
                                ctor_name: ctors[0],
                                num_params: num_params as u16,
                                num_fields: nf as u16,
                                always_nonzero_sort: always_nz,
                                fields_start: sf_start,
                            };
                        }
                    }
                }
            } else if info.safety == Safety::Safe
                && !self.is_nat_backed(info.name)
                && let DeclKind::Def {
                    value: Some(body), ..
                } = info.kind
            {
                let mut cur = body;
                let mut r = 0u16;
                while r < 64 && (self.exprs.entry(cur).w0 & 0xF) as u8 == TAG_LAM {
                    cur = self.exprs.entry(cur).w2;
                    r += 1;
                }
                def_lam_arity[oid] = r as u8;
                if r <= 32 {
                    let ce = self.exprs.entry(cur);
                    if (ce.w0 & 0xF) as u8 == TAG_PROJ && ce.w2 < u32::from(u16::MAX) {
                        def_projs[oid] = DefProjPlan {
                            struct_name: ce.w1,
                            fields_start: ce.w3,
                            arity: r,
                            num_fields: 0,
                            proj_idx: ce.w2 as u16,
                        };
                    } else {
                        args_buf.clear();
                        let head = self.exprs.unfold_apps(cur, &mut args_buf);
                        let he = self.exprs.entry(head);
                        if (he.w0 & 0xF) as u8 == TAG_CONST
                            && let Some(cinfo) = self.get(he.w1)
                            && cinfo.order_id < info.order_id
                            && let DeclKind::Constructor {
                                induct,
                                num_params,
                                num_fields,
                                ..
                            } = cinfo.kind
                            && num_fields > 0
                            && args_buf.len() == (num_params + num_fields) as usize
                        {
                            let f_start = def_proj_fields.len() as u32;
                            def_proj_fields.extend_from_slice(&args_buf[num_params as usize..]);
                            def_projs[oid] = DefProjPlan {
                                struct_name: induct,
                                fields_start: f_start,
                                arity: r,
                                num_fields: num_fields as u16,
                                proj_idx: 0,
                            };
                        }
                    }
                }
            }
        }

        let mut rel_state = Vec::with_capacity(n);
        let mut rel_untyped = Vec::with_capacity(n);
        let mut rel_typed = Vec::with_capacity(n);
        let mut mono_ground = Vec::with_capacity(n);
        for _ in 0..n {
            rel_state.push(AtomicU8::new(0));
            rel_untyped.push(AtomicU64::new(0));
            rel_typed.push(AtomicU64::new(0));
            mono_ground.push(AtomicU64::new(0));
        }

        SealedPlans {
            pin_ceiling: self.pin_order_ceiling(),
            name_to_order: self.const_idx.clone(),
            ind_total_arity,
            def_lam_arity,
            def_projs,
            def_proj_fields,
            struct_plans,
            struct_fields,
            rel_state,
            rel_untyped,
            rel_typed,
            mono_ground,
        }
    }
}
