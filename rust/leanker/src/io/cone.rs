// SPDX-License-Identifier: BSD-2-Clause

//! Two-pass foundation and target-cone loading with bounded expression materialization.

use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

use flexser::{Error as SerError, ErrorCode, for_each_ndjson_line};

mod footprints;
mod ingest;
mod parse;
mod records;

use crate::expr::{BinderInfo, ExprId};
use crate::induct::{RawCtor, RawIndType, RawRec, check_and_add_inductive, check_and_add_quot};
use crate::io::cone_scan::{
    CONST_REF_TAG, Pass1IeTables, TAG_HI_MASK, get_bit, scan_pass1_canonical_ie, unmarked_ie_line,
};
use crate::syntax::theory::{
    ConstantInfo, DeclKind, Environment, KernelError, RecRule, Reducibility, Safety,
};
use crate::syntax::{LEVEL_ZERO, LevelId, NameId, lookup_dotted_name, lookup_policy_name};
use ingest::{Pass1State, pass1_record};
use parse::{build_decl_sig_meta, pass2_ie_record};
pub use records::{AXIOM_OVERFLOW_BIT, ExtractedDecl, FoundationBundle, UNSAFE_OR_PARTIAL_BIT};
use records::{RawDeclRec, cone_err, expression_edges, map_ie, mark_children, set_bit};

/// Streams a `lean4export` NDJSON file, optionally slicing declarations and expressions
/// down to the exact computational/type causal cone of `target_roots` + `withhold_names`.
pub fn load_ndjson_cone(
    path: &Path,
    withhold_names: &[String],
    target_roots: Option<&[String]>,
    build_sigs: bool,
) -> Result<FoundationBundle, KernelError> {
    let withhold_set: HashSet<&str> = withhold_names.iter().map(String::as_str).collect();
    let init_cap = if target_roots.is_some() {
        16_384
    } else {
        1_048_576
    };
    let mut env = Environment::with_expr_capacity(init_cap);
    let mut name_map: Vec<NameId> = vec![0];
    let mut level_map: Vec<LevelId> = vec![LEVEL_ZERO];

    let track_ax = !(target_roots.is_some() && withhold_names.is_empty());
    let mut ie_edges: Vec<[u32; 2]> = Vec::with_capacity(1_048_576);
    let mut let_extra: Vec<[u32; 2]> = Vec::new();
    let mut raw_decls: Vec<RawDeclRec> = Vec::with_capacity(65_536);

    // Pass 1: stream names, levels, expression dependency edges, and declarations.
    {
        let file = File::open(path)
            .map_err(|e| cone_err(format!("failed opening `{}`: {e}", path.display())))?;
        let mut reader = BufReader::with_capacity(1 << 20, file);
        let mut line = Vec::with_capacity(8192);
        let mut scratch = Vec::with_capacity(256);

        loop {
            line.clear();
            let n = reader
                .read_until(b'\n', &mut line)
                .map_err(|e| cone_err(format!("read error: {e}")))?;
            if n == 0 {
                break;
            }
            let mut ie_tbl = Pass1IeTables {
                name_map: &name_map,
                ie_edges: &mut ie_edges,
            };
            if scan_pass1_canonical_ie(&line, &mut ie_tbl) {
                continue;
            }
            let mut kerr: Option<KernelError> = None;
            let mut p1 = Pass1State {
                names: &mut env.names,
                levels: &mut env.levels,
                name_map: &mut name_map,
                level_map: &mut level_map,
                ie_edges: &mut ie_edges,
                let_extra: &mut let_extra,
                raw_decls: &mut raw_decls,
            };
            let pres = for_each_ndjson_line(&line, &mut scratch, |_ln, cur| {
                if let Err(e) = pass1_record(cur, &mut p1) {
                    kerr = Some(e);
                    return Err(SerError::new(ErrorCode::InvalidSyntax, cur.position()));
                }
                Ok(())
            });
            if let Some(e) = kerr {
                return Err(e);
            }
            if let Err(se) = pres {
                return Err(cone_err(format!("NDJSON Pass-1 error: {se}")));
            }
        }
    }
    let footprints::ResolvedFootprints {
        axiom_names,
        axiom_ids,
        mut footprints,
    } = if track_ax {
        footprints::resolve(&env.names, &raw_decls, &ie_edges, &let_extra)?
    } else {
        Default::default()
    };

    // Seed reachable expressions from declaration types and bodies, including
    // withheld targets. In a target cone, follow constant dependencies as well.
    let mut keep_ie: Vec<u64> = vec![0u64; (ie_edges.len() + 63) >> 6];
    let mut withhold_ids: HashSet<NameId> = HashSet::new();
    for s in &withhold_set {
        for id in [
            lookup_policy_name(&env.names, s),
            lookup_dotted_name(&env.names, s),
        ]
        .into_iter()
        .flatten()
        {
            withhold_ids.insert(id);
        }
    }

    let mut active_decl: Vec<bool> = Vec::new();
    if let Some(roots) = target_roots {
        let n_names = env.names.len();
        let mut decl_of_name = vec![u32::MAX; n_names];
        for (di, decl) in raw_decls.iter().enumerate() {
            let idx = di as u32;
            decl.visit_members(|name, _| decl_of_name[name as usize] = idx);
        }
        active_decl.resize(raw_decls.len(), false);
        let mut cstack: Vec<NameId> = withhold_ids.iter().copied().collect();
        for r in roots {
            for id in [
                lookup_policy_name(&env.names, r),
                lookup_dotted_name(&env.names, r),
            ]
            .into_iter()
            .flatten()
            {
                cstack.push(id);
            }
        }
        for prim in [
            "Nat",
            "String",
            "String.mk",
            "String.ofList",
            "Char",
            "Char.ofNat",
            "List",
            "List.nil",
            "List.cons",
            "Quot",
            "Quot.mk",
            "Quot.lift",
            "Quot.ind",
            "Eq",
        ] {
            if let Some(id) = lookup_dotted_name(&env.names, prim) {
                cstack.push(id);
            }
        }
        let mut istack: Vec<u32> = Vec::new();
        let push_ie = |x: u32, kie: &mut Vec<u64>, st: &mut Vec<u32>| {
            if (x & TAG_HI_MASK) == 0 && !get_bit(kie, x) {
                set_bit(kie, x);
                st.push(x);
            }
        };
        while !cstack.is_empty() || !istack.is_empty() {
            while let Some(nid) = cstack.pop() {
                let Some(&di) = decl_of_name.get(nid as usize) else {
                    continue;
                };
                if di == u32::MAX || active_decl[di as usize] {
                    continue;
                }
                active_decl[di as usize] = true;
                raw_decls[di as usize].visit_roots(|root| {
                    push_ie(root, &mut keep_ie, &mut istack);
                });
            }
            while let Some(ie) = istack.pop() {
                let Some(&edges) = ie_edges.get(ie as usize) else {
                    continue;
                };
                for edge in expression_edges(edges, &let_extra) {
                    if edge & TAG_HI_MASK == CONST_REF_TAG {
                        cstack.push(edge & !TAG_HI_MASK);
                    } else {
                        push_ie(edge, &mut keep_ie, &mut istack);
                    }
                }
            }
        }
    } else {
        for decl in &raw_decls {
            decl.visit_roots(|root| set_bit(&mut keep_ie, root));
        }
        let mut worklist: Vec<u32> = Vec::new();
        for raw_ie in (0..ie_edges.len() as u32).rev() {
            if !get_bit(&keep_ie, raw_ie) {
                continue;
            }
            mark_children(raw_ie, &ie_edges, &let_extra, &mut keep_ie, &mut worklist);
            while let Some(extra) = worklist.pop() {
                mark_children(extra, &ie_edges, &let_extra, &mut keep_ie, &mut worklist);
            }
        }
    }
    let total_raw_ie = ie_edges.len();
    drop(ie_edges);
    drop(let_extra);

    // Pass 2: stream NDJSON a second time, building `ExprId`s ONLY for marked `keep_ie` bits.
    let mut expr_map: Vec<ExprId> = vec![u32::MAX; total_raw_ie];
    let mut binder_chain: HashMap<u32, (u8, NameId, BinderInfo, u32)> = HashMap::new();
    env.exprs.set_bulk_import(true);
    {
        let file = File::open(path)
            .map_err(|e| cone_err(format!("failed reopening `{}`: {e}", path.display())))?;
        let mut reader = BufReader::with_capacity(1 << 20, file);
        let mut line = Vec::with_capacity(8192);
        let mut scratch = Vec::with_capacity(256);

        loop {
            line.clear();
            let n = reader
                .read_until(b'\n', &mut line)
                .map_err(|e| cone_err(format!("read error: {e}")))?;
            if n == 0 {
                break;
            }
            if unmarked_ie_line(&line, &keep_ie) {
                continue;
            }
            let mut kerr: Option<KernelError> = None;
            let pres = for_each_ndjson_line(&line, &mut scratch, |_ln, cur| {
                if let Err(e) = pass2_ie_record(
                    cur,
                    &mut env,
                    &name_map,
                    &level_map,
                    &keep_ie,
                    &mut expr_map,
                    build_sigs.then_some(&mut binder_chain),
                ) {
                    kerr = Some(e);
                    return Err(SerError::new(ErrorCode::InvalidSyntax, cur.position()));
                }
                Ok(())
            });
            if let Some(e) = kerr {
                return Err(e);
            }
            if let Err(se) = pres {
                return Err(cone_err(format!("NDJSON Pass-2 error: {se}")));
            }
        }
    }
    env.exprs.set_bulk_import(false);
    drop(keep_ie);

    // Admit non-withheld foundation declarations into `env`; collect withheld targets.
    let mut extracted = Vec::new();
    for (di, decl) in raw_decls.into_iter().enumerate() {
        if !active_decl.is_empty() && !active_decl[di] {
            continue;
        }
        match decl {
            RawDeclRec::Axiom {
                name,
                lparams,
                ty_ie,
                unsafe_decl,
            } => {
                env.set_sig_meta(name, build_decl_sig_meta(ty_ie, None, &binder_chain));
                let info = ConstantInfo {
                    name,
                    level_params: lparams,
                    ty: map_ie(&expr_map, ty_ie)?,
                    safety: if unsafe_decl {
                        Safety::Unsafe
                    } else {
                        Safety::Safe
                    },
                    order_id: 0,
                    kind: DeclKind::Axiom,
                };
                if withhold_ids.contains(&name) {
                    extracted.push(ExtractedDecl { info, value: None });
                } else {
                    env.check_expr_wf(info.ty, &info.level_params, info.safety)?;
                    env.with_tc(|tc| {
                        tc.prepare_for_decl(tc.env.len() as u32);
                        tc.ensure_type_sort(info.ty)
                    })?;
                    env.insert(info)?;
                }
            }
            RawDeclRec::Def {
                name,
                lparams,
                ty_ie,
                val_ie,
                reducibility,
                safety,
            } => {
                env.set_sig_meta(
                    name,
                    build_decl_sig_meta(ty_ie, Some(val_ie), &binder_chain),
                );
                let ty = map_ie(&expr_map, ty_ie)?;
                let val = map_ie(&expr_map, val_ie)?;
                let stored_val = if safety == Safety::Safe {
                    Some(val)
                } else {
                    None
                };
                let stored_red = if safety == Safety::Safe {
                    reducibility
                } else {
                    Reducibility::Opaque
                };
                let info = ConstantInfo {
                    name,
                    level_params: lparams,
                    ty,
                    safety,
                    order_id: 0,
                    kind: DeclKind::Def {
                        value: stored_val,
                        reducibility: stored_red,
                    },
                };
                if withhold_ids.contains(&name) {
                    extracted.push(ExtractedDecl {
                        info,
                        value: Some(val),
                    });
                } else {
                    env.check_expr_wf(ty, &info.level_params, safety)?;
                    env.check_expr_wf(val, &info.level_params, safety)?;
                    env.with_tc(|tc| {
                        tc.prepare_for_decl(tc.env.len() as u32);
                        tc.check_decl_body(ty, val, false)
                    })?;
                    env.insert(info)?;
                }
            }
            RawDeclRec::Thm {
                name,
                lparams,
                ty_ie,
                val_ie,
            } => {
                env.set_sig_meta(
                    name,
                    build_decl_sig_meta(ty_ie, Some(val_ie), &binder_chain),
                );
                let ty = map_ie(&expr_map, ty_ie)?;
                let info = ConstantInfo {
                    name,
                    level_params: lparams,
                    ty,
                    safety: Safety::Safe,
                    order_id: 0,
                    kind: DeclKind::Theorem,
                };
                let val = map_ie(&expr_map, val_ie)?;
                env.check_expr_wf(ty, &info.level_params, Safety::Safe)?;
                env.check_expr_wf(val, &info.level_params, Safety::Safe)?;
                env.with_tc(|tc| {
                    tc.prepare_for_decl(tc.env.len() as u32);
                    tc.check_decl_body(ty, val, true)
                })?;
                if withhold_ids.contains(&name) {
                    extracted.push(ExtractedDecl {
                        info,
                        value: Some(val),
                    });
                } else {
                    env.insert(info)?;
                }
            }
            RawDeclRec::Opaque {
                name,
                lparams,
                ty_ie,
                val_ie,
                unsafe_decl,
            } => {
                env.set_sig_meta(
                    name,
                    build_decl_sig_meta(ty_ie, Some(val_ie), &binder_chain),
                );
                let info = ConstantInfo {
                    name,
                    level_params: lparams,
                    ty: map_ie(&expr_map, ty_ie)?,
                    safety: if unsafe_decl {
                        Safety::Unsafe
                    } else {
                        Safety::Safe
                    },
                    order_id: 0,
                    kind: DeclKind::Opaque,
                };
                let val = map_ie(&expr_map, val_ie)?;
                env.check_expr_wf(info.ty, &info.level_params, info.safety)?;
                env.check_expr_wf(val, &info.level_params, info.safety)?;
                env.with_tc(|tc| {
                    tc.prepare_for_decl(tc.env.len() as u32);
                    tc.check_decl_body(info.ty, val, false)
                })?;
                if withhold_ids.contains(&name) {
                    extracted.push(ExtractedDecl {
                        info,
                        value: Some(val),
                    });
                } else {
                    env.insert(info)?;
                }
            }
            RawDeclRec::Quot {
                name,
                lparams,
                ty_ie,
                kind,
            } => {
                let ty = map_ie(&expr_map, ty_ie)?;
                check_and_add_quot(&mut env, name, lparams, ty, &kind)?;
            }
            RawDeclRec::Inductive { types, ctors, recs } => {
                for t in &types {
                    env.set_sig_meta(t.name, build_decl_sig_meta(t.ty_ie, None, &binder_chain));
                }
                for c in &ctors {
                    env.set_sig_meta(c.name, build_decl_sig_meta(c.ty_ie, None, &binder_chain));
                }
                for r in &recs {
                    env.set_sig_meta(r.name, build_decl_sig_meta(r.ty_ie, None, &binder_chain));
                }
                let raw_types = types
                    .iter()
                    .map(|t| {
                        Ok(RawIndType {
                            name: t.name,
                            level_params: t.lparams.clone(),
                            ty: map_ie(&expr_map, t.ty_ie)?,
                            num_params: t.num_params,
                            num_indices: t.num_indices,
                            all: t.all.clone(),
                            ctors: t.ctors.clone(),
                            is_rec: t.is_rec,
                            is_reflexive: t.is_reflexive,
                            unsafe_decl: t.unsafe_decl,
                            ..Default::default()
                        })
                    })
                    .collect::<Result<Vec<_>, KernelError>>()?;
                let raw_ctors = ctors
                    .iter()
                    .map(|c| {
                        Ok(RawCtor {
                            name: c.name,
                            level_params: c.lparams.clone(),
                            ty: map_ie(&expr_map, c.ty_ie)?,
                            induct: c.induct,
                            cidx: c.cidx,
                            num_params: c.num_params,
                            num_fields: c.num_fields,
                            unsafe_decl: c.unsafe_decl,
                        })
                    })
                    .collect::<Result<Vec<_>, KernelError>>()?;
                let raw_recs = recs
                    .iter()
                    .map(|r| {
                        let rules = r
                            .rules
                            .iter()
                            .map(|rl| {
                                Ok(RecRule {
                                    ctor: rl.ctor,
                                    nfields: rl.nfields,
                                    rhs: map_ie(&expr_map, rl.rhs_ie)?,
                                })
                            })
                            .collect::<Result<Vec<_>, KernelError>>()?;
                        Ok(RawRec {
                            name: r.name,
                            level_params: r.lparams.clone(),
                            ty: map_ie(&expr_map, r.ty_ie)?,
                            all: r.all.clone(),
                            num_params: r.num_params,
                            num_indices: r.num_indices,
                            num_motives: r.num_motives,
                            num_minors: r.num_minors,
                            rules,
                            k: r.k,
                            unsafe_decl: r.unsafe_decl,
                        })
                    })
                    .collect::<Result<Vec<_>, KernelError>>()?;
                check_and_add_inductive(&mut env, raw_types, raw_ctors, raw_recs)?;
            }
        }
    }

    footprints.retain(|&name, _| env.get(name).is_some());
    let const_axiom_masks = footprints
        .iter()
        .filter(|(_, fp)| !fp.incomplete)
        .map(|(&name, fp)| (name, fp.compact_mask()))
        .collect();
    Ok(FoundationBundle {
        env,
        extracted,
        axiom_names,
        axiom_ids,
        const_axiom_masks,
        footprints,
    })
}
