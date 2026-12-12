// SPDX-License-Identifier: BSD-2-Clause

//! Linear-time $O(|DAG|)$ `.olean`/NDJSON -> Python 3.12+ `lk` lifter and
//! memory-bounded 2-pass foundation + target slice loader.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

use flexser::{Error as SerError, ErrorCode, JsonCursor, for_each_ndjson_line};

use crate::env::{ConstantInfo, DeclKind, Environment, KernelError, RecRule, Reducibility, Safety};
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::induct::check_and_add_quot;
use crate::io::cone_scan::{
    CONST_REF_TAG, LET_EXTRA_TAG, NONE_IE, Pass1IeTables, TAG_HI_MASK, get_bit,
    scan_pass1_canonical_ie, unmarked_ie_line,
};
use crate::io::lift_parse::{
    build_decl_sig_meta, parse_raw_ind_group, parse_raw_scalar_decl, pass2_ie_record,
};
use crate::level::{LevelArena, LevelId, NameId};
use crate::syntax::{NameBank, format_name, intern_name_num, intern_name_str, lookup_dotted_name};
/// Bit 30 marks >= 30th distinct axiom (always unpermitted under standard 3-axiom gates).
pub const AXIOM_OVERFLOW_BIT: u32 = 1u32 << 30;
/// Bit 31 marks transitive reachability of any `unsafe` or `partial` declaration.
pub const UNSAFE_OR_PARTIAL_BIT: u32 = 1u32 << 31;

/// A kernel declaration extracted with its optional body/proof expression for Python lifting.
#[derive(Clone, Debug)]
pub struct ExtractedDecl {
    /// Kernel constant header (`ty`, `level_params`, `kind`, `safety`).
    pub info: ConstantInfo,
    /// Body expression (`Def` value or `Theorem` proof term).
    pub value: Option<ExprId>,
}

/// Result of loading an NDJSON foundation environment while withholding target declarations.
pub struct FoundationBundle {
    /// Populated foundation [`Environment`] excluding all withheld target declarations.
    pub env: Environment,
    /// Extracted target declarations in topological order with full proof/body `ExprId`s.
    pub extracted: Vec<ExtractedDecl>,
    /// Ordered table of distinct `Axiom` names assigned bits `0..axiom_names.len()` (`<= 30`).
    pub axiom_names: Vec<String>,
    /// Exact transitive axiom + unsafe bitmask for every admitted foundation constant.
    pub const_axiom_masks: HashMap<NameId, u32>,
}

#[derive(Clone)]
pub(super) struct RawIndTypeRec {
    pub(super) name: NameId,
    pub(super) lparams: Vec<NameId>,
    pub(super) ty_ie: u32,
    pub(super) num_params: u32,
    pub(super) num_indices: u32,
    pub(super) all: Vec<NameId>,
    pub(super) ctors: Vec<NameId>,
    pub(super) is_rec: bool,
    pub(super) is_reflexive: bool,
    pub(super) unsafe_decl: bool,
}

#[derive(Clone)]
pub(super) struct RawCtorRec {
    pub(super) name: NameId,
    pub(super) lparams: Vec<NameId>,
    pub(super) ty_ie: u32,
    pub(super) induct: NameId,
    pub(super) cidx: u32,
    pub(super) num_params: u32,
    pub(super) num_fields: u32,
    pub(super) unsafe_decl: bool,
}

#[derive(Clone)]
pub(super) struct RawRecRuleRec {
    pub(super) ctor: NameId,
    pub(super) nfields: u32,
    pub(super) rhs_ie: u32,
}

#[derive(Clone)]
pub(super) struct RawRecRec {
    pub(super) name: NameId,
    pub(super) lparams: Vec<NameId>,
    pub(super) ty_ie: u32,
    pub(super) all: Vec<NameId>,
    pub(super) num_params: u32,
    pub(super) num_indices: u32,
    pub(super) num_motives: u32,
    pub(super) num_minors: u32,
    pub(super) rules: Vec<RawRecRuleRec>,
    pub(super) k: bool,
    pub(super) unsafe_decl: bool,
}

pub(super) enum RawDeclRec {
    Axiom {
        name: NameId,
        lparams: Vec<NameId>,
        ty_ie: u32,
        unsafe_decl: bool,
    },
    Def {
        name: NameId,
        lparams: Vec<NameId>,
        ty_ie: u32,
        val_ie: u32,
        reducibility: Reducibility,
        safety: Safety,
    },
    Thm {
        name: NameId,
        lparams: Vec<NameId>,
        ty_ie: u32,
        val_ie: u32,
    },
    Opaque {
        name: NameId,
        lparams: Vec<NameId>,
        ty_ie: u32,
        val_ie: u32,
        unsafe_decl: bool,
    },
    Quot {
        name: NameId,
        lparams: Vec<NameId>,
        ty_ie: u32,
        kind: String,
    },
    Inductive {
        types: Vec<RawIndTypeRec>,
        ctors: Vec<RawCtorRec>,
        recs: Vec<RawRecRec>,
    },
}

#[inline]
fn set_bit(bits: &mut Vec<u64>, idx: u32) {
    if idx == NONE_IE {
        return;
    }
    let word = (idx as usize) >> 6;
    if word >= bits.len() {
        bits.resize(word + 1, 0);
    }
    bits[word] |= 1u64 << (idx & 63);
}

#[inline]
fn set_ax_mask(ax_masks: &mut Vec<u32>, nid: NameId, mask: u32) {
    if mask == 0 {
        return;
    }
    let idx = nid as usize;
    if idx >= ax_masks.len() {
        ax_masks.resize(idx + 1, 0);
    }
    ax_masks[idx] = mask;
}

fn read_u32_pair(c: &mut JsonCursor<'_, '_>) -> flexser::Result<(u32, u32)> {
    let mut vals = [0u32; 2];
    let mut count = 0usize;
    c.read_array(|c2| {
        if count < 2 {
            vals[count] = c2.read_u32()?;
        }
        count += 1;
        Ok(())
    })?;
    if count != 2 {
        return Err(SerError::new(ErrorCode::InvalidSyntax, c.position()));
    }
    Ok((vals[0], vals[1]))
}

/// Streams a `lean4export` NDJSON file in two memory-bounded passes:
/// 1. Pass 1 computes exact 32-bit transitive axiom bitmasks across all declarations and marks
///    only expression nodes needed for foundation signatures/definitions plus `withhold_names`.
/// 2. Pass 2 materializes marked expressions into [`Environment`], withholding `withhold_names`
///    and returning them in [`FoundationBundle::extracted`] for Python `lk` lifting and recompilation.
pub fn load_ndjson_foundation_and_extract(
    path: &Path,
    withhold_names: &[String],
) -> Result<FoundationBundle, KernelError> {
    load_ndjson_cone(path, withhold_names, None, true)
}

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
    let mut level_map: Vec<LevelId> = vec![LevelArena::ZERO];

    let track_ax = !(target_roots.is_some() && withhold_names.is_empty());
    let mut ie_edges: Vec<[u32; 2]> = Vec::with_capacity(1_048_576);
    let mut let_extra: Vec<[u32; 2]> = Vec::new();
    let mut ie_ax_mask: Vec<u32> = if track_ax {
        Vec::with_capacity(1_048_576)
    } else {
        Vec::new()
    };

    let mut axiom_names: Vec<String> = Vec::new();
    let mut ax_masks: Vec<u32> = Vec::new();
    let mut raw_decls: Vec<RawDeclRec> = Vec::with_capacity(65_536);

    // Pass 1: stream names, levels, expression dependency edges, and axiom bitmasks.
    {
        let file = File::open(path).map_err(|e| {
            KernelError::new(None, format!("failed opening `{}`: {e}", path.display()))
        })?;
        let mut reader = BufReader::with_capacity(1 << 20, file);
        let mut line = Vec::with_capacity(8192);
        let mut scratch = Vec::with_capacity(256);

        loop {
            line.clear();
            let n = reader
                .read_until(b'\n', &mut line)
                .map_err(|e| KernelError::new(None, format!("read error: {e}")))?;
            if n == 0 {
                break;
            }
            let mut ie_tbl = Pass1IeTables {
                name_map: &name_map,
                ie_edges: &mut ie_edges,
                ie_ax_mask: &mut ie_ax_mask,
                ax_masks: &ax_masks,
                track_ax,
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
                ie_ax_mask: &mut ie_ax_mask,
                axiom_names: &mut axiom_names,
                ax_masks: &mut ax_masks,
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
                return Err(KernelError::new(None, format!("NDJSON Pass-1 error: {se}")));
            }
        }
    }
    drop(ie_ax_mask);
    let mut const_axiom_masks: HashMap<NameId, u32> = HashMap::new();
    if track_ax {
        for (nid, &m) in ax_masks.iter().enumerate() {
            if m != 0 {
                const_axiom_masks.insert(nid as NameId, m);
            }
        }
    }
    drop(ax_masks);

    // Seed reachable `ie` bitset: all foundation types + def/opaque bodies + inductives,
    // PLUS `.ty` and `.value` of withheld targets (skipping opaque upstream `thm.value`s!).
    let mut keep_ie: Vec<u64> = vec![0u64; (ie_edges.len() + 63) >> 6];
    let mut withhold_ids: HashSet<NameId> = HashSet::new();
    for s in &withhold_set {
        let nid = lookup_dotted_name(&env.names, s);
        if let Some(id) = nid {
            withhold_ids.insert(id);
        }
    }

    let mut active_decl: Vec<bool> = Vec::new();
    if let Some(roots) = target_roots {
        let n_names = env.names.len();
        let mut decl_of_name = vec![u32::MAX; n_names];
        for (di, decl) in raw_decls.iter().enumerate() {
            let idx = di as u32;
            match decl {
                RawDeclRec::Axiom { name, .. }
                | RawDeclRec::Def { name, .. }
                | RawDeclRec::Thm { name, .. }
                | RawDeclRec::Opaque { name, .. }
                | RawDeclRec::Quot { name, .. } => {
                    if (*name as usize) < n_names {
                        decl_of_name[*name as usize] = idx;
                    }
                }
                RawDeclRec::Inductive { types, ctors, recs } => {
                    for nm in types
                        .iter()
                        .map(|t| t.name)
                        .chain(ctors.iter().map(|c| c.name))
                        .chain(recs.iter().map(|r| r.name))
                    {
                        if (nm as usize) < n_names {
                            decl_of_name[nm as usize] = idx;
                        }
                    }
                }
            }
        }
        active_decl.resize(raw_decls.len(), false);
        let mut cstack: Vec<NameId> = withhold_ids.iter().copied().collect();
        for r in roots {
            if let Some(id) = lookup_dotted_name(&env.names, r) {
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
            if x != NONE_IE && (x & TAG_HI_MASK) == 0 && !get_bit(kie, x) {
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
                match &raw_decls[di as usize] {
                    RawDeclRec::Axiom { ty_ie, .. } | RawDeclRec::Quot { ty_ie, .. } => {
                        push_ie(*ty_ie, &mut keep_ie, &mut istack);
                    }
                    RawDeclRec::Def { ty_ie, val_ie, .. }
                    | RawDeclRec::Opaque { ty_ie, val_ie, .. } => {
                        push_ie(*ty_ie, &mut keep_ie, &mut istack);
                        push_ie(*val_ie, &mut keep_ie, &mut istack);
                    }
                    RawDeclRec::Thm {
                        name,
                        ty_ie,
                        val_ie,
                        ..
                    } => {
                        push_ie(*ty_ie, &mut keep_ie, &mut istack);
                        if withhold_ids.contains(name) {
                            push_ie(*val_ie, &mut keep_ie, &mut istack);
                        }
                    }
                    RawDeclRec::Inductive { types, ctors, recs } => {
                        for t in types {
                            push_ie(t.ty_ie, &mut keep_ie, &mut istack);
                        }
                        for c in ctors {
                            push_ie(c.ty_ie, &mut keep_ie, &mut istack);
                        }
                        for r in recs {
                            push_ie(r.ty_ie, &mut keep_ie, &mut istack);
                            for rule in &r.rules {
                                push_ie(rule.rhs_ie, &mut keep_ie, &mut istack);
                            }
                        }
                    }
                }
            }
            while let Some(ie) = istack.pop() {
                let Some(&[c0, c1]) = ie_edges.get(ie as usize) else {
                    continue;
                };
                for c in [c0, c1] {
                    if c == NONE_IE {
                        continue;
                    }
                    match c & TAG_HI_MASK {
                        CONST_REF_TAG => cstack.push(c & !TAG_HI_MASK),
                        LET_EXTRA_TAG => {
                            let [v, b] = let_extra[(c & !TAG_HI_MASK) as usize];
                            push_ie(v, &mut keep_ie, &mut istack);
                            push_ie(b, &mut keep_ie, &mut istack);
                        }
                        _ => push_ie(c, &mut keep_ie, &mut istack),
                    }
                }
            }
        }
    } else {
        for decl in &raw_decls {
            match decl {
                RawDeclRec::Axiom { ty_ie, .. } | RawDeclRec::Quot { ty_ie, .. } => {
                    set_bit(&mut keep_ie, *ty_ie);
                }
                RawDeclRec::Def { ty_ie, val_ie, .. }
                | RawDeclRec::Opaque { ty_ie, val_ie, .. } => {
                    set_bit(&mut keep_ie, *ty_ie);
                    set_bit(&mut keep_ie, *val_ie);
                }
                RawDeclRec::Thm {
                    name,
                    ty_ie,
                    val_ie,
                    ..
                } => {
                    set_bit(&mut keep_ie, *ty_ie);
                    if withhold_ids.contains(name) {
                        set_bit(&mut keep_ie, *val_ie);
                    }
                }
                RawDeclRec::Inductive { types, ctors, recs } => {
                    for t in types {
                        set_bit(&mut keep_ie, t.ty_ie);
                    }
                    for c in ctors {
                        set_bit(&mut keep_ie, c.ty_ie);
                    }
                    for r in recs {
                        set_bit(&mut keep_ie, r.ty_ie);
                        for rule in &r.rules {
                            set_bit(&mut keep_ie, rule.rhs_ie);
                        }
                    }
                }
            }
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
        let file = File::open(path).map_err(|e| {
            KernelError::new(None, format!("failed reopening `{}`: {e}", path.display()))
        })?;
        let mut reader = BufReader::with_capacity(1 << 20, file);
        let mut line = Vec::with_capacity(8192);
        let mut scratch = Vec::with_capacity(256);

        loop {
            line.clear();
            let n = reader
                .read_until(b'\n', &mut line)
                .map_err(|e| KernelError::new(None, format!("read error: {e}")))?;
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
                return Err(KernelError::new(None, format!("NDJSON Pass-2 error: {se}")));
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
                    const_axiom_masks.remove(&name);
                    extracted.push(ExtractedDecl { info, value: None });
                } else {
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
                    const_axiom_masks.remove(&name);
                    extracted.push(ExtractedDecl {
                        info,
                        value: Some(val),
                    });
                } else {
                    env.insert(info)?;
                }
            }
            RawDeclRec::Thm {
                name,
                lparams,
                ty_ie,
                val_ie,
            } => {
                let v_opt = withhold_ids.contains(&name).then_some(val_ie);
                env.set_sig_meta(name, build_decl_sig_meta(ty_ie, v_opt, &binder_chain));
                let ty = map_ie(&expr_map, ty_ie)?;
                let info = ConstantInfo {
                    name,
                    level_params: lparams,
                    ty,
                    safety: Safety::Safe,
                    order_id: 0,
                    kind: DeclKind::Theorem,
                };
                if withhold_ids.contains(&name) {
                    let val = map_ie(&expr_map, val_ie)?;
                    const_axiom_masks.remove(&name);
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
                unsafe_decl,
                ..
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
                    kind: DeclKind::Opaque,
                };
                env.insert(info)?;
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
                for t in types {
                    env.set_sig_meta(t.name, build_decl_sig_meta(t.ty_ie, None, &binder_chain));
                    env.insert(ConstantInfo {
                        name: t.name,
                        level_params: t.lparams,
                        ty: map_ie(&expr_map, t.ty_ie)?,
                        safety: if t.unsafe_decl {
                            Safety::Unsafe
                        } else {
                            Safety::Safe
                        },
                        order_id: 0,
                        kind: DeclKind::Inductive {
                            num_params: t.num_params,
                            num_indices: t.num_indices,
                            ctors: t.ctors,
                            all: t.all,
                            is_rec: t.is_rec,
                            is_reflexive: t.is_reflexive,
                        },
                    })?;
                }
                for c in ctors {
                    env.set_sig_meta(c.name, build_decl_sig_meta(c.ty_ie, None, &binder_chain));
                    env.insert(ConstantInfo {
                        name: c.name,
                        level_params: c.lparams,
                        ty: map_ie(&expr_map, c.ty_ie)?,
                        safety: if c.unsafe_decl {
                            Safety::Unsafe
                        } else {
                            Safety::Safe
                        },
                        order_id: 0,
                        kind: DeclKind::Constructor {
                            induct: c.induct,
                            cidx: c.cidx,
                            num_params: c.num_params,
                            num_fields: c.num_fields,
                        },
                    })?;
                }
                for r in recs {
                    env.set_sig_meta(r.name, build_decl_sig_meta(r.ty_ie, None, &binder_chain));
                    let mut rules = Vec::with_capacity(r.rules.len());
                    for rl in r.rules {
                        rules.push(RecRule {
                            ctor: rl.ctor,
                            nfields: rl.nfields,
                            rhs: map_ie(&expr_map, rl.rhs_ie)?,
                        });
                    }
                    env.insert(ConstantInfo {
                        name: r.name,
                        level_params: r.lparams,
                        ty: map_ie(&expr_map, r.ty_ie)?,
                        safety: if r.unsafe_decl {
                            Safety::Unsafe
                        } else {
                            Safety::Safe
                        },
                        order_id: 0,
                        kind: DeclKind::Recursor {
                            all: r.all,
                            num_params: r.num_params,
                            num_indices: r.num_indices,
                            num_motives: r.num_motives,
                            num_minors: r.num_minors,
                            rules,
                            k: r.k,
                        },
                    })?;
                }
            }
        }
    }

    Ok(FoundationBundle {
        env,
        extracted,
        axiom_names,
        const_axiom_masks,
    })
}

#[inline]
pub(super) fn map_ie(expr_map: &[ExprId], raw: u32) -> Result<ExprId, KernelError> {
    let e = expr_map.get(raw as usize).copied().unwrap_or(u32::MAX);
    if e == u32::MAX {
        Err(KernelError::new(
            None,
            format!("unmaterialized raw ie {raw}"),
        ))
    } else {
        Ok(e)
    }
}

#[inline]
fn mark_children(
    parent: u32,
    ie_edges: &[[u32; 2]],
    let_extra: &[[u32; 2]],
    keep_ie: &mut Vec<u64>,
    worklist: &mut Vec<u32>,
) {
    let [c0, c1] = ie_edges[parent as usize];
    if c0 != NONE_IE && (c0 & TAG_HI_MASK) == 0 && !get_bit(keep_ie, c0) {
        set_bit(keep_ie, c0);
        if c0 >= parent {
            worklist.push(c0);
        }
    }
    if c1 != NONE_IE && (c1 & TAG_HI_MASK) != CONST_REF_TAG {
        if (c1 & TAG_HI_MASK) == LET_EXTRA_TAG {
            let [v, b] = let_extra[(c1 & !TAG_HI_MASK) as usize];
            for ch in [v, b] {
                if ch != NONE_IE && (ch & TAG_HI_MASK) == 0 && !get_bit(keep_ie, ch) {
                    set_bit(keep_ie, ch);
                    if ch >= parent {
                        worklist.push(ch);
                    }
                }
            }
        } else if !get_bit(keep_ie, c1) {
            set_bit(keep_ie, c1);
            if c1 >= parent {
                worklist.push(c1);
            }
        }
    }
}

#[inline]
pub(super) fn res_name(name_map: &[NameId], raw: u64) -> Result<NameId, KernelError> {
    name_map
        .get(raw as usize)
        .copied()
        .ok_or_else(|| KernelError::new(None, format!("unknown raw name {raw}")))
}

#[inline]
pub(super) fn res_level(level_map: &[LevelId], raw: u64) -> Result<LevelId, KernelError> {
    level_map
        .get(raw as usize)
        .copied()
        .ok_or_else(|| KernelError::new(None, format!("unknown raw level {raw}")))
}

#[inline]
fn get_ie_mask(ie_ax_mask: &[u32], raw: u32) -> u32 {
    ie_ax_mask.get(raw as usize).copied().unwrap_or(0)
}

struct Pass1State<'a> {
    names: &'a mut NameBank,
    levels: &'a mut LevelArena,
    name_map: &'a mut Vec<NameId>,
    level_map: &'a mut Vec<LevelId>,
    ie_edges: &'a mut Vec<[u32; 2]>,
    let_extra: &'a mut Vec<[u32; 2]>,
    ie_ax_mask: &'a mut Vec<u32>,
    axiom_names: &'a mut Vec<String>,
    ax_masks: &'a mut Vec<u32>,
    raw_decls: &'a mut Vec<RawDeclRec>,
}

fn pass1_record(cur: &mut JsonCursor<'_, '_>, st: &mut Pass1State<'_>) -> Result<(), KernelError> {
    let Pass1State {
        names,
        levels,
        name_map,
        level_map,
        ie_edges,
        let_extra,
        ie_ax_mask,
        axiom_names,
        ax_masks,
        raw_decls,
    } = st;
    let mut rec_in: Option<usize> = None;
    let mut name_str: Option<(u64, String)> = None;
    let mut name_num: Option<(u64, u64)> = None;
    let mut rec_il: Option<usize> = None;
    let mut lvl_succ: Option<u64> = None;
    let mut lvl_param: Option<u64> = None;
    let mut lvl_max: Option<(u32, u32)> = None;
    let mut lvl_imax: Option<(u32, u32)> = None;
    let mut rec_ie: Option<usize> = None;
    let mut edge = [NONE_IE, NONE_IE];
    let mut mask = 0u32;
    let mut inner_err: Option<KernelError> = None;

    let sres = cur.read_object(|key, c| match key {
        "meta" => c.skip_value(),
        "in" => {
            rec_in = Some(c.read_u64()? as usize);
            Ok(())
        }
        "str" => {
            let (mut pre, mut s) = (None, None);
            c.read_object(|k2, c2| match k2 {
                "pre" => {
                    pre = Some(c2.read_u64()?);
                    Ok(())
                }
                "str" => {
                    s = Some(c2.read_str()?.as_str().to_owned());
                    Ok(())
                }
                _ => c2.skip_value(),
            })?;
            name_str = Some((pre.unwrap_or(0), s.unwrap_or_default()));
            Ok(())
        }
        "num" => {
            let (mut pre, mut num) = (None, None);
            c.read_object(|k2, c2| match k2 {
                "pre" => {
                    pre = Some(c2.read_u64()?);
                    Ok(())
                }
                "i" => {
                    num = Some(c2.read_u64()?);
                    Ok(())
                }
                _ => c2.skip_value(),
            })?;
            name_num = Some((pre.unwrap_or(0), num.unwrap_or(0)));
            Ok(())
        }
        "il" => {
            rec_il = Some(c.read_u64()? as usize);
            Ok(())
        }
        "succ" => {
            lvl_succ = Some(c.read_u64()?);
            Ok(())
        }
        "param" => {
            lvl_param = Some(c.read_u64()?);
            Ok(())
        }
        "max" => {
            lvl_max = Some(read_u32_pair(c)?);
            Ok(())
        }
        "imax" => {
            lvl_imax = Some(read_u32_pair(c)?);
            Ok(())
        }
        "ie" => {
            rec_ie = Some(c.read_u64()? as usize);
            Ok(())
        }
        "bvar" | "sort" | "natVal" | "strVal" => c.skip_value(),
        "const" => c.read_object(|k2, c2| match k2 {
            "name" => {
                let raw_n = c2.read_u64()?;
                if let Ok(nid) = res_name(name_map, raw_n) {
                    edge[0] = CONST_REF_TAG | nid;
                    mask |= ax_masks.get(nid as usize).copied().unwrap_or(0);
                }
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "app" => c.read_object(|k2, c2| match k2 {
            "fn" => {
                let f = c2.read_u32()?;
                edge[0] = f;
                mask |= get_ie_mask(ie_ax_mask, f);
                Ok(())
            }
            "arg" => {
                let a = c2.read_u32()?;
                edge[1] = a;
                mask |= get_ie_mask(ie_ax_mask, a);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "lam" | "forallE" => c.read_object(|k2, c2| match k2 {
            "type" => {
                let t = c2.read_u32()?;
                edge[0] = t;
                mask |= get_ie_mask(ie_ax_mask, t);
                Ok(())
            }
            "body" => {
                let b = c2.read_u32()?;
                edge[1] = b;
                mask |= get_ie_mask(ie_ax_mask, b);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "letE" => {
            let (mut t, mut v, mut b) = (NONE_IE, NONE_IE, NONE_IE);
            c.read_object(|k2, c2| match k2 {
                "type" => {
                    t = c2.read_u32()?;
                    Ok(())
                }
                "value" => {
                    v = c2.read_u32()?;
                    Ok(())
                }
                "body" => {
                    b = c2.read_u32()?;
                    Ok(())
                }
                _ => c2.skip_value(),
            })?;
            mask |= get_ie_mask(ie_ax_mask, t)
                | get_ie_mask(ie_ax_mask, v)
                | get_ie_mask(ie_ax_mask, b);
            let idx = let_extra.len() as u32;
            let_extra.push([v, b]);
            edge = [t, LET_EXTRA_TAG | idx];
            Ok(())
        }
        "proj" => c.read_object(|k2, c2| match k2 {
            "typeName" => {
                let raw_n = c2.read_u64()?;
                if let Ok(nid) = res_name(name_map, raw_n) {
                    edge[1] = CONST_REF_TAG | nid;
                    mask |= ax_masks.get(nid as usize).copied().unwrap_or(0);
                }
                Ok(())
            }
            "struct" => {
                let s = c2.read_u32()?;
                edge[0] = s;
                mask |= get_ie_mask(ie_ax_mask, s);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "mdata" => c.read_object(|k2, c2| match k2 {
            "expr" => {
                let e = c2.read_u32()?;
                edge[0] = e;
                mask |= get_ie_mask(ie_ax_mask, e);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "axiom" | "def" | "thm" | "opaque" | "quot" => {
            match parse_raw_scalar_decl(key, c, name_map) {
                Ok(rec) => {
                    let m = match &rec {
                        RawDeclRec::Axiom {
                            name,
                            ty_ie,
                            unsafe_decl,
                            ..
                        } => {
                            let ax_bit = if axiom_names.len() < 30 {
                                let b = 1u32 << axiom_names.len();
                                axiom_names.push(format_name(names, *name));
                                b
                            } else {
                                AXIOM_OVERFLOW_BIT
                            };
                            let m = ax_bit
                                | get_ie_mask(ie_ax_mask, *ty_ie)
                                | if *unsafe_decl {
                                    UNSAFE_OR_PARTIAL_BIT
                                } else {
                                    0
                                };
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Def {
                            name,
                            ty_ie,
                            val_ie,
                            safety,
                            ..
                        } => {
                            let m = get_ie_mask(ie_ax_mask, *ty_ie)
                                | get_ie_mask(ie_ax_mask, *val_ie)
                                | if *safety != Safety::Safe {
                                    UNSAFE_OR_PARTIAL_BIT
                                } else {
                                    0
                                };
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Thm {
                            name,
                            ty_ie,
                            val_ie,
                            ..
                        } => {
                            let m =
                                get_ie_mask(ie_ax_mask, *ty_ie) | get_ie_mask(ie_ax_mask, *val_ie);
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Opaque {
                            name,
                            ty_ie,
                            val_ie,
                            unsafe_decl,
                            ..
                        } => {
                            let m = get_ie_mask(ie_ax_mask, *ty_ie)
                                | get_ie_mask(ie_ax_mask, *val_ie)
                                | if *unsafe_decl {
                                    UNSAFE_OR_PARTIAL_BIT
                                } else {
                                    0
                                };
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Quot { name, ty_ie, .. } => {
                            let m = get_ie_mask(ie_ax_mask, *ty_ie);
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Inductive { .. } => 0,
                    };
                    let _ = m;
                    raw_decls.push(rec);
                    Ok(())
                }
                Err(e) => {
                    inner_err = Some(e);
                    Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
                }
            }
        }
        "inductive" => match parse_raw_ind_group(c, name_map) {
            Ok((types, ctors, recs)) => {
                let mut gmask = 0u32;
                for t in &types {
                    gmask |= get_ie_mask(ie_ax_mask, t.ty_ie);
                    if t.unsafe_decl {
                        gmask |= UNSAFE_OR_PARTIAL_BIT;
                    }
                }
                for ct in &ctors {
                    gmask |= get_ie_mask(ie_ax_mask, ct.ty_ie);
                    if ct.unsafe_decl {
                        gmask |= UNSAFE_OR_PARTIAL_BIT;
                    }
                }
                for rc in &recs {
                    gmask |= get_ie_mask(ie_ax_mask, rc.ty_ie);
                    if rc.unsafe_decl {
                        gmask |= UNSAFE_OR_PARTIAL_BIT;
                    }
                    for rl in &rc.rules {
                        gmask |= get_ie_mask(ie_ax_mask, rl.rhs_ie);
                    }
                }
                for t in &types {
                    set_ax_mask(ax_masks, t.name, gmask);
                }
                for ct in &ctors {
                    set_ax_mask(ax_masks, ct.name, gmask);
                }
                for rc in &recs {
                    set_ax_mask(ax_masks, rc.name, gmask);
                }
                raw_decls.push(RawDeclRec::Inductive { types, ctors, recs });
                Ok(())
            }
            Err(e) => {
                inner_err = Some(e);
                Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
            }
        },
        _ => c.skip_value(),
    });

    if let Some(ke) = inner_err {
        return Err(ke);
    }
    sres.map_err(|se| KernelError::new(None, format!("JSON cursor error: {se}")))?;

    if let Some(idx) = rec_in {
        let nid = if let Some((pre, ref s)) = name_str {
            let pid = res_name(name_map, pre)?;
            intern_name_str(names, pid, s)
        } else if let Some((pre, num)) = name_num {
            let pid = res_name(name_map, pre)?;
            intern_name_num(names, pid, num)
        } else {
            return Err(KernelError::new(None, "malformed name record"));
        };
        if idx >= name_map.len() {
            name_map.resize(idx + 1, 0);
        }
        name_map[idx] = nid;
    } else if let Some(idx) = rec_il {
        let lid = if let Some(u) = lvl_succ {
            let base = res_level(level_map, u)?;
            levels.mk_succ(base)
        } else if let Some(p) = lvl_param {
            let pname = res_name(name_map, p)?;
            levels.mk_param(pname)
        } else if let Some((a, b)) = lvl_max {
            let la = res_level(level_map, a as u64)?;
            let lb = res_level(level_map, b as u64)?;
            levels.mk_max(la, lb)
        } else if let Some((a, b)) = lvl_imax {
            let la = res_level(level_map, a as u64)?;
            let lb = res_level(level_map, b as u64)?;
            levels.mk_imax(la, lb)
        } else {
            return Err(KernelError::new(None, "malformed level record"));
        };
        if idx >= level_map.len() {
            level_map.resize(idx + 1, LevelArena::ZERO);
        }
        level_map[idx] = lid;
    } else if let Some(idx) = rec_ie {
        if idx >= ie_edges.len() {
            ie_edges.resize(idx + 1, [NONE_IE, NONE_IE]);
            ie_ax_mask.resize(idx + 1, 0);
        }
        ie_edges[idx] = edge;
        ie_ax_mask[idx] = mask;
    }
    Ok(())
}

/// Decompiles a slice of kernel declarations (`Def` and `Theorem`) into bounded-depth,
/// `O(|DAG|)` resugared Python 3.12+ `lk` source code.
pub fn lift_decls_to_python(env: &Environment, decls: &[ExtractedDecl]) -> String {
    crate::io::resugar::lift_decls_resugared(env, decls)
}

/// Computes the union of transitive axiom + unsafe bitmasks across all constants and
/// structure projections referenced in `root`.
pub fn expr_axiom_mask(env: &Environment, root: ExprId, const_masks: &HashMap<NameId, u32>) -> u32 {
    let mut visited = BTreeSet::new();
    let mut stack = vec![root];
    let mut mask = 0u32;
    while let Some(u) = stack.pop() {
        if !visited.insert(u) {
            continue;
        }
        match env.exprs.kind(u) {
            ExprKind::BVar(_)
            | ExprKind::FVar(_)
            | ExprKind::Sort(_)
            | ExprKind::NatVal(_)
            | ExprKind::StrVal(_) => {}
            ExprKind::Const(cname, _) => {
                mask |= const_masks.get(&cname).copied().unwrap_or(0);
            }
            ExprKind::Proj(sname, _, s) => {
                mask |= const_masks.get(&sname).copied().unwrap_or(0);
                stack.push(s);
            }
            ExprKind::App(f, a) | ExprKind::Lam(_, _, f, a) | ExprKind::Pi(_, _, f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprKind::Let(_, t, v, b) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
        }
    }
    mask
}
