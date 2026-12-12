// SPDX-License-Identifier: BSD-2-Clause

//! Linear-time $O(|DAG|)$ `.olean`/NDJSON -> Python 3.12+ `lk` lifter and
//! memory-bounded 2-pass foundation + target slice loader.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

use flexser::{Error as SerError, ErrorCode, JsonCursor, for_each_ndjson_line};

use crate::env::{
    ConstantInfo, DeclKind, DeclSigMeta, Environment, KernelError, NameArena, ParamMeta, RecRule,
    Reducibility, Safety,
};
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::induct::check_and_add_quot;
use crate::io::cone_scan::{
    CONST_REF_TAG, LET_EXTRA_TAG, NONE_IE, Pass1IeTables, TAG_HI_MASK, get_bit,
    scan_pass1_canonical_ie, unmarked_ie_line,
};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::NatLit;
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
struct RawIndTypeRec {
    name: NameId,
    lparams: Vec<NameId>,
    ty_ie: u32,
    num_params: u32,
    num_indices: u32,
    all: Vec<NameId>,
    ctors: Vec<NameId>,
    is_rec: bool,
    is_reflexive: bool,
    unsafe_decl: bool,
}

#[derive(Clone)]
struct RawCtorRec {
    name: NameId,
    lparams: Vec<NameId>,
    ty_ie: u32,
    induct: NameId,
    cidx: u32,
    num_params: u32,
    num_fields: u32,
    unsafe_decl: bool,
}

#[derive(Clone)]
struct RawRecRuleRec {
    ctor: NameId,
    nfields: u32,
    rhs_ie: u32,
}

#[derive(Clone)]
struct RawRecRec {
    name: NameId,
    lparams: Vec<NameId>,
    ty_ie: u32,
    all: Vec<NameId>,
    num_params: u32,
    num_indices: u32,
    num_motives: u32,
    num_minors: u32,
    rules: Vec<RawRecRuleRec>,
    k: bool,
    unsafe_decl: bool,
}

enum RawDeclRec {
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
        let nid = env.names.lookup_dotted(s);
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
            if let Some(id) = env.names.lookup_dotted(r) {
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
            if let Some(id) = env.names.lookup_dotted(prim) {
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
fn map_ie(expr_map: &[ExprId], raw: u32) -> Result<ExprId, KernelError> {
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
fn res_name(name_map: &[NameId], raw: u64) -> Result<NameId, KernelError> {
    name_map
        .get(raw as usize)
        .copied()
        .ok_or_else(|| KernelError::new(None, format!("unknown raw name {raw}")))
}

#[inline]
fn res_level(level_map: &[LevelId], raw: u64) -> Result<LevelId, KernelError> {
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
    names: &'a mut NameArena,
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
                                axiom_names.push(names.display(*name));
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
            names.mk_str(pid, s)
        } else if let Some((pre, num)) = name_num {
            let pid = res_name(name_map, pre)?;
            names.mk_num(pid, num)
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

#[inline]
fn trap_kerr<T>(
    r: Result<T, KernelError>,
    slot: &mut Option<KernelError>,
    pos: usize,
) -> flexser::Result<T> {
    r.map_err(|e| {
        *slot = Some(e);
        SerError::new(ErrorCode::InvalidSyntax, pos)
    })
}

fn read_names_vec(
    c: &mut JsonCursor<'_, '_>,
    name_map: &[NameId],
) -> Result<Vec<NameId>, KernelError> {
    let mut out = Vec::new();
    let mut kerr = None;
    c.read_array(|c2| {
        let pos = c2.position();
        let raw = c2.read_u64()?;
        out.push(trap_kerr(res_name(name_map, raw), &mut kerr, pos)?);
        Ok(())
    })
    .map_err(|se| kerr.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
    Ok(out)
}

fn parse_raw_scalar_decl(
    tag: &str,
    c: &mut JsonCursor<'_, '_>,
    name_map: &[NameId],
) -> Result<RawDeclRec, KernelError> {
    let (mut name, mut lparams, mut ty_ie, mut val_ie) = (0, Vec::new(), NONE_IE, NONE_IE);
    let (mut reducibility, mut safety, mut unsafe_decl) =
        (Reducibility::Opaque, Safety::Safe, false);
    let mut kind = String::new();
    let mut kerr = None;
    c.read_object(|k, c2| {
        let pos = c2.position();
        match k {
            "name" => name = trap_kerr(res_name(name_map, c2.read_u64()?), &mut kerr, pos)?,
            "levelParams" => lparams = trap_kerr(read_names_vec(c2, name_map), &mut kerr, pos)?,
            "type" => ty_ie = c2.read_u32()?,
            "value" => val_ie = c2.read_u32()?,
            "isUnsafe" => unsafe_decl = c2.read_bool()?,
            "kind" => kind = c2.read_str()?.as_str().to_owned(),
            "safety" => {
                safety = match c2.read_str()?.as_str() {
                    "safe" => Safety::Safe,
                    "partial" => Safety::Partial,
                    _ => Safety::Unsafe,
                };
            }
            "hints" => {
                if c2.peek_ws()? == b'"' {
                    reducibility = match c2.read_str()?.as_str() {
                        "abbrev" => Reducibility::Abbrev,
                        _ => Reducibility::Opaque,
                    };
                } else {
                    let mut h = 0u32;
                    c2.read_object(|hk, hc| {
                        if hk == "regular" {
                            h = hc.read_u32()?;
                        } else {
                            hc.skip_value()?;
                        }
                        Ok(())
                    })?;
                    reducibility = Reducibility::Regular(h);
                }
            }
            _ => c2.skip_value()?,
        }
        Ok(())
    })
    .map_err(|se| kerr.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

    Ok(match tag {
        "axiom" => RawDeclRec::Axiom {
            name,
            lparams,
            ty_ie,
            unsafe_decl,
        },
        "def" => RawDeclRec::Def {
            name,
            lparams,
            ty_ie,
            val_ie,
            reducibility,
            safety,
        },
        "thm" => RawDeclRec::Thm {
            name,
            lparams,
            ty_ie,
            val_ie,
        },
        "opaque" => RawDeclRec::Opaque {
            name,
            lparams,
            ty_ie,
            val_ie,
            unsafe_decl,
        },
        _ => RawDeclRec::Quot {
            name,
            lparams,
            ty_ie,
            kind,
        },
    })
}

type ParsedIndGroup = (Vec<RawIndTypeRec>, Vec<RawCtorRec>, Vec<RawRecRec>);

fn parse_raw_ind_group(
    c: &mut JsonCursor<'_, '_>,
    name_map: &[NameId],
) -> Result<ParsedIndGroup, KernelError> {
    let (mut types, mut ctors, mut recs) = (Vec::new(), Vec::new(), Vec::new());
    let mut kerr: Option<KernelError> = None;
    c.read_object(|k, c2| match k {
        "types" => c2.read_array(|c3| {
            let mut rec = RawIndTypeRec {
                name: 0,
                lparams: Vec::new(),
                ty_ie: NONE_IE,
                num_params: 0,
                num_indices: 0,
                all: Vec::new(),
                ctors: Vec::new(),
                is_rec: false,
                is_reflexive: false,
                unsafe_decl: false,
            };
            c3.read_object(|tk, tc| {
                let p = tc.position();
                match tk {
                    "name" => {
                        rec.name = trap_kerr(res_name(name_map, tc.read_u64()?), &mut kerr, p)?
                    }
                    "levelParams" => {
                        rec.lparams = trap_kerr(read_names_vec(tc, name_map), &mut kerr, p)?
                    }
                    "type" => rec.ty_ie = tc.read_u32()?,
                    "numParams" => rec.num_params = tc.read_u32()?,
                    "numIndices" => rec.num_indices = tc.read_u32()?,
                    "all" => rec.all = trap_kerr(read_names_vec(tc, name_map), &mut kerr, p)?,
                    "ctors" => rec.ctors = trap_kerr(read_names_vec(tc, name_map), &mut kerr, p)?,
                    "isRec" => rec.is_rec = tc.read_bool()?,
                    "isReflexive" => rec.is_reflexive = tc.read_bool()?,
                    "isUnsafe" => rec.unsafe_decl = tc.read_bool()?,
                    _ => tc.skip_value()?,
                }
                Ok(())
            })?;
            types.push(rec);
            Ok(())
        }),
        "ctors" => c2.read_array(|c3| {
            let mut rec = RawCtorRec {
                name: 0,
                lparams: Vec::new(),
                ty_ie: NONE_IE,
                induct: 0,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                unsafe_decl: false,
            };
            c3.read_object(|ck, cc| {
                let p = cc.position();
                match ck {
                    "name" => {
                        rec.name = trap_kerr(res_name(name_map, cc.read_u64()?), &mut kerr, p)?
                    }
                    "levelParams" => {
                        rec.lparams = trap_kerr(read_names_vec(cc, name_map), &mut kerr, p)?
                    }
                    "type" => rec.ty_ie = cc.read_u32()?,
                    "induct" => {
                        rec.induct = trap_kerr(res_name(name_map, cc.read_u64()?), &mut kerr, p)?
                    }
                    "cidx" => rec.cidx = cc.read_u32()?,
                    "numParams" => rec.num_params = cc.read_u32()?,
                    "numFields" => rec.num_fields = cc.read_u32()?,
                    "isUnsafe" => rec.unsafe_decl = cc.read_bool()?,
                    _ => cc.skip_value()?,
                }
                Ok(())
            })?;
            ctors.push(rec);
            Ok(())
        }),
        "recs" => c2.read_array(|c3| {
            let mut rec = RawRecRec {
                name: 0,
                lparams: Vec::new(),
                ty_ie: NONE_IE,
                all: Vec::new(),
                num_params: 0,
                num_indices: 0,
                num_motives: 0,
                num_minors: 0,
                rules: Vec::new(),
                k: false,
                unsafe_decl: false,
            };
            c3.read_object(|rk, rc| {
                let p = rc.position();
                match rk {
                    "name" => {
                        rec.name = trap_kerr(res_name(name_map, rc.read_u64()?), &mut kerr, p)?
                    }
                    "levelParams" => {
                        rec.lparams = trap_kerr(read_names_vec(rc, name_map), &mut kerr, p)?
                    }
                    "type" => rec.ty_ie = rc.read_u32()?,
                    "all" => rec.all = trap_kerr(read_names_vec(rc, name_map), &mut kerr, p)?,
                    "numParams" => rec.num_params = rc.read_u32()?,
                    "numIndices" => rec.num_indices = rc.read_u32()?,
                    "numMotives" => rec.num_motives = rc.read_u32()?,
                    "numMinors" => rec.num_minors = rc.read_u32()?,
                    "rules" => rc.read_array(|rlc| {
                        let (mut ctor, mut nfields, mut rhs_ie) = (0, 0u32, NONE_IE);
                        rlc.read_object(|rlk, rlcc| {
                            let rp = rlcc.position();
                            match rlk {
                                "ctor" => {
                                    ctor = trap_kerr(
                                        res_name(name_map, rlcc.read_u64()?),
                                        &mut kerr,
                                        rp,
                                    )?
                                }
                                "nfields" => nfields = rlcc.read_u32()?,
                                "rhs" => rhs_ie = rlcc.read_u32()?,
                                _ => rlcc.skip_value()?,
                            }
                            Ok(())
                        })?;
                        rec.rules.push(RawRecRuleRec {
                            ctor,
                            nfields,
                            rhs_ie,
                        });
                        Ok(())
                    })?,
                    "k" => rec.k = rc.read_bool()?,
                    "isUnsafe" => rec.unsafe_decl = rc.read_bool()?,
                    _ => rc.skip_value()?,
                }
                Ok(())
            })?;
            recs.push(rec);
            Ok(())
        }),
        _ => c2.skip_value(),
    })
    .map_err(|se| kerr.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
    Ok((types, ctors, recs))
}

enum Pass2ExprOp {
    BVar(u32),
    Sort(u64),
    Const(u64, Vec<u64>),
    App(u32, u32),
    Binder(bool, u64, BinderInfo, u32, u32),
    Let(u64, u32, u32, u32),
    Proj(u64, u32, u32),
    Nat(String),
    Str(String),
    MData(u32),
}

type BinderChainMap = HashMap<u32, (u8, NameId, BinderInfo, u32)>;

fn pass2_ie_record(
    cur: &mut JsonCursor<'_, '_>,
    env: &mut Environment,
    name_map: &[NameId],
    level_map: &[LevelId],
    keep_ie: &[u64],
    expr_map: &mut [ExprId],
    binder_chain: Option<&mut BinderChainMap>,
) -> Result<(), KernelError> {
    // Fast check if `"ie"` is NOT marked when `"ie"` comes first; because JSON object keys in
    // `lean4export` can put `"ie"` either first or second, parse lightly into `Pass2ExprOp`.
    let mut rec_ie: Option<u32> = None;
    let mut op: Option<Pass2ExprOp> = None;

    cur.read_object(|key, c| {
        match key {
            "ie" => rec_ie = Some(c.read_u32()?),
            "bvar" => op = Some(Pass2ExprOp::BVar(c.read_u32()?)),
            "sort" => op = Some(Pass2ExprOp::Sort(c.read_u64()?)),
            "natVal" => op = Some(Pass2ExprOp::Nat(c.read_str()?.as_str().to_owned())),
            "strVal" => op = Some(Pass2ExprOp::Str(c.read_str()?.as_str().to_owned())),
            "const" => {
                let (mut n, mut us) = (0u64, Vec::new());
                c.read_object(|k2, c2| {
                    match k2 {
                        "name" => n = c2.read_u64()?,
                        "us" => c2.read_array(|c3| {
                            us.push(c3.read_u64()?);
                            Ok(())
                        })?,
                        _ => c2.skip_value()?,
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::Const(n, us));
            }
            "app" => {
                let (mut f, mut a) = (0u32, 0u32);
                c.read_object(|k2, c2| {
                    match k2 {
                        "fn" => f = c2.read_u32()?,
                        "arg" => a = c2.read_u32()?,
                        _ => c2.skip_value()?,
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::App(f, a));
            }
            "lam" | "forallE" => {
                let is_pi = key == "forallE";
                let (mut n, mut bi, mut t, mut b) = (0u64, BinderInfo::Default, 0u32, 0u32);
                c.read_object(|k2, c2| match k2 {
                    "name" => {
                        n = c2.read_u64()?;
                        Ok(())
                    }
                    "type" => {
                        t = c2.read_u32()?;
                        Ok(())
                    }
                    "body" => {
                        b = c2.read_u32()?;
                        Ok(())
                    }
                    "binderInfo" => {
                        bi = match c2.read_str()?.as_str() {
                            "implicit" => BinderInfo::Implicit,
                            "strictImplicit" => BinderInfo::StrictImplicit,
                            "instImplicit" => BinderInfo::InstImplicit,
                            _ => BinderInfo::Default,
                        };
                        Ok(())
                    }
                    _ => c2.skip_value(),
                })?;
                op = Some(Pass2ExprOp::Binder(is_pi, n, bi, t, b));
            }
            "letE" => {
                let (mut n, mut t, mut v, mut b) = (0u64, 0u32, 0u32, 0u32);
                c.read_object(|k2, c2| {
                    match k2 {
                        "name" => n = c2.read_u64()?,
                        "type" => t = c2.read_u32()?,
                        "value" => v = c2.read_u32()?,
                        "body" => b = c2.read_u32()?,
                        _ => c2.skip_value()?,
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::Let(n, t, v, b));
            }
            "proj" => {
                let (mut tn, mut idx, mut s) = (0u64, 0u32, 0u32);
                c.read_object(|k2, c2| {
                    match k2 {
                        "typeName" => tn = c2.read_u64()?,
                        "idx" => idx = c2.read_u32()?,
                        "struct" => s = c2.read_u32()?,
                        _ => c2.skip_value()?,
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::Proj(tn, idx, s));
            }
            "mdata" => {
                let mut e = 0u32;
                c.read_object(|k2, c2| {
                    if k2 == "expr" {
                        e = c2.read_u32()?;
                    } else {
                        c2.skip_value()?;
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::MData(e));
            }
            _ => c.skip_value()?,
        }
        Ok(())
    })
    .map_err(|se| KernelError::new(None, format!("Pass-2 JSON error: {se}")))?;

    let Some(raw_ie) = rec_ie else {
        return Ok(());
    };
    if !get_bit(keep_ie, raw_ie) {
        return Ok(());
    }
    let Some(op) = op else {
        return Err(KernelError::new(
            None,
            format!("missing op for ie {raw_ie}"),
        ));
    };

    let built = match op {
        Pass2ExprOp::BVar(i) => env.exprs.mk_bvar(i),
        Pass2ExprOp::Sort(u) => {
            let lid = res_level(level_map, u)?;
            env.exprs.mk_sort(&env.levels, lid)
        }
        Pass2ExprOp::Const(n, us) => {
            let nid = res_name(name_map, n)?;
            let mut lvec = Vec::with_capacity(us.len());
            for u in us {
                lvec.push(res_level(level_map, u)?);
            }
            env.exprs.mk_const(&env.levels, nid, &lvec)
        }
        Pass2ExprOp::App(f, a) => {
            let ef = map_ie(expr_map, f)?;
            let ea = map_ie(expr_map, a)?;
            env.exprs.mk_app(ef, ea)
        }
        Pass2ExprOp::Binder(is_pi, n, bi, t, b) => {
            let nid = res_name(name_map, n)?;
            if let Some(bc) = binder_chain {
                bc.insert(raw_ie, (if is_pi { 1 } else { 2 }, nid, bi, b));
            }
            let et = map_ie(expr_map, t)?;
            let eb = map_ie(expr_map, b)?;
            if is_pi {
                env.exprs.mk_pi(nid, bi, et, eb)
            } else {
                env.exprs.mk_lam(nid, bi, et, eb)
            }
        }
        Pass2ExprOp::Let(n, t, v, b) => {
            let nid = res_name(name_map, n)?;
            if let Some(bc) = binder_chain {
                bc.insert(raw_ie, (3, nid, BinderInfo::Default, b));
            }
            let et = map_ie(expr_map, t)?;
            let ev = map_ie(expr_map, v)?;
            let eb = map_ie(expr_map, b)?;
            env.exprs.mk_let(nid, et, ev, eb)
        }
        Pass2ExprOp::Proj(tn, idx, s) => {
            let nid = res_name(name_map, tn)?;
            let es = map_ie(expr_map, s)?;
            env.exprs.mk_proj(nid, idx, es)
        }
        Pass2ExprOp::Nat(s) => {
            let nl = NatLit::from_decimal_str(&s)
                .ok_or_else(|| KernelError::new(None, "invalid natVal"))?;
            env.exprs.intern_nat(nl)
        }
        Pass2ExprOp::Str(s) => env.exprs.intern_str(&s),
        Pass2ExprOp::MData(e) => {
            if let Some(bc) = binder_chain
                && let Some(&entry) = bc.get(&e)
            {
                bc.insert(raw_ie, entry);
            }
            map_ie(expr_map, e)?
        }
    };
    expr_map[raw_ie as usize] = built;
    Ok(())
}

fn build_decl_sig_meta(
    mut ty_ie: u32,
    val_ie: Option<u32>,
    binder_chain: &HashMap<u32, (u8, NameId, BinderInfo, u32)>,
) -> DeclSigMeta {
    if binder_chain.is_empty() {
        return DeclSigMeta::default();
    }
    let mut params = Vec::new();
    while let Some(&(1, name, bi, next)) = binder_chain.get(&ty_ie) {
        params.push(ParamMeta { name, bi });
        ty_ie = next;
    }
    let mut val_binders = Vec::new();
    if let Some(mut cur) = val_ie {
        while let Some(&(1 | 2, name, bi, next)) = binder_chain.get(&cur) {
            val_binders.push(ParamMeta { name, bi });
            cur = next;
        }
        while let Some(&(3, name, bi, next)) = binder_chain.get(&cur) {
            val_binders.push(ParamMeta { name, bi });
            cur = next;
        }
    }
    DeclSigMeta {
        params,
        val_binders,
    }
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
