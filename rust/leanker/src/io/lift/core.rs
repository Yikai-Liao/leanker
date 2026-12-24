// SPDX-License-Identifier: BSD-2-Clause

//! Extracted declarations, raw records, and shared lifting operations.

use std::collections::{BTreeSet, HashMap};

use flexser::{Error as SerError, ErrorCode, JsonCursor};

use crate::expr::{ExprId, ExprKind};
use crate::io::cone_scan::{CONST_REF_TAG, LET_EXTRA_TAG, NONE_IE, TAG_HI_MASK, get_bit};
use crate::syntax::theory::{ConstantInfo, Environment, KernelError, Reducibility, Safety};
use crate::syntax::{LevelId, NameId};

pub(super) fn lift_err(msg: impl Into<String>) -> KernelError {
    KernelError::new(None, msg)
}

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
pub(in crate::io) struct RawIndTypeRec {
    pub(in crate::io) name: NameId,
    pub(in crate::io) lparams: Vec<NameId>,
    pub(in crate::io) ty_ie: u32,
    pub(in crate::io) num_params: u32,
    pub(in crate::io) num_indices: u32,
    pub(in crate::io) all: Vec<NameId>,
    pub(in crate::io) ctors: Vec<NameId>,
    pub(in crate::io) is_rec: bool,
    pub(in crate::io) is_reflexive: bool,
    pub(in crate::io) unsafe_decl: bool,
}

#[derive(Clone)]
pub(in crate::io) struct RawCtorRec {
    pub(in crate::io) name: NameId,
    pub(in crate::io) lparams: Vec<NameId>,
    pub(in crate::io) ty_ie: u32,
    pub(in crate::io) induct: NameId,
    pub(in crate::io) cidx: u32,
    pub(in crate::io) num_params: u32,
    pub(in crate::io) num_fields: u32,
    pub(in crate::io) unsafe_decl: bool,
}

#[derive(Clone)]
pub(in crate::io) struct RawRecRuleRec {
    pub(in crate::io) ctor: NameId,
    pub(in crate::io) nfields: u32,
    pub(in crate::io) rhs_ie: u32,
}

#[derive(Clone)]
pub(in crate::io) struct RawRecRec {
    pub(in crate::io) name: NameId,
    pub(in crate::io) lparams: Vec<NameId>,
    pub(in crate::io) ty_ie: u32,
    pub(in crate::io) all: Vec<NameId>,
    pub(in crate::io) num_params: u32,
    pub(in crate::io) num_indices: u32,
    pub(in crate::io) num_motives: u32,
    pub(in crate::io) num_minors: u32,
    pub(in crate::io) rules: Vec<RawRecRuleRec>,
    pub(in crate::io) k: bool,
    pub(in crate::io) unsafe_decl: bool,
}

pub(in crate::io) enum RawDeclRec {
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
pub(super) fn set_bit(bits: &mut Vec<u64>, idx: u32) {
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
pub(super) fn set_ax_mask(ax_masks: &mut Vec<u32>, nid: NameId, mask: u32) {
    if mask == 0 {
        return;
    }
    let idx = nid as usize;
    if idx >= ax_masks.len() {
        ax_masks.resize(idx + 1, 0);
    }
    ax_masks[idx] = mask;
}

pub(super) fn read_u32_pair(c: &mut JsonCursor<'_, '_>) -> flexser::Result<(u32, u32)> {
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

#[inline]
pub(in crate::io) fn map_ie(expr_map: &[ExprId], raw: u32) -> Result<ExprId, KernelError> {
    let e = expr_map.get(raw as usize).copied().unwrap_or(u32::MAX);
    if e == u32::MAX {
        Err(lift_err(format!("unmaterialized raw ie {raw}")))
    } else {
        Ok(e)
    }
}

#[inline]
pub(super) fn mark_children(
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
pub(in crate::io) fn res_name(name_map: &[NameId], raw: u64) -> Result<NameId, KernelError> {
    name_map
        .get(raw as usize)
        .copied()
        .ok_or_else(|| lift_err(format!("unknown raw name {raw}")))
}

#[inline]
pub(in crate::io) fn res_level(level_map: &[LevelId], raw: u64) -> Result<LevelId, KernelError> {
    level_map
        .get(raw as usize)
        .copied()
        .ok_or_else(|| lift_err(format!("unknown raw level {raw}")))
}

#[inline]
pub(super) fn get_ie_mask(ie_ax_mask: &[u32], raw: u32) -> u32 {
    ie_ax_mask.get(raw as usize).copied().unwrap_or(0)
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
