// SPDX-License-Identifier: BSD-2-Clause

//! Extracted declarations and dependency metadata for the NDJSON cone reader.

use std::collections::HashMap;

use flexser::{Error as SerError, ErrorCode, JsonCursor};

use crate::expr::ExprId;
use crate::io::cone_scan::{LET_EXTRA_TAG, MISSING_NAME, NONE_IE, TAG_HI_MASK, get_bit};
use crate::syntax::theory::{ConstantInfo, Environment, KernelError, Reducibility, Safety};
use crate::syntax::{LevelId, NameId};

pub(super) fn cone_err(msg: impl Into<String>) -> KernelError {
    KernelError::new(None, msg)
}

/// Bit 30 marks reachability of at least one axiom with index 30 or higher.
pub const AXIOM_OVERFLOW_BIT: u32 = 1u32 << 30;

/// Bit 31 marks transitive reachability of any `unsafe` or `partial` declaration.
pub const UNSAFE_OR_PARTIAL_BIT: u32 = 1u32 << 31;

/// A declaration header and its optional retained body or proof term.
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
    /// Axiom names in declaration order, indexed by the exact footprint bitsets.
    pub axiom_names: Vec<String>,
    pub(in crate::io) axiom_ids: Vec<NameId>,
    /// Compact summary of complete footprints for admitted constants, when tracked.
    /// Bits 0 through 29 are individual axioms; see [`AXIOM_OVERFLOW_BIT`] and
    /// [`UNSAFE_OR_PARTIAL_BIT`] for the remaining bits. Use the exact footprint for policy.
    pub const_axiom_masks: HashMap<NameId, u32>,
    pub(in crate::io) footprints: HashMap<NameId, ExactFootprint>,
}

impl FoundationBundle {
    /// Returns exact axiom names for an admitted constant, or `None` if its
    /// footprint is incomplete or this bundle was loaded without tracking.
    pub fn exact_axioms(&self, name: NameId) -> Option<impl Iterator<Item = &str>> {
        self.footprints.get(&name)?.axiom_names(&self.axiom_names)
    }
}

#[derive(Clone, Default)]
pub(in crate::io) struct ExactFootprint {
    axioms: Vec<u64>,
    pub(in crate::io) non_safe: bool,
    pub(super) incomplete: bool,
}

impl ExactFootprint {
    pub(super) fn add_axiom(&mut self, index: usize) {
        self.axioms.resize(self.axioms.len().max(index / 64 + 1), 0);
        self.axioms[index / 64] |= 1 << (index % 64);
    }

    pub(in crate::io) fn axiom_names<'a>(
        &'a self,
        names: &'a [String],
    ) -> Option<impl Iterator<Item = &'a str>> {
        if self.incomplete {
            return None;
        }
        Some(self.axiom_indices().map(|i| names[i].as_str()))
    }

    pub(in crate::io) fn axioms<'a>(
        &'a self,
        ids: &'a [NameId],
        names: &'a [String],
    ) -> Option<impl Iterator<Item = (NameId, &'a str)>> {
        if self.incomplete {
            return None;
        }
        Some(self.axiom_indices().map(|i| (ids[i], names[i].as_str())))
    }

    fn axiom_indices(&self) -> impl Iterator<Item = usize> + '_ {
        self.axioms.iter().enumerate().flat_map(|(word, &bits)| {
            let mut bits = bits;
            std::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let bit = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                Some(word * 64 + bit)
            })
        })
    }

    pub(super) fn compact_mask(&self) -> u32 {
        let first = self.axioms.first().copied().unwrap_or(0);
        let overflow = first >> 30 != 0 || self.axioms.len() > 1;
        (first as u32 & (AXIOM_OVERFLOW_BIT - 1))
            | if overflow { AXIOM_OVERFLOW_BIT } else { 0 }
            | if self.non_safe {
                UNSAFE_OR_PARTIAL_BIT
            } else {
                0
            }
    }

    pub(super) fn merge(&mut self, other: &Self) {
        self.axioms
            .resize(self.axioms.len().max(other.axioms.len()), 0);
        for (word, &bits) in self.axioms.iter_mut().zip(&other.axioms) {
            *word |= bits;
        }
        self.non_safe |= other.non_safe;
        self.incomplete |= other.incomplete;
    }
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

impl RawDeclRec {
    pub(super) fn visit_members(&self, mut visit: impl FnMut(NameId, bool)) {
        match self {
            Self::Axiom {
                name, unsafe_decl, ..
            }
            | Self::Opaque {
                name, unsafe_decl, ..
            } => {
                visit(*name, *unsafe_decl);
            }
            Self::Def { name, safety, .. } => visit(*name, *safety != Safety::Safe),
            Self::Thm { name, .. } | Self::Quot { name, .. } => visit(*name, false),
            Self::Inductive { types, ctors, recs } => {
                types.iter().for_each(|t| visit(t.name, t.unsafe_decl));
                ctors.iter().for_each(|c| visit(c.name, c.unsafe_decl));
                recs.iter().for_each(|r| visit(r.name, r.unsafe_decl));
            }
        }
    }

    pub(super) fn visit_roots(&self, mut visit: impl FnMut(u32)) {
        match self {
            Self::Axiom { ty_ie, .. } | Self::Quot { ty_ie, .. } => visit(*ty_ie),
            Self::Def { ty_ie, val_ie, .. }
            | Self::Opaque { ty_ie, val_ie, .. }
            | Self::Thm { ty_ie, val_ie, .. } => {
                visit(*ty_ie);
                visit(*val_ie);
            }
            Self::Inductive { types, ctors, recs } => {
                types.iter().for_each(|t| visit(t.ty_ie));
                ctors.iter().for_each(|c| visit(c.ty_ie));
                for r in recs {
                    visit(r.ty_ie);
                    r.rules.iter().for_each(|rule| visit(rule.rhs_ie));
                }
            }
        }
    }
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
        Err(cone_err(format!("unmaterialized raw ie {raw}")))
    } else {
        Ok(e)
    }
}

#[inline]
pub(super) fn expression_edges([first, second]: [u32; 2], lets: &[[u32; 2]]) -> [u32; 3] {
    if second != NONE_IE && second & TAG_HI_MASK == LET_EXTRA_TAG {
        let [value, body] = lets[(second & !TAG_HI_MASK) as usize];
        [first, value, body]
    } else {
        [first, second, NONE_IE]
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
    let Some(&edges) = ie_edges.get(parent as usize) else {
        return;
    };
    for child in expression_edges(edges, let_extra) {
        if child & TAG_HI_MASK == 0 && !get_bit(keep_ie, child) {
            set_bit(keep_ie, child);
            if child >= parent {
                worklist.push(child);
            }
        }
    }
}

#[inline]
pub(in crate::io) fn res_name(name_map: &[NameId], raw: u64) -> Result<NameId, KernelError> {
    name_map
        .get(raw as usize)
        .copied()
        .filter(|&name| name != MISSING_NAME)
        .ok_or_else(|| cone_err(format!("unknown raw name {raw}")))
}

#[inline]
pub(in crate::io) fn res_level(level_map: &[LevelId], raw: u64) -> Result<LevelId, KernelError> {
    level_map
        .get(raw as usize)
        .copied()
        .ok_or_else(|| cone_err(format!("unknown raw level {raw}")))
}
