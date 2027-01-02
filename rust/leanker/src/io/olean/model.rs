// SPDX-License-Identifier: BSD-2-Clause

//! Olean model implementation.

use crate::io::olean::*;

pub(crate) struct LoadedModule {
    pub(crate) label: String,
    pub(crate) canon: Option<PathBuf>,
    pub(crate) parts: Vec<Vec<u8>>,
    pub(crate) keep: Option<HashSet<NameId>>,
}

pub(crate) enum DeferredValue {
    Eager(ExprId),
    Lazy {
        mod_idx: u32,
        value_ptr: u64,
        level_params: Vec<NameId>,
        safety: Safety,
        allowed_self: Vec<NameId>,
    },
}

pub(crate) struct OleanDeferred {
    pub(crate) decl_index: usize,
    pub(crate) mod_idx: u32,
    pub(crate) wf_ceiling: u32,
    pub(crate) tc_ceiling: u32,
    pub(crate) name: NameId,
    pub(crate) ty: ExprId,
    pub(crate) payload: DeferredValue,
    pub(crate) require_prop_ty: bool,
}

#[derive(Default)]
pub(crate) struct ModuleDecodeCaches {
    pub(super) binders: Option<crate::io::binders::Binders>,
    pub(crate) names: FlatMap<u64, NameId>,
    pub(crate) levels: FlatMap<u64, LevelId>,
    pub(crate) exprs: FlatMap<u64, ExprId>,
}

impl ModuleDecodeCaches {
    pub(super) fn for_export() -> Self {
        Self {
            binders: Some(Default::default()),
            ..Default::default()
        }
    }
}

#[derive(Default)]
pub(crate) struct WorkerDecodeScratch {
    pub(crate) names: FlatMap<(u32, u64), Option<NameId>>,
    pub(crate) levels: FlatMap<u64, LevelId>,
    pub(crate) exprs: FlatMap<u64, ExprId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DepSummary {
    Empty,
    One(u32),
    Two(u32, u32),
    Many,
}

impl DepSummary {
    pub(crate) fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, x) | (x, Self::Empty) => x,
            (Self::Many, _) | (_, Self::Many) => Self::Many,
            (Self::One(a), Self::One(b)) => {
                if a == b {
                    Self::One(a)
                } else {
                    Self::Two(a, b)
                }
            }
            (Self::One(x), Self::Two(a, b)) | (Self::Two(a, b), Self::One(x)) => {
                if x == a || x == b {
                    Self::Two(a, b)
                } else {
                    Self::Many
                }
            }
            (Self::Two(a, b), Self::Two(c, d)) => {
                if (a == c && b == d) || (a == d && b == c) {
                    Self::Two(a, b)
                } else {
                    Self::Many
                }
            }
        }
    }
}

pub(crate) enum ModuleUnit {
    Single {
        name: NameId,
        entry: OleanConstEntry,
    },
    InductiveBlock {
        leader: NameId,
        expected_all: Vec<NameId>,
        inds: Vec<(NameId, OleanConstEntry)>,
        ctors: Vec<(NameId, OleanConstEntry)>,
        recs: Vec<(NameId, OleanConstEntry)>,
    },
}
