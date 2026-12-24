// SPDX-License-Identifier: BSD-2-Clause

//! Universe substitution and operational NbE reduction modules.
//!
//! Reduction methods currently share checker state with check. The refactor policy
//! records these dependencies until passive stores and free functions replace that facade.

pub mod memo;

pub use crate::nbe::memo::{
    EMPTY_LEVELS, ID_LEVEL_SUB, LevelSliceId, LevelSubId, LevelSubTable, apply_level_sub,
    clear_const_level_slices, intern_level_1, intern_level_slice, level_slice, level_slices_eq,
    mk_level_sub, probe_const_level_slice, reset_level_subs, strip_motive_level,
    subst_const_level_slice,
};

pub(crate) mod apply;
pub(crate) mod derive;
pub(crate) mod eval;
pub(crate) mod recursor;
pub(crate) mod whnf;

pub(crate) mod val;
