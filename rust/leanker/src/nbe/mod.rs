// SPDX-License-Identifier: BSD-2-Clause

//! Stratum 1 (`nbe`): policy-free Normalization-by-Evaluation (NbE) reduction virtual machine.
//!
//! Architectural contracts enforced mechanically by `policy.toml`:
//! - Depends strictly on Stratum 0 (`crate::syntax`); zero upward imports from `check`, `io`,
//!   `open`, `solve`, `lang`, `driver`, or `perf`.
//! - Operates over read-only `&Theory` / `&LevelBank` and thread-local passive worker state under
//!   Paradigm P3 (zero CIC typing judgments, zero `unsafe`, zero `Arc` or interior mutability).

pub mod memo;

pub use crate::nbe::memo::{
    EMPTY_LEVELS, ID_LEVEL_SUB, LevelSliceId, LevelSubId, LevelSubTable, apply_level_sub,
    clear_const_level_slices, intern_level_1, intern_level_slice, level_slice, level_slices_eq,
    mk_level_sub, probe_const_level_slice, reset_level_subs, strip_motive_level,
    subst_const_level_slice,
};
