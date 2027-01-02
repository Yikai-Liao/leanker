// SPDX-License-Identifier: BSD-2-Clause

//! Type checking, conversion, and checker session ownership.

pub(crate) mod admission;
pub(crate) mod api;
pub mod checker;
pub(crate) mod conv;
pub(crate) mod delta;
pub mod induct;
pub(crate) mod induct_nested;
pub(crate) mod infer;
pub(crate) mod recursor;
pub(crate) mod relevance;
pub(crate) mod runtime;
pub mod session;
pub(crate) mod spine;
pub(crate) mod state;
pub(crate) mod value_type;

pub(crate) mod neutral;
pub(crate) mod state_cache;
pub(crate) mod state_eval;
pub(crate) mod state_reset;
pub(crate) mod value_env;
pub(crate) mod values;

pub(crate) mod context;
