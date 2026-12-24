// SPDX-License-Identifier: BSD-2-Clause

//! Domain-agnostic bidirectional CIC lowerer and kernel TypeChecker admission gate.
mod ctx;
mod decl;
mod stmt;
pub(crate) use ctx::{FnDeclKind, LocalSlot, LowerCtx, UsingDict, lk_attr_name, span_err};
pub(super) use ctx::{
    compute_regular_height, is_any_annotation, is_lk_call, parse_param_call_args,
    unwrap_param_binder,
};
pub(crate) use decl::BodyAcc;
pub(crate) use decl::lower_module;
