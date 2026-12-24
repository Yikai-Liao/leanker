// SPDX-License-Identifier: BSD-2-Clause
//! Restricted artifact extraction and checked admission. Unsupported syntax fails closed.
mod extract;
mod hash;
mod ir;
mod verify;

pub use verify::verify_json;

mod cfg_dom;
mod cfg_ir;
mod cfg_parse;
mod cfg_values;
mod cfg_verify;
pub use cfg_ir::{CFG_OPS, CFG_REPS, CFG_SCHEMA, CfgBlock, CfgNode, CfgRequest, GuardKind};
pub use cfg_verify::{GuardDecision, RejectedGuard, verify_primir_cfg, verify_primir_cfg_json};
