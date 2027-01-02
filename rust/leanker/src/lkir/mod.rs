// SPDX-License-Identifier: BSD-2-Clause

//! Verify host-neutral models, not the source programs that produced them.
//! Verification checks exact control-flow inventories and linear ownership before
//! admitting definitions and replaying proofs. No partial result escapes on error.

mod cap;
mod ir;
mod lower;
mod obligation;
mod prelude;
mod verify;
mod walk;

pub use cap::{GapReceipt, LkReject, analyze};
pub use ir::*;
pub use verify::{
    LkDigest, LkReport, claim_digest, iface_digest, verify_lkir_module,
    verify_lkir_module_with_base,
};
