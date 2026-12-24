// SPDX-License-Identifier: BSD-2-Clause
//! Restricted artifact extraction and checked admission. Unsupported syntax fails closed.
mod extract;
mod hash;
mod ir;
mod verify;

pub use verify::verify_json;
