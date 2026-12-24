// SPDX-License-Identifier: BSD-2-Clause

//! Bidirectional `.olean`/NDJSON <-> Python 3.12+ `lk` resugarer, lifter, and equivalence auditor.

/// Unbounded transitive axiom and safety footprint analysis.
pub mod axioms;
/// Claim-set specification firewall.
pub mod claims;
mod cone_scan;
pub mod equiv;
pub mod lift;
mod lift_parse;
pub mod mangle;
mod nat_order;
pub mod prelude;
pub mod resugar;
/// Kernel-verified computational vector checks.
pub mod vectors;

pub mod import;
pub mod olean;
