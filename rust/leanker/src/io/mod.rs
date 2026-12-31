// SPDX-License-Identifier: BSD-2-Clause

//! Language-neutral proof import, equivalence, and dependency-cone analysis.

/// Unbounded transitive axiom and safety footprint analysis.
pub mod axioms;
/// NDJSON dependency-cone loading and retained declaration bodies.
pub mod cone;
mod cone_scan;
pub mod equiv;
pub mod mangle;
mod nat_order;
pub mod prelude;

pub mod import;
pub mod olean;
