// SPDX-License-Identifier: BSD-2-Clause

//! Linear-time NDJSON lifting and memory-bounded foundation and target-cone loading.

mod core;
mod ingest;
mod loader;

pub use core::{
    AXIOM_OVERFLOW_BIT, ExtractedDecl, FoundationBundle, UNSAFE_OR_PARTIAL_BIT, expr_axiom_mask,
    lift_decls_to_python,
};
pub(super) use core::{
    RawCtorRec, RawDeclRec, RawIndTypeRec, RawRecRec, RawRecRuleRec, map_ie, res_level, res_name,
};
pub use loader::{load_ndjson_cone, load_ndjson_foundation_and_extract};
