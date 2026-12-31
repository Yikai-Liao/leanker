// SPDX-License-Identifier: BSD-2-Clause
//! Retained engine APIs from the 0.1 facade.

/// Compatibility exports for environment metadata and checker sessions.
pub mod env {
    pub use crate::check::session::*;

    pub use crate::syntax::theory::*;
}
/// Compatibility exports for NDJSON and framed environment import.
pub mod import {
    pub use crate::io::import::*;
}
/// Compatibility exports for Lean object file import.
pub mod olean {
    pub use crate::io::olean::*;
}
/// Compatibility exports for type checking and persistent sessions.
pub mod tc {
    pub use crate::check::checker::*;
    pub use crate::check::session::{ScopedTcSession, WorkerTcSession};
}

pub use crate::audit::{ClaimSet, add_decl_checked, add_theorem_checked};
pub use crate::expr::{BankSlice, BinderInfo, ExprArena, ExprId, ExprKind, FVarId};
pub use crate::perf::{
    ArenaStats, DeclHotspot, NamespaceHotspot, PerfReport, StageTimings, TcCounters,
};
pub use crate::syntax::{LevelBank, LevelId, LevelView, NameBank, NameId, NameView, NatLit};
pub use env::{
    ConstantInfo, DeclKind, DeclSigMeta, EnvMark, Environment, KernelError, ParamMeta, QuotKind,
    RecRule, Reducibility, Safety,
};
pub use import::{
    CheckOptions, CheckReport, ImporterSession, LEANKER_MAGIC, check_bytes_auto,
    check_leanker_frame, check_ndjson, check_ndjson_reader, pack_ndjson_to_leanker,
};
pub use olean::{check_olean_bytes, check_olean_paths, check_path_auto};
pub use tc::{ScopedTcSession, TypeChecker, WorkerTcSession};
