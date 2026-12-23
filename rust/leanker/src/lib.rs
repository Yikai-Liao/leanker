// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! `leanker`: Invisible-bedrock Lean 4 formal verification kernel built on
//! `stria` (64B SIMD `InternTable`/`FlatMap`),
//! `flexser` (zero-staging SIMD NDJSON + 8B-aligned columnar `.leanker` frames),
//! `rayon` (work-stealing parallel runtime), and `tessera-order` (stable radix ordering).

mod audit;
pub mod check;
pub mod driver;
/// Compatibility exports for environment metadata and checker sessions.
pub mod env {
    pub use crate::check::session::*;

    pub use crate::syntax::theory::*;
}
pub mod expr;
/// Compatibility exports for NDJSON and framed environment import.
pub mod import {
    pub use crate::io::import::*;
}
pub mod induct;
pub mod io;
pub mod lang;
pub mod nbe;
/// Compatibility exports for Lean object file import.
pub mod olean {
    pub use crate::io::olean::*;
}
pub mod perf;
pub mod polyglot;
pub mod solve;
pub mod syntax;
/// Compatibility exports for type checking and persistent sessions.
pub mod tc {
    pub use crate::check::checker::*;
    pub use crate::check::session::{ScopedTcSession, WorkerTcSession};
}

pub use audit::{ClaimSet, add_decl_checked, add_theorem_checked};
pub use env::{
    ConstantInfo, DeclKind, DeclSigMeta, EnvMark, Environment, KernelError, ParamMeta, QuotKind,
    RecRule, Reducibility, Safety,
};
pub use expr::{BankSlice, BinderInfo, ExprArena, ExprId, ExprKind, FVarId};
pub use import::{
    CheckOptions, CheckReport, ImporterSession, LEANKER_MAGIC, check_bytes_auto,
    check_leanker_frame, check_ndjson, check_ndjson_reader, pack_ndjson_to_leanker,
};
pub use olean::{check_olean_bytes, check_olean_paths, check_path_auto};
pub use perf::{ArenaStats, DeclHotspot, NamespaceHotspot, PerfReport, StageTimings, TcCounters};
pub use syntax::{LevelBank, LevelId, LevelView, NameBank, NameId, NameView, NatLit};
pub use tc::{ScopedTcSession, TypeChecker, WorkerTcSession};
