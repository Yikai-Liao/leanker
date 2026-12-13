// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! `leanker`: Invisible-bedrock Lean 4 formal verification kernel built on
//! `stria` (64B SIMD `InternTable`/`FlatMap`),
//! `flexser` (zero-staging SIMD NDJSON + 8B-aligned columnar `.leanker` frames),
//! `rayon` (work-stealing parallel runtime), and `tessera-order` (stable radix ordering).

mod audit;
pub mod driver;
pub mod env;
pub mod import;
pub mod induct;
pub mod io;
pub mod lang;
pub mod nbe;
pub mod olean;
pub mod perf;
pub mod solve;
pub mod syntax;
pub mod tc;

pub use audit::ClaimSet;
pub use env::{
    ConstantInfo, DeclKind, DeclSigMeta, EnvMark, Environment, FVarId, KernelError, OpenExprView,
    ParamMeta, QuotKind, RecRule, Reducibility, Safety, TcExprs,
};
pub use import::{
    CheckOptions, CheckReport, ImporterSession, LEANKER_MAGIC, check_bytes_auto,
    check_leanker_frame, check_ndjson, check_ndjson_reader, pack_ndjson_to_leanker,
};
pub use olean::{check_olean_bytes, check_olean_paths, check_path_auto};
pub use perf::{ArenaStats, DeclHotspot, NamespaceHotspot, PerfReport, StageTimings, TcCounters};
pub use syntax::{
    BankSlice, BinderInfo, ExprBank, ExprId, ExprMark, ExprView, LevelBank, LevelId, LevelView,
    NameBank, NameId, NameView, NatLit,
};
pub use tc::{ScopedTcSession, TypeChecker, WorkerTcSession};
