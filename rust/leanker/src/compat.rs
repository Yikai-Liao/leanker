// SPDX-License-Identifier: BSD-2-Clause
//! Retained engine APIs from the 0.1 facade.

/// Compatibility exports for hash-consed expression syntax.
pub mod expr {
    pub use crate::syntax::expr::{BankSlice, BinderInfo, ExprBank, ExprId, ExprKind, FVarId};
    /// Compatibility alias for [`crate::syntax::expr::ExprBank`].
    pub type ExprArena = crate::syntax::expr::ExprBank;
}
/// Compatibility exports for environment metadata and checker sessions.
pub mod env {
    pub use crate::check::session::*;

    pub use crate::syntax::theory::*;
}
/// Compatibility exports for inductive and quotient declaration admission.
pub mod induct {
    pub use crate::check::induct::{
        DeferredInductive, RawCtor, RawIndType, RawRec, check_and_add_inductive,
        check_and_add_quot, declare_inductive, has_dup_names, try_admit_inductive_deferred,
        verify_inductive_deferred,
    };
}
/// Compatibility exports for NDJSON and framed environment import.
pub mod import {
    pub use crate::io::import::*;
}
/// Compatibility exports for Lean object file import and checked export.
pub mod olean {
    pub use crate::io::olean::*;
}
/// Compatibility exports for type checking and persistent sessions.
pub mod tc {
    pub use crate::check::checker::*;
    pub use crate::check::session::{ScopedTcSession, WorkerTcSession};
}

pub use crate::audit::{ClaimSet, add_decl_checked, add_theorem_checked};
pub use crate::perf::{
    ArenaStats, DeclHotspot, NamespaceHotspot, PerfReport, StageTimings, TcCounters,
};
pub use crate::syntax::{LevelBank, LevelId, LevelView, NameBank, NameId, NameView, NatLit};
pub use env::{
    ConstantInfo, DeclKind, EnvMark, Environment, KernelError, QuotKind, RecRule, Reducibility,
    Safety,
};
pub use expr::{BankSlice, BinderInfo, ExprArena, ExprBank, ExprId, ExprKind, FVarId};
pub use import::{
    CheckOptions, CheckReport, ImporterSession, LEANKER_MAGIC, check_bytes_auto,
    check_leanker_frame, check_ndjson, check_ndjson_reader, pack_ndjson_to_leanker,
};
pub use olean::{
    CheckedModule, ModuleSyntax, OleanEmitOptions, check_olean_bytes, check_olean_paths,
    check_path_auto, emit_olean_module, write_olean_path,
};
pub use tc::{ScopedTcSession, TypeChecker, WorkerTcSession};
