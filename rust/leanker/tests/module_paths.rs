// SPDX-License-Identifier: BSD-2-Clause

//! Public compatibility paths must resolve to the canonical modular implementations.

use leanker::induct::{RawCtor, RawIndType};
use leanker::{
    CheckOptions, Environment, ExprId, KernelError, NameId, ScopedTcSession, TypeChecker,
};

#[test]
fn environment_and_checker_paths_share_types() {
    let _: Option<leanker::expr::ExprArena> = None::<leanker::syntax::expr::ExprBank>;
    let _: Option<leanker::ExprArena> = None::<leanker::syntax::ExprBank>;
    let _: Option<leanker::induct::RawIndType> = None::<leanker::check::induct::RawIndType>;
    let _: Option<leanker::induct::DeferredInductive> =
        None::<leanker::check::induct::DeferredInductive>;
    type DeclareInductive =
        fn(&mut Environment, Vec<RawIndType>, Vec<RawCtor>) -> Result<(), KernelError>;
    type CheckAndAddQuot =
        fn(&mut Environment, NameId, Vec<NameId>, ExprId, &str) -> Result<(), KernelError>;
    let _: [DeclareInductive; 2] = [
        leanker::induct::declare_inductive,
        leanker::check::induct::declare_inductive,
    ];
    let _: [CheckAndAddQuot; 2] = [
        leanker::induct::check_and_add_quot,
        leanker::check::induct::check_and_add_quot,
    ];
    let env = Environment::new();
    let canonical: &leanker::syntax::theory::Environment = &env;
    let compatibility: &leanker::env::Environment = canonical;
    let mut checker: leanker::tc::TypeChecker<'_> = TypeChecker::new(compatibility);
    let _: &mut leanker::check::checker::TypeChecker<'_> = &mut checker;
    let scoped: leanker::tc::ScopedTcSession<'_> = ScopedTcSession::new(&env);
    let _: leanker::check::session::ScopedTcSession<'_> = scoped;
    let worker = leanker::WorkerTcSession::new(&env);
    let _: leanker::env::WorkerTcSession = worker;
    let _: Option<leanker::env::ConstantInfo> = None::<leanker::ConstantInfo>;
    let _: Option<leanker::env::DeclKind> = None::<leanker::DeclKind>;
    let _: Option<leanker::env::EnvMark> = None::<leanker::EnvMark>;
    let _: Option<leanker::env::QuotKind> = None::<leanker::QuotKind>;
    let _: Option<leanker::env::RecRule> = None::<leanker::RecRule>;
    let _: Option<leanker::env::Reducibility> = None::<leanker::Reducibility>;
    let _: Option<leanker::env::Safety> = None::<leanker::Safety>;
    let _: Option<leanker::io::import::ImporterSession> = None::<leanker::ImporterSession>;
    let _: Option<leanker::import::CheckReport> = None::<leanker::CheckReport>;
    let _: Option<leanker::ClaimSet> = None;
    let _: fn(&[u8], &CheckOptions) -> Result<leanker::CheckReport, KernelError> =
        leanker::olean::check_olean_bytes;
    let _: Option<leanker::CheckedModule> = None::<leanker::io::olean::CheckedModule>;
    let _: Option<leanker::OleanEmitOptions> = None::<leanker::olean::OleanEmitOptions>;
    let _ = [
        leanker::emit_olean_module,
        leanker::olean::emit_olean_module,
        leanker::io::olean::emit_olean_module,
    ];
    let _ = [
        leanker::write_olean_path,
        leanker::olean::write_olean_path,
        leanker::io::olean::write_olean_path,
    ];
    let _ = leanker::add_theorem_checked;
    let _ = leanker::add_decl_checked;
}

#[test]
fn compatibility_and_canonical_frame_readers_reject_truncation() {
    let options = CheckOptions::default();
    assert_eq!(leanker::LEANKER_MAGIC, leanker::io::import::LEANKER_MAGIC);
    for check in [
        leanker::check_leanker_frame,
        leanker::import::check_leanker_frame,
        leanker::io::import::check_leanker_frame,
    ] {
        assert!(check(b"LNKR", &options).is_err());
    }
}
