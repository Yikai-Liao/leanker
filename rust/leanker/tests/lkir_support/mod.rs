// SPDX-License-Identifier: BSD-2-Clause

use leanker::lkir::{BinOp::Eq, LkStmt::Return, LkTy::Nat, *};

pub(super) fn bin(op: BinOp, a: LkExpr, b: LkExpr) -> LkExpr {
    LkExpr::BinOp {
        op,
        left: Box::new(a),
        right: Box::new(b),
    }
}
pub(super) fn eq(a: LkExpr, b: LkExpr) -> LkExpr {
    bin(Eq, a, b)
}
pub(super) fn returns(value: LkExpr) -> LkStmt {
    Return {
        exit: ExitId(0),
        value,
        caps: vec![],
    }
}
pub(super) fn function(name: &str, value: LkExpr) -> LkFnDecl {
    LkFnDecl {
        name: name.into(),
        params: vec![],
        ret_ty: Nat,
        requires: vec![],
        ensures: vec![],
        refines: None,
        partial: false,
        expected_sites: Default::default(),
        expected_exits: [ExitId(0)].into(),
        body: LkBody(vec![returns(value)]),
        proofs: vec![],
    }
}
pub(super) fn module(f: LkFnDecl) -> LkModule {
    LkModule { functions: vec![f] }
}
pub(super) fn verify(f: LkFnDecl) -> Result<LkReport, LkReject> {
    verify_lkir_module(&module(f))
}
pub(super) fn derivation(tactic: Tactic) -> Derivation {
    Derivation {
        steps: vec![ProofStep::Tactic {
            tactic,
            dependencies: vec![],
        }],
        conclusion: 0,
    }
}

pub(super) fn add_checked_opaque(env: leanker::Environment, name: &str) -> leanker::Environment {
    let mut importer = leanker::ImporterSession::new();
    importer.env = env;
    let ndjson = format!(
        concat!(
            r#"{{"in":1,"str":{{"pre":0,"str":"{name}"}}}}"#,
            "\n",
            r#"{{"ie":0,"sort":0}}"#,
            "\n",
            r#"{{"ie":1,"bvar":0}}"#,
            "\n",
            r#"{{"ie":2,"forallE":{{"name":0,"type":0,"body":0,"binderInfo":"default"}}}}"#,
            "\n",
            r#"{{"ie":3,"lam":{{"name":0,"type":0,"body":1,"binderInfo":"default"}}}}"#,
            "\n",
            r#"{{"opaque":{{"name":1,"levelParams":[],"type":2,"value":3,"all":[],"isUnsafe":false}}}}"#,
            "\n",
        ),
        name = name,
    );
    importer
        .ingest_ndjson(ndjson.as_bytes(), &Default::default())
        .unwrap();
    let id = leanker::syntax::lookup_policy_name(&importer.env.names, name).unwrap();
    assert!(matches!(
        importer.env.get(id).unwrap().kind,
        leanker::DeclKind::Opaque
    ));
    importer.env
}
