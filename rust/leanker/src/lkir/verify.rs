// SPDX-License-Identifier: BSD-2-Clause

//! Reference signatures, certifying proof replay and interface identity.

use super::cap::{GapReceipt, LkReject, analyze};
use super::ir::*;
use super::lower::{Check, Model};
use super::obligation;
use super::walk::{ExprEvent, Flow};
use crate::audit::ClaimSet;
use crate::syntax::lookup_policy_name;
use crate::{CheckOptions, DeclKind, Environment, NameId, Safety};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// SHA-256 identity of a versioned LkIR representation, not a proof of provenance.
pub type LkDigest = [u8; 32];

/// Checked inventories and the admitted environment. Partial functions have receipts
/// only: they never supply a total definition or a theorem.
#[derive(Debug)]
pub struct LkReport {
    /// Verified control-flow inventories by function name.
    pub receipts: BTreeMap<String, GapReceipt>,
    /// Identity without proof scripts.
    pub claim_digest: LkDigest,
    /// Identity including proof scripts.
    pub iface_digest: LkDigest,
    /// Checked candidate containing the admitted definitions and theorems.
    pub env: Environment,
    /// Checked theorem identifiers in declaration and obligation order.
    pub theorems: Vec<NameId>,
}

/// Verify against the zero-axiom core prelude.
pub fn verify_lkir_module(module: &LkModule) -> Check<LkReport> {
    let base = crate::io::prelude::build_core_prelude().map_err(|_| LkReject::AuditFailed)?;
    verify_lkir_module_with_base(base, &[], module)
}

/// The caller supplies a trusted, previously checked prelude. The whitelist
/// authorizes its assumptions, never arbitrary axioms introduced by the model.
pub fn verify_lkir_module_with_base(
    base_env: Environment,
    allowed_axioms: &[String],
    module: &LkModule,
) -> Check<LkReport> {
    // Model walks use heap stacks. Give the downstream checker and certifying
    // procedures their normal worker stack even on small-stack callers.
    crate::check::session::run_on_extended_stack(move |_| verify(base_env, allowed_axioms, module))
        .map_err(|_| LkReject::AuditFailed)?
}

fn verify(
    mut base_env: Environment,
    allowed_axioms: &[String],
    module: &LkModule,
) -> Check<LkReport> {
    let policy = CheckOptions {
        allowed_axioms: Some(allowed_axioms.to_vec()),
        ..Default::default()
    };
    if allowed_axioms.iter().any(|s| s == "sorryAx")
        || lookup_policy_name(&base_env.names, "sorryAx").is_some_and(|n| base_env.get(n).is_some())
    {
        return Err(LkReject::AxiomPolicy);
    }
    policy
        .validate_policy(&base_env)
        .map_err(|_| LkReject::AxiomPolicy)?;
    // ClaimSet requires at least one goal; partial-only modules still
    // require the same safe, transparent base as theorem-bearing modules.
    if base_env.declarations().any(|d| {
        d.safety != Safety::Safe
            || matches!(d.kind, DeclKind::Opaque | DeclKind::Def { value: None, .. })
    }) {
        return Err(LkReject::AuditFailed);
    }
    let mut receipts = BTreeMap::new();
    for f in &module.functions {
        if f.name.is_empty()
            || f.name
                .chars()
                .any(|c| c == '.' || c.is_whitespace() || c.is_control())
            || receipts.insert(f.name.clone(), analyze(f)?).is_some()
        {
            return Err(LkReject::TypeError);
        }
    }
    if receipts.is_empty() {
        return Err(LkReject::Gap);
    }
    // Take ownership of an imported base, not its previous worker state
    // or an outstanding checkpoint. Establish common arithmetic once.
    base_env.commit_checkpoint();
    base_env.invalidate_tc_cache();
    base_env.ensure_expr_intern_ready();
    let install = module.functions.iter().any(|f| !f.partial);
    Model::new(&mut base_env).arithmetic(install)?;
    if install {
        super::prelude::ring_lemmas(&mut base_env)?;
    }
    base_env.seal_shared();
    let mut reference = base_env.clone();
    let goals = obligation::reference(&mut reference, module)?;
    // Only immutable syntax crosses over. In particular the candidate starts
    // without any of the reference's definitions or proposition signatures.
    reference.ensure_expr_intern_ready();
    let mut candidate = base_env;
    candidate.invalidate_tc_cache();
    candidate.commit_checkpoint();
    candidate.names = reference.names.clone();
    candidate.levels = reference.levels.clone();
    candidate.exprs = reference.exprs.fork();
    let theorems = obligation::candidate(&mut candidate, module)?;
    policy
        .validate_policy(&candidate)
        .map_err(|_| LkReject::AxiomPolicy)?;
    if !goals.is_empty() {
        let claim_set = ClaimSet::from_checked_env(reference, goals, policy)
            .map_err(|_| LkReject::AuditFailed)?;
        claim_set
            .verify_env(&candidate)
            .map_err(|_| LkReject::AuditFailed)?;
    }
    candidate.seal_shared();
    Ok(LkReport {
        receipts,
        claim_digest: claim_digest(module),
        iface_digest: iface_digest(module),
        env: candidate,
        theorems,
    })
}

/// Hash the ordered model and contracts, excluding proof search.
pub fn claim_digest(module: &LkModule) -> LkDigest {
    Encoder::digest(module, false)
}

/// Hash the ordered model including the supplied proof scripts.
pub fn iface_digest(module: &LkModule) -> LkDigest {
    Encoder::digest(module, true)
}

// Version 2: one-byte variant tags and flags; unsigned big-endian u64
// lengths, IDs and indices. Literals use two words, high word first.
struct Encoder(Sha256);
impl Encoder {
    fn digest(module: &LkModule, proofs: bool) -> LkDigest {
        let mut enc = Self(Sha256::new());
        enc.0.update(if proofs {
            b"LkIR.iface.v2\0"
        } else {
            b"LkIR.claim.v2\0"
        });
        enc.word(module.functions.len() as u64);
        for f in &module.functions {
            enc.function(f, proofs);
        }
        enc.0.finalize().into()
    }
    fn word(&mut self, n: u64) {
        self.0.update(n.to_be_bytes());
    }
    fn tag(&mut self, t: u8) {
        self.0.update([t]);
    }
    fn string(&mut self, s: &str) {
        self.word(s.len() as u64);
        self.0.update(s.as_bytes());
    }
    fn function(&mut self, f: &LkFnDecl, proofs: bool) {
        let LkFnDecl {
            name,
            params,
            ret_ty,
            requires,
            ensures,
            refines,
            partial,
            expected_sites,
            expected_exits,
            body,
            proofs: scripts,
        } = f;
        self.string(name);
        self.word(params.len() as u64);
        for (v, t) in params {
            self.word(v.0.into());
            self.ty(t);
        }
        self.ty(ret_ty);
        self.exprs(requires);
        self.exprs(ensures);
        self.tag(refines.is_some().into());
        if let Some(name) = refines {
            self.string(name);
        }
        self.tag((*partial).into());
        self.word(expected_sites.len() as u64);
        for site in expected_sites {
            self.word(site.0.into());
        }
        self.word(expected_exits.len() as u64);
        for exit in expected_exits {
            self.word(exit.0.into());
        }
        self.body(body);
        if proofs {
            self.word(scripts.len() as u64);
            for d in scripts {
                self.derivation(d);
            }
        }
    }
    fn ty(&mut self, t: &LkTy) {
        for (t, _) in t.preorder() {
            match t {
                LkTy::Prop => self.tag(0),
                LkTy::Bool => self.tag(1),
                LkTy::Nat => self.tag(2),
                LkTy::BitVec(w) => {
                    self.tag(3);
                    self.word((*w).into());
                }
                LkTy::Pair(..) => self.tag(4),
                LkTy::Cap(s) => {
                    self.tag(5);
                    self.string(s);
                }
            }
        }
    }
    fn exprs(&mut self, es: &[LkExpr]) {
        self.word(es.len() as u64);
        for e in es {
            self.expr(e);
        }
    }
    fn expr(&mut self, e: &LkExpr) {
        use LkExpr::*;
        for event in e.walk() {
            let e = match event {
                ExprEvent::Enter(e) => e,
                // v2 places the projection selector after the operand.
                ExprEvent::Leave(Proj { second, .. }) => {
                    self.tag((*second).into());
                    continue;
                }
                _ => continue,
            };
            match e {
                Var(v) => {
                    self.tag(0);
                    self.word(v.0.into());
                }
                Old(v) => {
                    self.tag(1);
                    self.word(v.0.into());
                }
                Result => self.tag(2),
                BoolLit(b) => {
                    self.tag(3);
                    self.tag((*b).into());
                }
                NatLit(n) => {
                    self.tag(4);
                    self.0.update(n.to_be_bytes());
                }
                BvLit { width, val } => {
                    self.tag(5);
                    self.word((*width).into());
                    self.0.update(val.to_be_bytes());
                }
                Unary {
                    op: UnaryOp::Not, ..
                } => {
                    self.tag(6);
                    self.tag(0);
                }
                BinOp { op, .. } => {
                    self.tag(7);
                    self.tag(binary_tag(*op));
                }
                Let { var, .. } => {
                    self.tag(8);
                    self.word(var.0.into());
                }
                If { .. } => self.tag(9),
                Pair(..) => self.tag(10),
                Proj { .. } => self.tag(11),
                Call { function, args } => {
                    self.tag(12);
                    self.string(function);
                    self.word(args.len() as u64);
                }
            }
        }
    }
    fn site(&mut self, tag: u8, site: SiteId) {
        self.tag(tag);
        self.word(site.0.into());
    }
    fn body(&mut self, body: &LkBody) {
        use LkStmt::*;
        for event in body.walk() {
            let stmt = match event {
                Flow::Body(body) => {
                    self.word(body.0.len() as u64);
                    continue;
                }
                Flow::Stmt(stmt) => stmt,
                _ => continue,
            };
            match stmt {
                Let {
                    site,
                    dst,
                    ty,
                    value,
                } => {
                    self.site(0, *site);
                    self.word(dst.0.into());
                    self.ty(ty);
                    self.expr(value);
                }
                AcquireCap { site, cap_tag, dst } => {
                    self.site(1, *site);
                    self.string(cap_tag);
                    self.word(dst.0.into());
                }
                TransferCap { site, src, dst } => {
                    self.site(2, *site);
                    self.word(src.0.into());
                    self.word(dst.0.into());
                }
                ReleaseCap { site, src } => {
                    self.site(3, *site);
                    self.word(src.0.into());
                }
                Unsupported { site, reason } => {
                    self.site(4, *site);
                    self.string(reason);
                }
                Return { exit, value, caps } => {
                    self.tag(5);
                    self.word(exit.0.into());
                    self.expr(value);
                    self.word(caps.len() as u64);
                    for cap in caps {
                        self.word(cap.0.into());
                    }
                }
                If { site, cond, .. } => {
                    self.site(6, *site);
                    self.expr(cond);
                }
                BoundedFold {
                    site,
                    dst,
                    state_ty,
                    init,
                    steps,
                    acc_var,
                    idx_var,
                    step_body,
                } => {
                    self.site(7, *site);
                    self.word(dst.0.into());
                    self.ty(state_ty);
                    self.expr(init);
                    self.expr(steps);
                    self.word(acc_var.0.into());
                    self.word(idx_var.0.into());
                    self.expr(step_body);
                }
                UnboundedLoop { site, cond, .. } => {
                    self.site(8, *site);
                    self.expr(cond);
                }
            }
        }
    }
    fn derivation(&mut self, d: &Derivation) {
        self.word(d.steps.len() as u64);
        for step in &d.steps {
            let (tactic, deps) = match step {
                ProofStep::Have {
                    proposition,
                    tactic,
                    dependencies,
                } => {
                    self.tag(0);
                    self.expr(proposition);
                    (tactic, dependencies)
                }
                ProofStep::Tactic {
                    tactic,
                    dependencies,
                } => {
                    self.tag(1);
                    (tactic, dependencies)
                }
            };
            self.tag(match tactic {
                Tactic::Refl => 0,
                Tactic::Decide => 1,
                Tactic::Omega => 2,
                Tactic::Simp => 3,
                Tactic::Ring => 4,
                Tactic::Linarith => 5,
                Tactic::Assumption => 6,
            });
            self.word(deps.len() as u64);
            for &index in deps {
                self.word(index as u64);
            }
        }
        self.word(d.conclusion as u64);
    }
}
fn binary_tag(op: BinOp) -> u8 {
    use BinOp::*;
    match op {
        Add => 0,
        Sub => 1,
        Mul => 2,
        Mod => 3,
        BvAdd => 4,
        BvSub => 5,
        BvXor => 6,
        BvAnd => 7,
        BvOr => 8,
        BvShl => 9,
        BvShr => 10,
        Eq => 11,
        Lt => 12,
        Le => 13,
        And => 14,
        Or => 15,
        Implies => 16,
        Beq => 17,
        Blt => 18,
        Ble => 19,
    }
}
