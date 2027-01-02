// SPDX-License-Identifier: BSD-2-Clause

//! Capability flow and control-flow inventory checks.

use std::collections::{BTreeMap, BTreeSet};

use super::ir::{CapId, ExitId, LkBody, LkFnDecl, LkStmt, LkTy, SiteId};

/// Coverage and capability state observed at each exit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GapReceipt {
    /// Exactly the visited operational sites.
    pub covered: BTreeSet<SiteId>,
    /// Unsupported sites prevent a successful receipt.
    pub unsupported: BTreeSet<SiteId>,
    /// Ownership immediately before each return.
    pub live_on_exit: BTreeMap<ExitId, BTreeSet<CapId>>,
}

/// Rejection of a model before or during verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LkReject {
    /// An owner was neither consumed nor returned.
    CapLeak,
    /// A missing or already moved resource was consumed.
    CapUseAfterMove,
    /// Resource tags, slots or branch states disagree.
    CapMismatch,
    /// Unsupported, missing, duplicate or unreachable control flow.
    Gap,
    /// An unbounded computation was used as a total definition.
    NonTotal,
    /// The derivation contains disconnected or invalid edges.
    DeadCut,
    /// A required proof was not certified.
    ProofFailed,
    /// A name, type, scope or declaration is invalid.
    TypeError,
    /// The trusted base violates the assumption policy.
    AxiomPolicy,
    /// The reference or candidate failed independent validation.
    AuditFailed,
}

impl LkTy {
    // Explicit types are trees. Bound their depth before any recursive
    // traversal (payload erasure, parameter masking or signature comparison).
    pub(super) fn check_shape(&self) -> Result<bool, LkReject> {
        let mut work = vec![(self, 0)];
        let mut linear = false;
        while let Some((ty, depth)) = work.pop() {
            match ty {
                Self::Pair(a, b) => {
                    if depth >= 128 {
                        return Err(LkReject::TypeError);
                    }
                    work.push((a, depth + 1));
                    work.push((b, depth + 1));
                }
                Self::Cap(_) => linear = true,
                _ => {}
            }
        }
        Ok(linear)
    }
}

type Caps = BTreeMap<CapId, String>;

fn result_caps(ty: &LkTy, tags: &mut Vec<String>) {
    match ty {
        LkTy::Cap(tag) => tags.push(tag.clone()),
        LkTy::Pair(a, b) => {
            result_caps(a, tags);
            result_caps(b, tags);
        }
        _ => {}
    }
}

fn site(receipt: &mut GapReceipt, id: SiteId) -> Result<(), LkReject> {
    if !receipt.covered.insert(id) {
        return Err(LkReject::Gap);
    }
    Ok(())
}

fn walk(
    body: &LkBody,
    mut live: Option<Caps>,
    decl: &LkFnDecl,
    receipt: &mut GapReceipt,
) -> Result<Option<Caps>, LkReject> {
    for stmt in &body.0 {
        let mut caps = live.take().ok_or(LkReject::Gap)?;
        match stmt {
            LkStmt::Let { site: id, .. } => site(receipt, *id)?,
            LkStmt::AcquireCap {
                site: id,
                cap_tag,
                dst,
            } => {
                site(receipt, *id)?;
                if caps.insert(*dst, cap_tag.clone()).is_some() {
                    return Err(LkReject::CapMismatch);
                }
            }
            LkStmt::TransferCap { site: id, src, dst } => {
                site(receipt, *id)?;
                if src == dst {
                    return Err(LkReject::CapMismatch);
                }
                let tag = caps.remove(src).ok_or(LkReject::CapUseAfterMove)?;
                if caps.insert(*dst, tag).is_some() {
                    return Err(LkReject::CapMismatch);
                }
            }
            LkStmt::ReleaseCap { site: id, src } => {
                site(receipt, *id)?;
                caps.remove(src).ok_or(LkReject::CapUseAfterMove)?;
            }
            LkStmt::Unsupported { site: id, .. } => {
                site(receipt, *id)?;
                receipt.unsupported.insert(*id);
                return Err(LkReject::Gap);
            }
            LkStmt::Return {
                exit,
                caps: returned,
                ..
            } => {
                if receipt
                    .live_on_exit
                    .insert(*exit, caps.keys().copied().collect())
                    .is_some()
                {
                    return Err(LkReject::Gap);
                }
                let mut actual = Vec::new();
                for id in returned {
                    actual.push(caps.remove(id).ok_or(LkReject::CapUseAfterMove)?);
                }
                if !caps.is_empty() {
                    return Err(LkReject::CapLeak);
                }
                let mut expected = Vec::new();
                result_caps(&decl.ret_ty, &mut expected);
                if actual != expected {
                    return Err(LkReject::CapMismatch);
                }
                continue;
            }
            LkStmt::If {
                site: id,
                then_br,
                else_br,
                ..
            } => {
                site(receipt, *id)?;
                let left = walk(then_br, Some(caps.clone()), decl, receipt)?;
                let right = walk(else_br, Some(caps), decl, receipt)?;
                live = match (left, right) {
                    (None, None) => None,
                    (Some(caps), None) | (None, Some(caps)) => Some(caps),
                    (Some(a), Some(b)) if a == b => Some(a),
                    _ => return Err(LkReject::CapMismatch),
                };
                continue;
            }
            LkStmt::BoundedFold { site: id, .. } => site(receipt, *id)?,
            LkStmt::UnboundedLoop { site: id, body, .. } => {
                site(receipt, *id)?;
                if !decl.partial {
                    return Err(LkReject::NonTotal);
                }
                let after = walk(body, Some(caps.clone()), decl, receipt)?;
                if after.as_ref().is_some_and(|after| *after != caps) {
                    return Err(LkReject::CapMismatch);
                }
            }
        }
        live = Some(caps);
    }
    Ok(live)
}

/// Check capability ownership and exact coverage of a function's control flow.
pub fn analyze(decl: &LkFnDecl) -> Result<GapReceipt, LkReject> {
    if decl.proofs.iter().any(|proof| !proof.check_connected()) {
        return Err(LkReject::DeadCut);
    }
    decl.ret_ty.check_shape()?;
    let mut receipt = GapReceipt::default();
    let mut caps = Caps::new();
    let mut params = BTreeSet::new();
    for (var, ty) in &decl.params {
        if !params.insert(var) || (ty.check_shape()? && !matches!(ty, LkTy::Cap(_))) {
            return Err(LkReject::TypeError);
        }
        if let LkTy::Cap(tag) = ty
            && caps.insert(CapId(var.0), tag.clone()).is_some()
        {
            return Err(LkReject::CapMismatch);
        }
    }
    if walk(&decl.body, Some(caps), decl, &mut receipt)?.is_some() {
        return Err(LkReject::Gap);
    }
    let exits: BTreeSet<_> = receipt.live_on_exit.keys().copied().collect();
    if receipt.covered != decl.expected_sites || exits != decl.expected_exits {
        return Err(LkReject::Gap);
    }
    Ok(receipt)
}
