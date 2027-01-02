// SPDX-License-Identifier: BSD-2-Clause

//! Capability flow and control-flow inventory checks.

use std::collections::{BTreeMap, BTreeSet, HashMap};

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
    pub(super) fn check_shape(&self) -> Result<bool, LkReject> {
        let mut linear = false;
        for (ty, depth) in self.preorder() {
            if depth > 128 {
                return Err(LkReject::TypeError);
            }
            linear |= matches!(ty, Self::Cap(_));
        }
        Ok(linear)
    }
}

// Deltas contain only slots whose final owner differs from branch entry.
// None is an absent slot; an absent delta means the path returned.
// Live owners, pending deltas and undo records use O(owners + changes)
// space across all active scopes. No branch copies unchanged owners.
type Delta<'a> = BTreeMap<CapId, Option<&'a str>>;

#[derive(Default)]
struct Owners<'a> {
    live: BTreeMap<CapId, &'a str>,
    undo: Vec<(CapId, Option<&'a str>)>,
}

impl<'a> Owners<'a> {
    fn replace(&mut self, id: CapId, tag: Option<&'a str>) -> Option<&'a str> {
        match tag {
            Some(tag) => self.live.insert(id, tag),
            None => self.live.remove(&id),
        }
    }

    fn acquire(&mut self, id: CapId, tag: &'a str) -> Result<(), LkReject> {
        if self.live.insert(id, tag).is_some() {
            return Err(LkReject::CapMismatch);
        }
        self.undo.push((id, None));
        Ok(())
    }

    fn take(&mut self, id: CapId) -> Result<&'a str, LkReject> {
        let tag = self.live.remove(&id).ok_or(LkReject::CapUseAfterMove)?;
        self.undo.push((id, Some(tag)));
        Ok(tag)
    }

    // Rewind both arms to the same entry. The first pop for each slot
    // observes its final value. Drop net-zero changes before the outer join
    // so nested acquire/release pairs don't accumulate at every level.
    fn finish(&mut self, mark: usize, reachable: bool) -> Option<Delta<'a>> {
        let mut delta = Delta::new();
        while self.undo.len() > mark {
            let (id, old) = self.undo.pop().unwrap();
            let end = self.replace(id, old);
            if reachable {
                delta.entry(id).or_insert(end);
            }
        }
        delta.retain(|id, end| self.live.get(id).copied() != *end);
        reachable.then_some(delta)
    }

    fn apply(&mut self, changes: Delta<'a>) {
        for (id, end) in changes {
            let old = self.replace(id, end);
            self.undo.push((id, old));
        }
    }

    fn join_live(
        &mut self,
        mark: usize,
        other: Option<Delta<'a>>,
        reachable: bool,
    ) -> Result<bool, LkReject> {
        match (other, reachable) {
            // First arm returned; leave the surviving arm live on the parent undo stack in O(1).
            (None, true) => Ok(true),
            (None, false) => {
                let _ = self.finish(mark, false);
                Ok(false)
            }
            (Some(delta), false) => {
                let _ = self.finish(mark, false);
                self.apply(delta);
                Ok(true)
            }
            (Some(a), true) => {
                let b = self.finish(mark, true).unwrap();
                if a != b {
                    return Err(LkReject::CapMismatch);
                }
                self.apply(a);
                Ok(true)
            }
        }
    }
}

fn site(receipt: &mut GapReceipt, id: SiteId) -> Result<(), LkReject> {
    if !receipt.covered.insert(id) {
        return Err(LkReject::Gap);
    }
    Ok(())
}

// Iterative subtree statement counts so If analyzes the lighter arm first.
// Combined with O(1) pass-through when the lighter arm returns, surviving
// ownership changes avoid quadratic D*K rewinds on else-, then-, or zigzag chains.
fn body_weights(root: &LkBody) -> HashMap<usize, usize> {
    let mut weights: HashMap<usize, usize> = HashMap::new();
    let mut work: Vec<(&LkBody, bool)> = vec![(root, false)];
    while let Some((body, ready)) = work.pop() {
        let key = std::ptr::from_ref(body) as usize;
        if weights.contains_key(&key) {
            continue;
        }
        if !ready {
            work.push((body, true));
            for stmt in &body.0 {
                match stmt {
                    LkStmt::If {
                        then_br, else_br, ..
                    } => {
                        work.push((else_br, false));
                        work.push((then_br, false));
                    }
                    LkStmt::UnboundedLoop { body: inner, .. } => work.push((inner, false)),
                    _ => {}
                }
            }
        } else {
            let mut total = body.0.len();
            for stmt in &body.0 {
                match stmt {
                    LkStmt::If {
                        then_br, else_br, ..
                    } => {
                        total += weights[&(std::ptr::from_ref(then_br) as usize)];
                        total += weights[&(std::ptr::from_ref(else_br) as usize)];
                    }
                    LkStmt::UnboundedLoop { body: inner, .. } => {
                        total += weights[&(std::ptr::from_ref(inner) as usize)];
                    }
                    _ => {}
                }
            }
            weights.insert(key, total);
        }
    }
    weights
}

enum Step<'a> {
    Body(&'a LkBody),
    Stmt(&'a LkStmt),
    Else,
    EndIf,
    EndLoop,
}

fn walk<'a>(
    mut caps: Owners<'a>,
    decl: &'a LkFnDecl,
    receipt: &mut GapReceipt,
) -> Result<(), LkReject> {
    use Step::*;
    let weights = body_weights(&decl.body);
    let mut work = vec![Body(&decl.body)];
    let mut reachable = true;
    let mut saved: Vec<(usize, Option<Delta<'a>>)> = Vec::new();
    let expected: Vec<_> = decl
        .ret_ty
        .preorder()
        .filter_map(|(ty, _)| match ty {
            LkTy::Cap(tag) => Some(tag.as_str()),
            _ => None,
        })
        .collect();
    while let Some(event) = work.pop() {
        let stmt = match event {
            Body(body) => {
                work.extend(body.0.iter().rev().map(Stmt));
                continue;
            }
            Else => {
                let (mark, first_exit) = saved.last_mut().unwrap();
                *first_exit = caps.finish(*mark, reachable);
                reachable = true;
                continue;
            }
            EndIf => {
                let (mark, other) = saved.pop().unwrap();
                reachable = caps.join_live(mark, other, reachable)?;
                continue;
            }
            EndLoop => {
                // The zero-iteration path of a loop preserves entry ownership.
                let (mark, _) = saved.pop().unwrap();
                if let Some(delta) = caps.finish(mark, reachable)
                    && !delta.is_empty()
                {
                    return Err(LkReject::CapMismatch);
                }
                reachable = true;
                continue;
            }
            Stmt(stmt) if reachable => stmt,
            Stmt(_) => return Err(LkReject::Gap),
        };
        match stmt {
            LkStmt::Let { site: id, .. } => site(receipt, *id)?,
            LkStmt::AcquireCap {
                site: id,
                cap_tag,
                dst,
            } => {
                site(receipt, *id)?;
                caps.acquire(*dst, cap_tag)?;
            }
            LkStmt::TransferCap { site: id, src, dst } => {
                site(receipt, *id)?;
                if src == dst {
                    return Err(LkReject::CapMismatch);
                }
                let tag = caps.take(*src)?;
                caps.acquire(*dst, tag)?;
            }
            LkStmt::ReleaseCap { site: id, src } => {
                site(receipt, *id)?;
                caps.take(*src)?;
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
                    .insert(*exit, caps.live.keys().copied().collect())
                    .is_some()
                {
                    return Err(LkReject::Gap);
                }
                let mut actual = Vec::new();
                for id in returned {
                    actual.push(caps.take(*id)?);
                }
                if !caps.live.is_empty() {
                    return Err(LkReject::CapLeak);
                }
                if actual != expected {
                    return Err(LkReject::CapMismatch);
                }
                reachable = false;
            }
            LkStmt::If {
                site: id,
                then_br,
                else_br,
                ..
            } => {
                site(receipt, *id)?;
                saved.push((caps.undo.len(), None));
                let wt = weights[&(std::ptr::from_ref(then_br) as usize)];
                let we = weights[&(std::ptr::from_ref(else_br) as usize)];
                let (first, second) = if wt <= we {
                    (then_br, else_br)
                } else {
                    (else_br, then_br)
                };
                work.extend([EndIf, Body(second), Else, Body(first)]);
            }
            LkStmt::BoundedFold { site: id, .. } => site(receipt, *id)?,
            LkStmt::UnboundedLoop { site: id, body, .. } => {
                site(receipt, *id)?;
                if !decl.partial {
                    return Err(LkReject::NonTotal);
                }
                saved.push((caps.undo.len(), None));
                work.extend([EndLoop, Body(body)]);
            }
        }
    }
    if reachable {
        return Err(LkReject::Gap);
    }
    Ok(())
}

/// Check capability ownership and exact coverage of a function's control flow.
pub fn analyze(decl: &LkFnDecl) -> Result<GapReceipt, LkReject> {
    if decl.proofs.iter().any(|proof| !proof.check_connected()) {
        return Err(LkReject::DeadCut);
    }
    decl.ret_ty.check_shape()?;
    let mut receipt = GapReceipt::default();
    let mut caps = Owners::default();
    let mut params = BTreeSet::new();
    for (var, ty) in &decl.params {
        if !params.insert(var) || (ty.check_shape()? && !matches!(ty, LkTy::Cap(_))) {
            return Err(LkReject::TypeError);
        }
        if let LkTy::Cap(tag) = ty {
            caps.acquire(CapId(var.0), tag)?;
        }
    }
    walk(caps, decl, &mut receipt)?;
    let exits: BTreeSet<_> = receipt.live_on_exit.keys().copied().collect();
    if receipt.covered != decl.expected_sites || exits != decl.expected_exits {
        return Err(LkReject::Gap);
    }
    Ok(receipt)
}
