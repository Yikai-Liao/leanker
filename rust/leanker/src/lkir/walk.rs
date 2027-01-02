// SPDX-License-Identifier: BSD-2-Clause

//! Iterative source-order walks shared by elaboration, coverage and v2 encoding.
//! Enter events precede children; binding and branch boundaries mark scope changes.

use super::cap::LkReject;
use super::ir::*;
use crate::syntax::{ExprBank, ExprId, ExprKind, FVarId};
use std::collections::{BTreeSet, HashMap};

// Bound what crosses into recursive kernel and tactic code, not the source
// walk. Shallow sequences of lets can still build very deep CIC terms.
// Memoize height, not just reachability: a shared child can occur deeper
// on a later path. Visit each node and edge once.
pub(super) fn check_term(
    bank: &ExprBank,
    root: ExprId,
    required: &[FVarId],
) -> Result<(), LkReject> {
    const MAX_HEIGHT: usize = 768;
    let mut missing: BTreeSet<_> = required.iter().copied().collect();
    let mut heights = HashMap::new();
    let mut work = vec![(root, false)];
    while let Some((e, ready)) = work.pop() {
        if heights.contains_key(&e) {
            continue;
        }
        let children: &[ExprId] = match bank.kind(e) {
            ExprKind::FVar(id) => {
                missing.remove(&id);
                &[]
            }
            ExprKind::App(a, b) | ExprKind::Lam(_, _, a, b) | ExprKind::Pi(_, _, a, b) => &[a, b],
            ExprKind::Let(_, ty, val, body) => &[ty, val, body],
            ExprKind::Proj(_, _, pair) => &[pair],
            _ => &[],
        };
        if !ready && !children.is_empty() {
            work.push((e, true));
            work.extend(children.iter().map(|&child| (child, false)));
            continue;
        }
        let height = 1 + children.iter().map(|id| heights[id]).max().unwrap_or(0);
        if height > MAX_HEIGHT {
            return Err(LkReject::TypeError);
        }
        heights.insert(e, height);
    }
    if !missing.is_empty() {
        return Err(LkReject::ProofFailed);
    }
    Ok(())
}

pub(super) enum ExprEvent<'a> {
    Enter(&'a LkExpr),
    Bind(VarId),
    Leave(&'a LkExpr),
}

impl LkExpr {
    pub(super) fn walk(&self) -> impl Iterator<Item = ExprEvent<'_>> {
        use ExprEvent::*;
        use LkExpr::*;
        let mut work = vec![Enter(self)];
        std::iter::from_fn(move || {
            let event = work.pop()?;
            if let Enter(e) = event {
                work.push(Leave(e));
                match e {
                    Unary { arg, .. } | Proj { pair: arg, .. } => work.push(Enter(arg)),
                    BinOp { left, right, .. } | Pair(left, right) => {
                        work.extend([Enter(right), Enter(left)])
                    }
                    Let { var, value, body } => {
                        work.extend([Enter(body), Bind(*var), Enter(value)])
                    }
                    If {
                        cond,
                        then_expr,
                        else_expr,
                    } => work.extend([Enter(else_expr), Enter(then_expr), Enter(cond)]),
                    Call { args, .. } => work.extend(args.iter().rev().map(Enter)),
                    Var(_) | Old(_) | Result | BoolLit(_) | NatLit(_) | BvLit { .. } => {}
                }
            }
            Some(event)
        })
    }
}

pub(super) enum Flow<'a> {
    Body(&'a LkBody),
    Stmt(&'a LkStmt),
    Else,
    EndIf,
    EndLoop,
}

impl LkBody {
    pub(super) fn walk(&self) -> impl Iterator<Item = Flow<'_>> {
        use Flow::*;
        let mut work = vec![Body(self)];
        std::iter::from_fn(move || {
            let event = work.pop()?;
            match event {
                Body(body) => work.extend(body.0.iter().rev().map(Stmt)),
                Stmt(LkStmt::If {
                    then_br, else_br, ..
                }) => work.extend([EndIf, Body(else_br), Else, Body(then_br)]),
                Stmt(LkStmt::UnboundedLoop { body, .. }) => work.extend([EndLoop, Body(body)]),
                _ => {}
            }
            Some(event)
        })
    }
}

impl LkTy {
    pub(super) fn preorder(&self) -> impl Iterator<Item = (&LkTy, usize)> {
        let mut work = vec![(self, 0)];
        std::iter::from_fn(move || {
            let (ty, depth) = work.pop()?;
            if let Self::Pair(a, b) = ty {
                work.extend([(b.as_ref(), depth + 1), (a.as_ref(), depth + 1)]);
            }
            Some((ty, depth))
        })
    }
}
