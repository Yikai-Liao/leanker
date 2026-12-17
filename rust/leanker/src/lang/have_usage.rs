// SPDX-License-Identifier: BSD-2-Clause

use crate::expr::{ExprArena, ExprId, ExprKind};

pub(super) fn expr_uses_bvar(exprs: &ExprArena, root: ExprId, target_bvar: u32) -> bool {
    fn walk(exprs: &ExprArena, id: ExprId, target: u32, depth: u32) -> bool {
        match exprs.kind(id) {
            ExprKind::BVar(i) => i == target + depth,
            ExprKind::App(f, a) => walk(exprs, f, target, depth) || walk(exprs, a, target, depth),
            ExprKind::Proj(_, _, s) => walk(exprs, s, target, depth),
            ExprKind::Lam(_, _, ty, b) | ExprKind::Pi(_, _, ty, b) => {
                walk(exprs, ty, target, depth) || walk(exprs, b, target, depth + 1)
            }
            ExprKind::Let(_, ty, val, b) => {
                walk(exprs, ty, target, depth)
                    || walk(exprs, val, target, depth)
                    || walk(exprs, b, target, depth + 1)
            }
            _ => false,
        }
    }
    walk(exprs, root, target_bvar, 0)
}
