// SPDX-License-Identifier: BSD-2-Clause

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::expr::{ExprId, ExprKind};
use crate::syntax::theory::{DeclKind, Environment, Safety};
use crate::syntax::{NameId, format_name};

/// Transitive axiom and safety properties of an expression.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeclFootprint {
    /// Reachable axiom names, excluding the todo axiom.
    pub axioms: BTreeSet<String>,
    /// Whether a reachable declaration is unsafe or partial.
    pub has_unsafe: bool,
    /// Whether the todo axiom is reachable.
    pub has_todo: bool,
    /// Whether a reachable declaration lacks a required body.
    pub incomplete: bool,
}

/// Collects the unbounded declaration footprint reachable from expression roots.
pub fn collect_expr_footprint(
    env: &Environment,
    roots: &[ExprId],
    extra_bodies: &HashMap<NameId, ExprId>,
    memo: &mut HashMap<NameId, DeclFootprint>,
) -> DeclFootprint {
    fn merge(into: &mut DeclFootprint, other: DeclFootprint) {
        into.axioms.extend(other.axioms);
        into.has_unsafe |= other.has_unsafe;
        into.has_todo |= other.has_todo;
        into.incomplete |= other.incomplete;
    }
    fn expr(
        env: &Environment,
        id: ExprId,
        extra: &HashMap<NameId, ExprId>,
        memo: &mut HashMap<NameId, DeclFootprint>,
        active: &mut HashSet<NameId>,
        out: &mut DeclFootprint,
    ) {
        match env.exprs.kind(id) {
            ExprKind::Const(cid, _) | ExprKind::Proj(cid, _, _) => {
                if let ExprKind::Proj(_, _, structure) = env.exprs.kind(id) {
                    expr(env, structure, extra, memo, active, out);
                }
                if let Some(found) = memo.get(&cid) {
                    merge(out, found.clone());
                    return;
                }
                if !active.insert(cid) {
                    return;
                }
                let mut fp = DeclFootprint::default();
                if let Some(info) = env.get(cid) {
                    let name = format_name(&env.names, info.name);
                    fp.has_unsafe = info.safety != Safety::Safe;
                    fp.has_todo = name == "__lk.todoAx";
                    if matches!(info.kind, DeclKind::Axiom) && !fp.has_todo {
                        fp.axioms.insert(name);
                    }
                    expr(env, info.ty, extra, memo, active, &mut fp);
                    match &info.kind {
                        DeclKind::Def { value: Some(v), .. } => {
                            expr(env, *v, extra, memo, active, &mut fp)
                        }
                        DeclKind::Recursor { rules, .. } => {
                            for rule in rules {
                                expr(env, rule.rhs, extra, memo, active, &mut fp);
                            }
                        }
                        _ => {}
                    }
                    if let Some(body) = extra.get(&cid) {
                        expr(env, *body, extra, memo, active, &mut fp);
                    } else if matches!(
                        info.kind,
                        DeclKind::Theorem | DeclKind::Opaque | DeclKind::Def { value: None, .. }
                    ) {
                        fp.incomplete = true;
                    }
                } else {
                    fp.incomplete = true;
                }
                active.remove(&cid);
                memo.insert(cid, fp.clone());
                merge(out, fp);
            }
            ExprKind::App(a, b) => {
                expr(env, a, extra, memo, active, out);
                expr(env, b, extra, memo, active, out);
            }
            ExprKind::Lam(_, _, a, b) | ExprKind::Pi(_, _, a, b) => {
                expr(env, a, extra, memo, active, out);
                expr(env, b, extra, memo, active, out);
            }
            ExprKind::Let(_, a, b, c) => {
                expr(env, a, extra, memo, active, out);
                expr(env, b, extra, memo, active, out);
                expr(env, c, extra, memo, active, out);
            }
            _ => {}
        }
    }
    let mut out = DeclFootprint::default();
    let mut active = HashSet::new();
    for &root in roots {
        expr(env, root, extra_bodies, memo, &mut active, &mut out);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::theory::{ConstantInfo, DeclKind};
    use crate::syntax::{LEVEL_ZERO, intern_dotted_name};

    #[test]
    fn footprint_reaches_axiom_beyond_29_bit_mask() {
        let mut env = Environment::new();
        let prop = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
        let mut axiom_ids = Vec::new();
        for i in 0..35 {
            let name = format!("Ax{i}");
            let id = intern_dotted_name(&mut env.names, &name);
            env.insert(ConstantInfo {
                name: id,
                level_params: Vec::new(),
                ty: prop,
                safety: Safety::Safe,
                order_id: i,
                kind: DeclKind::Axiom,
            })
            .expect("admit axiom");
            axiom_ids.push(id);
        }
        let proof = env.exprs.mk_const(&env.levels, axiom_ids[32], &[]);
        let mut memo = HashMap::new();
        let footprint = collect_expr_footprint(&env, &[proof], &HashMap::new(), &mut memo);
        assert_eq!(footprint.axioms.into_iter().collect::<Vec<_>>(), ["Ax32"]);
        assert!(!footprint.has_unsafe);
        assert!(!footprint.has_todo);
    }
}
