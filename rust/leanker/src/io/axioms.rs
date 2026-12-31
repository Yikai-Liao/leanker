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
/// Each expression and constant is visited at most once, in this environment only.
pub fn collect_expr_footprint(
    env: &Environment,
    roots: &[ExprId],
    extra_bodies: &HashMap<NameId, ExprId>,
) -> DeclFootprint {
    collect(env, roots, extra_bodies, &mut HashSet::new())
}

fn collect(
    env: &Environment,
    roots: &[ExprId],
    extra_bodies: &HashMap<NameId, ExprId>,
    seen: &mut HashSet<ExprId>,
) -> DeclFootprint {
    // Accumulate one union, not per-node partial results: recursive declaration
    // edges neither recurse forever nor require publishing an unfinished result.
    let mut out = DeclFootprint::default();
    let mut constants = HashSet::new();
    let mut pending = roots.to_vec();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        if id as usize >= env.exprs.len() {
            out.incomplete = true;
            continue;
        }
        match env.exprs.kind(id) {
            ExprKind::Const(cid, _) | ExprKind::Proj(cid, _, _) => {
                if let ExprKind::Proj(_, _, structure) = env.exprs.kind(id) {
                    pending.push(structure);
                }
                if !constants.insert(cid) {
                    continue;
                }
                let Some(info) = env.get(cid) else {
                    out.incomplete = true;
                    continue;
                };
                let name = format_name(&env.names, info.name);
                out.has_unsafe |= info.safety != Safety::Safe;
                if name == "__lk.todoAx" {
                    out.has_todo = true;
                } else if matches!(info.kind, DeclKind::Axiom) {
                    out.axioms.insert(name);
                }
                pending.push(info.ty);
                match &info.kind {
                    DeclKind::Def { value: Some(v), .. } => pending.push(*v),
                    DeclKind::Recursor { rules, .. } => {
                        pending.extend(rules.iter().map(|rule| rule.rhs));
                    }
                    _ => {}
                }
                if let Some(&body) = extra_bodies.get(&cid) {
                    pending.push(body);
                } else if matches!(
                    info.kind,
                    DeclKind::Theorem | DeclKind::Opaque | DeclKind::Def { value: None, .. }
                ) {
                    out.incomplete = true;
                }
            }
            ExprKind::App(a, b) | ExprKind::Lam(_, _, a, b) | ExprKind::Pi(_, _, a, b) => {
                pending.extend([a, b]);
            }
            ExprKind::Let(_, a, b, c) => pending.extend([a, b, c]),
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::theory::{ConstantInfo, DeclKind};
    use crate::syntax::{LEVEL_ZERO, intern_dotted_name};

    #[test]
    fn shared_application_dag_visits_each_expression_once() {
        let mut env = Environment::new();
        let leaf = env.exprs.mk_bvar(0);
        let add = env.exprs.mk_bvar(1);
        let mut root = leaf;
        for _ in 0..30 {
            let lhs = env.exprs.mk_app(add, root);
            root = env.exprs.mk_app(lhs, root);
        }
        let mut seen = HashSet::new();
        assert_eq!(
            collect(&env, &[root, leaf], &HashMap::new(), &mut seen),
            DeclFootprint::default()
        );
        assert_eq!(seen.len(), 62);
    }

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
        let footprint = collect_expr_footprint(&env, &[proof], &HashMap::new());
        assert_eq!(footprint.axioms.into_iter().collect::<Vec<_>>(), ["Ax32"]);
        assert!(!footprint.has_unsafe);
        assert!(!footprint.has_todo);
    }
}
