// SPDX-License-Identifier: BSD-2-Clause

//! Resolve checked-export footprints from the complete Pass-1 dependency graph.

use std::collections::{HashMap, HashSet};

use crate::io::cone_scan::{CONST_REF_TAG, MISSING_IE, NONE_IE, TAG_HI_MASK};
use crate::syntax::theory::KernelError;
use crate::syntax::{NameBank, NameId, format_name};

use super::records::{ExactFootprint, RawDeclRec, cone_err, expression_edges};

#[derive(Default)]
struct CachedExpr {
    // Zero means stable across declarations. A forward reference or a reference
    // to the current inductive group is meaningful only at its point of use.
    scope: usize,
    footprint: ExactFootprint,
}

impl CachedExpr {
    fn reusable(&self, scope: usize) -> bool {
        self.scope == 0 || self.scope == scope
    }
}

struct Resolver<'a> {
    edges: &'a [[u32; 2]],
    lets: &'a [[u32; 2]],
    exprs: Vec<Option<CachedExpr>>,
    declarations: HashMap<NameId, ExactFootprint>,
    group: Vec<NameId>,
    scope: usize,
    pending: HashSet<u32>,
    stack: Vec<(u32, bool)>,
}

impl Resolver<'_> {
    fn merge_root(&mut self, root: u32, out: &mut ExactFootprint) -> Result<(), KernelError> {
        if root as usize >= self.exprs.len() {
            out.incomplete = true;
            return Ok(());
        }
        self.stack.push((root, false));
        while let Some((id, exit)) = self.stack.pop() {
            let index = id as usize;
            let edges = expression_edges(self.edges[index], self.lets);
            if !exit {
                if self.exprs[index]
                    .as_ref()
                    .is_some_and(|e| e.reusable(self.scope))
                {
                    continue;
                }
                if !self.pending.insert(id) {
                    return Err(cone_err(format!(
                        "cyclic raw expression dependency at ie {id}"
                    )));
                }
                self.stack.push((id, true));
                for child in edges {
                    if (child as usize) < self.exprs.len() {
                        self.stack.push((child, false));
                    }
                }
                continue;
            }
            self.pending.remove(&id);
            let mut entry = CachedExpr::default();
            for child in edges.into_iter().filter(|&id| id != NONE_IE) {
                if child & TAG_HI_MASK == CONST_REF_TAG {
                    let name = child & !TAG_HI_MASK;
                    if self.group.contains(&name) {
                        entry.scope = self.scope;
                    } else if let Some(fp) = self.declarations.get(&name) {
                        entry.footprint.merge(fp);
                    } else {
                        entry.scope = self.scope;
                        entry.footprint.incomplete = true;
                    }
                } else if let Some(Some(expr)) = self.exprs.get(child as usize) {
                    entry.footprint.merge(&expr.footprint);
                    entry.scope = entry.scope.max(expr.scope);
                } else {
                    debug_assert!(child == MISSING_IE || child & TAG_HI_MASK == 0);
                    entry.footprint.incomplete = true;
                }
            }
            self.exprs[index] = Some(entry);
        }
        if let Some(expr) = &self.exprs[root as usize] {
            out.merge(&expr.footprint);
        }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct ResolvedFootprints {
    pub(super) axiom_names: Vec<String>,
    pub(super) axiom_ids: Vec<NameId>,
    pub(super) footprints: HashMap<NameId, ExactFootprint>,
}

pub(super) fn resolve(
    names: &NameBank,
    decls: &[RawDeclRec],
    edges: &[[u32; 2]],
    lets: &[[u32; 2]],
) -> Result<ResolvedFootprints, KernelError> {
    let mut resolver = Resolver {
        edges,
        lets,
        exprs: std::iter::repeat_with(|| None).take(edges.len()).collect(),
        declarations: HashMap::with_capacity(decls.len()),
        group: Vec::new(),
        scope: 0,
        pending: HashSet::new(),
        stack: Vec::new(),
    };
    let mut axioms = Vec::new();
    let mut axiom_ids = Vec::new();
    for decl in decls {
        let mut footprint = ExactFootprint::default();
        resolver.scope += 1;
        resolver.group.clear();
        decl.visit_members(|name, non_safe| {
            footprint.non_safe |= non_safe;
            if matches!(decl, RawDeclRec::Inductive { .. }) {
                resolver.group.push(name);
            }
        });
        if let RawDeclRec::Axiom { name, .. } = decl {
            footprint.add_axiom(axioms.len());
            axioms.push(format_name(names, *name));
            axiom_ids.push(*name);
        }
        let mut result = Ok(());
        decl.visit_roots(|root| {
            if result.is_ok() {
                result = resolver.merge_root(root, &mut footprint);
            }
        });
        result?;
        decl.visit_members(|name, _| {
            resolver.declarations.insert(name, footprint.clone());
        });
    }
    Ok(ResolvedFootprints {
        axiom_names: axioms,
        axiom_ids,
        footprints: resolver.declarations,
    })
}
