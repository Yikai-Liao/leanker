// SPDX-License-Identifier: BSD-2-Clause
//! Native artifact-bound verification. Every elision is an independently checked theorem.
use super::cfg_dom::{EffectIndex, Graph};
use super::cfg_ir::{CFG_SCHEMA, CfgRequest, GuardKind, ids};
use super::cfg_parse;
use super::cfg_values::Values;
use super::verify::{prove_vcs, quote, vc_source};
use std::collections::BTreeSet;

/// A retained guard and the reason its requested elision was denied.
#[derive(Clone, Debug)]
pub struct RejectedGuard {
    /// Original SSA guard identifier.
    pub guard_id: u32,
    /// Fail-closed explanation.
    pub reason: String,
}
/// Native compiler receipt. A digest binds content and does not authenticate a caller.
#[derive(Clone, Debug)]
pub struct GuardDecision {
    /// Versioned request schema.
    pub schema_version: String,
    /// Matched canonical artifact digest.
    pub artifact_hash: String,
    /// Matched compiler identity.
    pub compiler_build_id: String,
    /// Content-binding tier, subject to the documented trusted-caller contract.
    pub correspondence_tier: String,
    /// True only when the nonempty authorized set passed admission and ClaimSet.
    pub claimset_verified: bool,
    /// Only proved, explicitly requested InternalGuards.
    pub elidable_internal_guard_ids: Vec<u32>,
    /// Requested guards that must remain in the native artifact.
    pub rejected_guards: Vec<RejectedGuard>,
    /// Request-wide failures clear all authorization.
    pub diagnostics: Vec<String>,
}
impl GuardDecision {
    fn empty() -> Self {
        Self {
            schema_version: CFG_SCHEMA.into(),
            artifact_hash: String::new(),
            compiler_build_id: String::new(),
            correspondence_tier: "native_compiler_artifact_bound".into(),
            claimset_verified: false,
            elidable_internal_guard_ids: Vec::new(),
            rejected_guards: Vec::new(),
            diagnostics: Vec::new(),
        }
    }
    /// Compact UTF-8 JSON response for the native C-ABI.
    pub fn to_json(&self) -> String {
        let rejected = self
            .rejected_guards
            .iter()
            .map(|g| {
                format!(
                    r#"{{"guard_id":{},"reason":{}}}"#,
                    g.guard_id,
                    quote(&g.reason)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let diagnostics = self
            .diagnostics
            .iter()
            .map(|d| quote(d))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#"{{"schema_version":{},"artifact_hash":{},"compiler_build_id":{},"correspondence_tier":{},"claimset_verified":{},"elidable_internal_guard_ids":{},"rejected_guards":[{}],"diagnostics":[{}]}}"#,
            quote(&self.schema_version),
            quote(&self.artifact_hash),
            quote(&self.compiler_build_id),
            quote(&self.correspondence_tier),
            self.claimset_verified,
            ids(&self.elidable_internal_guard_ids),
            rejected,
            diagnostics
        )
    }
}
fn hypotheses(
    r: &CfgRequest,
    g: &Graph,
    v: &Values,
    available: &[u32],
    target: u32,
    effects: &EffectIndex,
    work_left: &mut usize,
) -> Result<Vec<String>, String> {
    *work_left = work_left
        .checked_sub(available.len())
        .ok_or("guard hypothesis work budget exceeded")?;
    let mut facts = v.widths.clone();
    facts.extend(
        available
            .iter()
            .filter(|id| g.precedes(**id, target) && effects.unclobbered(g, **id, target))
            .map(|id| v.predicate(&r.nodes[g.nodes[id]]).to_owned()),
    );
    // Identical predicates need only one named premise, bounding solver contexts.
    let facts: Vec<_> = facts
        .into_iter()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if facts.iter().map(String::len).sum::<usize>() > 32768 {
        return Err("guard hypothesis byte budget exceeded".into());
    }
    Ok(facts)
}
fn check(r: &CfgRequest, result: &mut GuardDecision) -> Result<(), String> {
    if r.schema_version != CFG_SCHEMA {
        return Err("unsupported schema_version".into());
    }
    if r.compiler_build_id.trim().is_empty() || r.source_digest.trim().is_empty() {
        return Err("compiler_build_id and source_digest must be nonempty".into());
    }
    if r.artifact_hash != r.computed_hash() {
        return Err("canonical artifact_hash mismatch".into());
    }
    let g = Graph::build(r)?;
    let v = Values::lower(r, &g)?;
    let proof_count = r
        .nodes
        .iter()
        .filter(|n| n.op == 10 && n.guard_kind == Some(GuardKind::Internal) && n.elide)
        .count()
        + v.bounds.len();
    if proof_count > 16 {
        return Err("candidate proof budget exceeded (maximum 16 per request)".into());
    }
    let effects = if proof_count == 0 {
        None
    } else {
        Some(EffectIndex::build(r, &g)?)
    };
    let prelude = if proof_count == 0 {
        None
    } else {
        Some(crate::io::prelude::build_core_prelude()?)
    };
    let mut work_left = 1024usize;
    let mut available = Vec::new();
    for bi in &g.rpo {
        for id in &r.blocks[*bi].nodes {
            let n = &r.nodes[g.nodes[id]];
            if let Some(bound) = v.bounds.get(id) {
                let facts = hypotheses(
                    r,
                    &g,
                    &v,
                    &available,
                    *id,
                    effects.as_ref().ok_or("missing effect summaries")?,
                    &mut work_left,
                )?;
                let source = vc_source(
                    &v.params,
                    &facts,
                    std::slice::from_ref(bound),
                    "lk.qed(by=lk.omega())",
                );
                prove_vcs(
                    prelude.as_ref().ok_or("missing proof environment")?,
                    &source,
                    &r.artifact_hash,
                )
                .map_err(|e| {
                    format!("unsigned arithmetic bound at node {id} was not proved: {e}")
                })?;
            }
            if n.op != 10 {
                continue;
            }
            if n.guard_kind == Some(GuardKind::Entry) {
                available.push(*id);
                if n.elide {
                    result.rejected_guards.push(RejectedGuard {
                        guard_id: *id,
                        reason: "EntryGuard must remain executable".into(),
                    });
                }
                continue;
            }
            // Retained internal guards are neither proved nor admitted as hypotheses.
            if !n.elide {
                continue;
            }
            let facts = hypotheses(
                r,
                &g,
                &v,
                &available,
                *id,
                effects.as_ref().ok_or("missing effect summaries")?,
                &mut work_left,
            )?;
            let conclusion = vec![v.predicate(n).to_owned()];
            let source = vc_source(&v.params, &facts, &conclusion, "lk.qed()");
            match prove_vcs(
                prelude.as_ref().ok_or("missing proof environment")?,
                &source,
                &r.artifact_hash,
            ) {
                Ok(_) => {
                    available.push(*id);
                    if n.elide {
                        result.elidable_internal_guard_ids.push(*id);
                    }
                }
                Err(e) => {
                    result.rejected_guards.push(RejectedGuard {
                        guard_id: *id,
                        reason: format!(
                            "guard implication not kernel proved from unclobbered dominating hypotheses: {e}"
                        ),
                    });
                }
            }
        }
    }
    result.elidable_internal_guard_ids.sort_unstable();
    result.rejected_guards.sort_by_key(|g| g.guard_id);
    result.claimset_verified = !result.elidable_internal_guard_ids.is_empty();
    Ok(())
}
/// Verify native compiler CFG content. Callers must match the receipt to their live artifact.
/// Unsupported semantics, malformed structure, or digest failures clear every elision.
pub fn verify_primir_cfg(r: &CfgRequest) -> GuardDecision {
    let mut result = GuardDecision::empty();
    result.artifact_hash = r.artifact_hash.clone();
    result.compiler_build_id = r.compiler_build_id.clone();
    if let Err(error) = check(r, &mut result) {
        result.claimset_verified = false;
        result.elidable_internal_guard_ids.clear();
        result.rejected_guards = r
            .nodes
            .iter()
            .filter(|n| n.elide)
            .map(|n| RejectedGuard {
                guard_id: n.id,
                reason: error.clone(),
            })
            .collect();
        result.diagnostics.push(error);
    }
    result
}
/// Strict JSON adapter. Malformed input is a denial receipt.
pub fn verify_primir_cfg_json(request: &str) -> String {
    match cfg_parse::parse(request) {
        Ok(r) => verify_primir_cfg(&r).to_json(),
        Err(e) => {
            let mut result = GuardDecision::empty();
            result.diagnostics.push(e);
            result.to_json()
        }
    }
}
