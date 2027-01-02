// SPDX-License-Identifier: BSD-2-Clause

//! Quantify claims over pure arguments. Replay scripts only in the candidate.

use super::cap::LkReject::{self, TypeError};
use super::ir::*;
use super::lower::{Check, Context, Definition, Model, Ty};
use super::prelude::admit;
use super::walk::check_term;
use crate::audit::add_theorem_checked;
use crate::solve::{self, HypEntry};
use crate::syntax::intern_name_str;
use crate::{BinderInfo::Default as BI, Environment, ExprId, NameId, ScopedTcSession};
use std::collections::BTreeSet;
use stria::FlatSet;

impl Derivation {
    /// Check declared reachability and order. Replay checks actual proof references.
    pub fn check_connected(&self) -> bool {
        if self.conclusion >= self.steps.len() {
            return false;
        }
        let mut reached = BTreeSet::new();
        let mut pending = vec![self.conclusion];
        while let Some(index) = pending.pop() {
            if !reached.insert(index) {
                continue;
            }
            let dependencies = match &self.steps[index] {
                ProofStep::Have { dependencies, .. } | ProofStep::Tactic { dependencies, .. } => {
                    dependencies
                }
            };
            if dependencies.iter().any(|dependency| *dependency >= index) {
                return false;
            }
            pending.extend(dependencies.iter().copied());
        }
        reached.len() == self.steps.len()
    }
}

pub(super) fn reference(env: &mut Environment, module: &LkModule) -> Check<FlatSet<NameId>> {
    let claims = elaborate(env, module, false)?;
    env.exprs.seal_shared();
    let mut goals = FlatSet::new();
    for g in &claims {
        check_term(&env.exprs, g.statement, &[])?;
        admit(env, g.name, g.statement, None)?;
        goals.insert(g.name);
    }
    Ok(goals)
}

pub(super) fn candidate(env: &mut Environment, module: &LkModule) -> Check<Vec<NameId>> {
    let obligations = elaborate(env, module, true)?;
    // Solver quotas can reset the worker overlay. Pin all goal and step
    // expressions first; only proof-search scratch belongs in that overlay.
    env.seal_shared();
    let mut theorems = vec![];
    for goal in obligations {
        check_term(&env.exprs, goal.target, &[])?;
        for &(ty, _, _) in &goal.steps {
            check_term(&env.exprs, ty, &[])?;
        }
        let proof = goal.prove(env)?;
        check_term(&env.exprs, proof, &[])?;
        super::prelude::pin_large_overlay(env);
        add_theorem_checked(env, goal.name, vec![], goal.statement, proof)
            .map_err(|_| LkReject::ProofFailed)?;
        theorems.push(goal.name);
    }
    // Only theorem signatures are retained. Drop transient proof-search
    // terms without invalidating the sealed declarations or their types.
    env.invalidate_tc_cache();
    env.exprs.reset_worker_overlay();
    Ok(theorems)
}

#[derive(Clone)]
struct Telescope {
    domains: Vec<ExprId>,
    params: usize,
    context: Context,
}

impl Telescope {
    fn close(&self, m: &mut Model<'_>, term: ExprId) -> ExprId {
        let closed = m.close(term, self.params);
        m.env
            .exprs
            .lift_loose_bvars(closed, 0, (self.domains.len() - self.params) as u32)
    }
    fn proposition(&self, m: &mut Model<'_>, e: &LkExpr) -> Check<ExprId> {
        let mut locals = m.params.clone();
        let (ty, term) = m.expr(&mut locals, e, &self.context)?;
        let prop = match ty {
            Ty::Prop => term,
            Ty::Bool => {
                let ty = m.app("Bool", &[], &[]);
                let yes = m.app("Bool.true", &[], &[]);
                m.eq(ty, term, yes)
            }
            _ => return Err(TypeError),
        };
        Ok(self.close(m, prop))
    }
}

struct Goal {
    name: NameId,
    statement: ExprId,
    scope: Telescope,
    target: ExprId,
    steps: Vec<(ExprId, Tactic, Vec<usize>)>,
}

fn elaborate(env: &mut Environment, module: &LkModule, replay: bool) -> Check<Vec<Goal>> {
    let mut m = Model::new(env);
    let mut goals = Vec::new();
    for f in &module.functions {
        let Some(def) = m.define(f)? else { continue };
        let start = goals.len();
        let mut scope = Telescope {
            domains: m.domains.clone(),
            params: m.domains.len(),
            context: Context::default(),
        };
        for e in &f.requires {
            let hyp = scope.proposition(&mut m, e)?;
            scope.domains.push(hyp);
        }
        scope.context.in_postcondition = true;
        for (i, e) in f.ensures.iter().enumerate() {
            scope.context.result = def.payload.map(|t| (t, def.application));
            let target = scope.proposition(&mut m, e)?;
            let mut goal = Goal::new(&mut m, def, &format!("ensures{i}"), &scope, target);
            if replay {
                // Arithmetic procedures see the body, admission sees the application.
                goal.scope.context.result = def.payload.map(|t| (t, def.body));
                goal.target = goal.scope.proposition(&mut m, e)?;
            }
            goals.push(goal);
        }
        scope.context.result = def.payload.map(|t| (t, def.body));
        if let Some(other) = &f.refines {
            let r = *m.functions.get(other.as_str()).ok_or(TypeError)?;
            if r.name == def.name
                || f.ret_ty != r.decl.ret_ty
                || !f
                    .params
                    .iter()
                    .map(|p| &p.1)
                    .eq(r.decl.params.iter().map(|p| &p.1))
            {
                return Err(TypeError);
            }
            // Both definitions use FVars numbered by pure parameter position,
            // independent of source IDs. No equality of functions or funext.
            let eq = m.eq(def.codomain, def.application, r.application);
            let target = scope.close(&mut m, eq);
            let mut goal = Goal::new(&mut m, def, "refines", &scope, target);
            if replay {
                let eq = m.eq(def.codomain, def.body, r.body);
                goal.target = scope.close(&mut m, eq);
            }
            goals.push(goal);
        }
        if start == goals.len() {
            // A defining equation is unconditional, even for a restricted API.
            scope.domains.truncate(scope.params);
            let eq = m.eq(def.codomain, def.application, def.body);
            let target = scope.close(&mut m, eq);
            goals.push(Goal::new(&mut m, def, "equation", &scope, target));
        }
        if replay && !f.proofs.is_empty() {
            if f.proofs.len() != goals.len() - start {
                return Err(LkReject::ProofFailed);
            }
            for (goal, d) in goals[start..].iter_mut().zip(&f.proofs) {
                goal.script(&mut m, d)?;
            }
        }
    }
    Ok(goals)
}

impl Goal {
    fn new(
        m: &mut Model<'_>,
        def: Definition<'_>,
        suffix: &str,
        scope: &Telescope,
        target: ExprId,
    ) -> Self {
        let name = intern_name_str(&mut m.env.names, def.name, suffix);
        let statement = scope
            .domains
            .iter()
            .rev()
            .fold(target, |b, &d| m.env.exprs.mk_pi(0, BI, d, b));
        Self {
            name,
            statement,
            scope: scope.clone(),
            target,
            steps: vec![],
        }
    }
    fn script(&mut self, m: &mut Model<'_>, d: &Derivation) -> Check<()> {
        for (i, step) in d.steps.iter().enumerate() {
            let item = match step {
                ProofStep::Have {
                    proposition,
                    tactic,
                    dependencies,
                } if i != d.conclusion => (
                    self.scope.proposition(m, proposition)?,
                    *tactic,
                    dependencies.clone(),
                ),
                ProofStep::Tactic {
                    tactic,
                    dependencies,
                } if i == d.conclusion => (self.target, *tactic, dependencies.clone()),
                _ => return Err(LkReject::ProofFailed),
            };
            self.steps.push(item);
        }
        Ok(())
    }
    fn prove(&self, env: &mut Environment) -> Check<ExprId> {
        let proof = env.with_scoped_tc(|tc| {
            tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
            let mut hyps = vec![];
            for (i, &d) in self.scope.domains.iter().enumerate() {
                let open = tc.open_bvars(d);
                tc.push_binder_open(open, None);
                if i >= self.scope.params {
                    let shift = (self.scope.domains.len() - i) as u32;
                    hyps.push(HypEntry {
                        name: None,
                        expr: tc.tc.exprs.mk_bvar(shift - 1),
                        ty: tc.tc.exprs.lift_loose_bvars(d, 0, shift),
                    });
                }
            }
            let result = self.solve(tc, &mut hyps);
            for _ in &self.scope.domains {
                tc.pop_binder();
            }
            result
        })?;
        Ok(self
            .scope
            .domains
            .iter()
            .rev()
            .fold(proof, |b, &d| env.exprs.mk_lam(0, BI, d, b)))
    }
    fn solve(&self, tc: &mut ScopedTcSession<'_>, hyps: &mut Vec<HypEntry>) -> Check<ExprId> {
        use Tactic::*;
        if self.steps.is_empty() {
            return [Refl, Assumption, Decide, Omega, Simp, Ring, Linarith]
                .into_iter()
                .find_map(|t| apply(tc, self.target, hyps, t))
                .ok_or(LkReject::ProofFailed);
        }
        // Give each Have its own opaque local, even when two proofs intern to
        // the same expression. Keep these out of the goal telescope: only the
        // explicitly supplied hypotheses should be visible to the procedure.
        struct Fact {
            id: crate::syntax::FVarId,
            local: HypEntry,
            proof: ExprId,
        }
        let mut facts: Vec<Fact> = vec![];
        let base = hyps.len();
        for (ty, tactic, deps) in &self.steps {
            hyps.truncate(base);
            hyps.extend(deps.iter().map(|&i| facts[i].local));
            let expr = apply(tc, *ty, hyps, *tactic).ok_or(LkReject::ProofFailed)?;
            let open = tc.open_bvars(expr);
            // Every declared edge must occur in the term. Together with
            // check_connected this gives a real path from each Have to the root.
            let (locals, values): (Vec<_>, Vec<_>) =
                deps.iter().map(|&i| (facts[i].id, facts[i].proof)).unzip();
            check_term(&tc.tc.exprs, open, &locals)?;
            let inferred = tc.infer_open(open).map_err(|_| LkReject::ProofFailed)?;
            let expected = tc.open_bvars(*ty);
            if !tc.is_def_eq_open(inferred, expected).unwrap_or(false) {
                return Err(LkReject::ProofFailed);
            }
            let body = tc.tc.exprs.abstract_fvars(open, &locals);
            let proof = tc.tc.exprs.instantiate_rev(body, &values);
            if facts.len() + 1 == self.steps.len() {
                return Ok(tc.close_to_bvars(proof));
            }
            let (id, expr) = tc.tc.push_local_with_id(expected, None);
            facts.push(Fact {
                id,
                local: HypEntry {
                    name: None,
                    expr,
                    ty: *ty,
                },
                proof,
            });
        }
        Err(LkReject::ProofFailed)
    }
}

fn apply(tc: &mut ScopedTcSession<'_>, g: ExprId, h: &[HypEntry], t: Tactic) -> Option<ExprId> {
    match t {
        Tactic::Refl => solve::prove_refl(tc, g).ok(),
        Tactic::Decide => solve::prove_decide(tc, h, g).ok(),
        Tactic::Omega => solve::prove_omega(tc, g, h).ok(),
        Tactic::Simp => solve::prove_simp(tc, g, h, &[]).ok(),
        Tactic::Ring => solve::prove_ring(tc, g, h).ok(),
        Tactic::Linarith => solve::prove_linarith(tc, g, h).ok(),
        // Prefer an explicitly requested fact over a convertible entry hypothesis.
        Tactic::Assumption => h.iter().rev().find_map(|hyp| {
            let a = tc.open_bvars(hyp.ty);
            let b = tc.open_bvars(g);
            tc.is_def_eq_open(a, b).ok()?.then_some(hyp.expr)
        }),
    }
}
