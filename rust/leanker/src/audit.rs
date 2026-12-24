// SPDX-License-Identifier: BSD-2-Clause

//! Check a proof against a separately supplied, kernel-checked statement.

use std::path::{Path, PathBuf};

use stria::FlatSet;

use crate::io::import::{VerifiedExport, load_bytes};
use crate::io::olean::load_path;
use crate::syntax::{format_name, intern_level_param, level_is_zero, lookup_policy_name};
use crate::{
    CheckOptions, CheckReport, ConstantInfo, DeclKind, Environment, ExprId, KernelError, NameId,
    Safety, TypeChecker,
};

/// Admit a signature or definition after kernel validation.
pub fn add_decl_checked(env: &mut Environment, info: ConstantInfo) -> Result<(), String> {
    let value = match &info.kind {
        DeclKind::Axiom | DeclKind::Opaque => None,
        DeclKind::Def {
            value: Some(value), ..
        } => Some(*value),
        _ => return Err("declaration requires its checked admission path".into()),
    };
    env.check_expr_wf(info.ty, &info.level_params, info.safety)
        .map_err(|e| e.to_string())?;
    if let Some(value) = value {
        env.check_expr_wf(value, &info.level_params, info.safety)
            .map_err(|e| e.to_string())?;
    }
    let order = env.len() as u32;
    let mut tc = TypeChecker::new(env);
    tc.prepare_for_decl(order);
    tc.ensure_type_sort(info.ty).map_err(|e| e.to_string())?;
    if let Some(value) = value {
        tc.check_decl_body(info.ty, value, false)
            .map_err(|e| e.to_string())?;
    }
    drop(tc);
    env.insert(info).map_err(|e| e.to_string())
}

/// Admit a theorem only when its proposition and proof pass kernel checks.
pub fn add_theorem_checked(
    env: &mut Environment,
    name: NameId,
    level_params: Vec<NameId>,
    ty: ExprId,
    proof: ExprId,
) -> Result<(), String> {
    env.check_expr_wf(ty, &level_params, Safety::Safe)
        .map_err(|e| e.to_string())?;
    env.check_expr_wf(proof, &level_params, Safety::Safe)
        .map_err(|e| e.to_string())?;
    let order = env.len() as u32;
    let mut tc = TypeChecker::new(env);
    tc.prepare_for_decl(order);
    tc.check_decl_body(ty, proof, true)
        .map_err(|e| e.to_string())?;
    drop(tc);
    env.insert(ConstantInfo {
        name,
        level_params,
        ty,
        safety: Safety::Safe,
        order_id: 0,
        kind: DeclKind::Theorem,
    })
    .map_err(|e| e.to_string())
}

/// An independently reviewed export and the theorems a candidate must prove.
///
/// The reference can declare each goal as an axiom (a signature without a
/// proof) or provide a previous theorem. All other declarations in the
/// reference pin the context. Candidate imports start with no declarations.
/// By default no axioms are permitted in the candidate.
pub struct ClaimSet {
    reference: Environment,
    goals: FlatSet<NameId>,
    policy: CheckOptions,
}

impl ClaimSet {
    /// Load a standalone NDJSON, packed or single-module reference export.
    pub fn from_bytes(bytes: &[u8], opts: &CheckOptions) -> Result<Self, KernelError> {
        Self::load(opts, |policy| load_bytes(bytes, policy, None))
    }

    /// Load a reference file, resolving module imports when needed.
    pub fn from_path(
        path: &Path,
        roots: &[PathBuf],
        opts: &CheckOptions,
    ) -> Result<Self, KernelError> {
        Self::load(opts, |policy| load_path(path, roots, policy, None))
    }

    fn load(
        opts: &CheckOptions,
        read: impl FnOnce(&CheckOptions) -> Result<VerifiedExport, KernelError>,
    ) -> Result<Self, KernelError> {
        if opts.required_constants.is_empty() {
            return Err(KernelError::new(
                None,
                "audit requires at least one theorem",
            ));
        }
        let mut policy = opts.clone();
        let allowed = policy.allowed_axioms.get_or_insert_with(Vec::new);
        if allowed
            .iter()
            .chain(&opts.required_constants)
            .any(|name| name == "sorryAx")
        {
            return Err(KernelError::new(None, "sorryAx is forbidden in an audit"));
        }
        let mut signatures = allowed.clone();
        signatures.extend_from_slice(&opts.required_constants);
        let reference = read(&CheckOptions {
            jobs: opts.jobs,
            allowed_axioms: Some(signatures),
            required_constants: Vec::new(),
            ..CheckOptions::default()
        })?
        .env;

        let mut goals = FlatSet::new();
        for name in &opts.required_constants {
            let id = lookup_policy_name(&reference.names, name)
                .filter(|&id| reference.get(id).is_some())
                .ok_or_else(|| {
                    KernelError::new(Some(name.clone()), "missing reference statement")
                })?;
            goals.insert(id);
        }
        Self::from_checked_env(reference, goals, policy)
    }

    /// Pin goals in an environment built exclusively through checked admission.
    pub(crate) fn from_checked_env(
        reference: Environment,
        goals: FlatSet<NameId>,
        policy: CheckOptions,
    ) -> Result<Self, KernelError> {
        if goals.is_empty() {
            return Err(KernelError::new(
                None,
                "audit requires at least one theorem",
            ));
        }
        let mut tc = TypeChecker::new(&reference);
        for &id in goals.iter() {
            let name = format_name(&reference.names, id);
            let err = |message| KernelError::new(Some(name.clone()), message);
            let info = reference
                .get(id)
                .ok_or_else(|| err("missing reference statement"))?;
            if info.safety != Safety::Safe
                || !matches!(info.kind, DeclKind::Axiom | DeclKind::Theorem)
            {
                return Err(err("expected a safe proposition signature or theorem"));
            }
            tc.prepare_for_decl(info.order_id);
            let sort = tc.ensure_type_sort(info.ty)?;
            let (b, sc) = tc.levels_mut();
            if !level_is_zero(b, sc, sort) {
                return Err(err("reference statement must be a proposition"));
            }
        }
        drop(tc);
        Ok(Self {
            reference,
            goals,
            policy,
        })
    }

    /// Check a standalone candidate against all pinned declarations.
    pub fn check_bytes(&self, bytes: &[u8]) -> Result<CheckReport, KernelError> {
        self.verify(load_bytes(bytes, &self.policy, Some(&self.reference))?)
    }

    /// Check a candidate file, resolving module imports when needed.
    pub fn check_path(&self, path: &Path, roots: &[PathBuf]) -> Result<CheckReport, KernelError> {
        self.verify(load_path(path, roots, &self.policy, Some(&self.reference))?)
    }

    fn verify(&self, candidate: VerifiedExport) -> Result<CheckReport, KernelError> {
        self.verify_env(&candidate.env)?;
        Ok(candidate.report)
    }

    /// Audit a checked candidate sharing the reference's immutable syntax prefix.
    pub(crate) fn verify_env(&self, env: &Environment) -> Result<(), KernelError> {
        // The whitelist alone cannot establish the type of an assumption.
        // Check the entire imported environment, including proof-only helpers.
        for id in env.axiom_ids() {
            if !self
                .reference
                .get(id)
                .is_some_and(|c| matches!(c.kind, DeclKind::Axiom))
            {
                return Err(KernelError::new(
                    Some(format_name(&env.names, id)),
                    "axiom missing from reference",
                ));
            }
        }

        let mut tc = TypeChecker::new(env);
        for expected in self.reference.declarations() {
            let err =
                |message| KernelError::new(Some(format_name(&env.names, expected.name)), message);
            let actual = env
                .get(expected.name)
                .ok_or_else(|| err("missing pinned declaration"))?;
            if actual.safety != Safety::Safe || expected.safety != Safety::Safe {
                return Err(err("audit requires safe declarations"));
            }
            if expected.level_params.len() != actual.level_params.len() {
                return Err(err("universe parameter count changed"));
            }
            tc.prepare_for_decl(u32::MAX);
            let ty = align_levels(&mut tc, actual, expected, actual.ty);
            if self.goals.contains(&expected.name) {
                if !matches!(actual.kind, DeclKind::Theorem) {
                    return Err(err("audit requires a checked theorem"));
                }
                if !tc.is_def_eq(ty, expected.ty)? {
                    return Err(err("theorem statement differs from reference"));
                }
            } else if ty != expected.ty || !same_definition(&mut tc, actual, expected) {
                return Err(err("pinned declaration differs from reference"));
            }
        }
        Ok(())
    }
}

// The reference and candidate share a prefix of immutable hash-consed syntax.
// Local binder names are already erased. Align named universe parameters by
// position before comparing nodes, never by file-local export ID.
fn align_levels(
    tc: &mut TypeChecker<'_>,
    actual: &ConstantInfo,
    expected: &ConstantInfo,
    term: ExprId,
) -> ExprId {
    if actual.level_params == expected.level_params {
        return term;
    }
    let args: Vec<_> = expected
        .level_params
        .iter()
        .map(|&p| intern_level_param(&mut tc.levels_mut(), p))
        .collect();
    tc.subst_expr_levels(term, &actual.level_params, &args)
}

fn same_definition(
    tc: &mut TypeChecker<'_>,
    actual: &ConstantInfo,
    expected: &ConstantInfo,
) -> bool {
    // Neither a hidden opaque value nor an unretained definition body
    // provides enough information to pin its semantics.
    if matches!(
        actual.kind,
        DeclKind::Opaque | DeclKind::Def { value: None, .. }
    ) {
        return false;
    }
    if actual.level_params == expected.level_params {
        return actual.kind == expected.kind;
    }
    let mut kind = actual.kind.clone();
    match &mut kind {
        DeclKind::Def { value: Some(v), .. } => *v = align_levels(tc, actual, expected, *v),
        DeclKind::Recursor { rules, .. } => {
            for rule in rules {
                rule.rhs = align_levels(tc, actual, expected, rule.rhs);
            }
        }
        _ => {}
    }
    kind == expected.kind
}
