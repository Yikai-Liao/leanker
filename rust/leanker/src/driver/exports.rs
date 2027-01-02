// SPDX-License-Identifier: BSD-2-Clause

use std::collections::{BTreeSet, HashSet};
use std::io::Read;
use std::path::{Path, PathBuf};

use crate::audit::ClaimSet;
use crate::io::import::{CheckOptions, LEANKER_MAGIC, VerifiedExport};
use crate::io::olean::{
    CheckedModule, OleanEmitOptions, decode_olean_path_decls, load_olean_paths, load_path,
    validate_olean_output, validate_olean_path, write_olean_path,
};
use crate::syntax::theory::{DeclKind, Environment, Safety};
use crate::syntax::{format_name, lookup_policy_name};

use super::req::DriverReq;
use super::session::fmt_str_array;

pub(crate) fn classify_error_kind(err: &str) -> &'static str {
    for (prefix, kind) in [
        ("unsupported_format:", "unsupported_format"),
        ("missing_import:", "missing_import"),
        ("policy_violation:", "policy_violation"),
        ("engine_internal:", "engine_internal"),
        ("proof_rejected:", "proof_rejected"),
    ] {
        if err.starts_with(prefix) {
            return kind;
        }
    }
    if [
        "unknown session handle",
        "session registry",
        "session_close requires",
        "session handle exhausted",
    ]
    .iter()
    .any(|s| err.contains(s))
    {
        return "engine_internal";
    }
    if [
        "malformed driver request JSON",
        "InvalidSyntax",
        "unexpected EOF",
        "magic",
        "unsupported version",
        "invalid .olean",
        "malformed .olean",
        "malformed NDJSON",
        "malformed .leanker",
        "empty export",
        "empty NDJSON",
    ]
    .iter()
    .any(|s| err.contains(s))
    {
        return "unsupported_format";
    }
    if [
        "No such file",
        "file not found",
        "missing import",
        "cannot locate imported module",
    ]
    .iter()
    .any(|s| err.contains(s))
    {
        return "missing_import";
    }
    if [
        "unauthorized axiom",
        "unpermitted axiom",
        "missing required",
        "missing specification",
        "missing candidate",
        "missing pinned",
        "missing reference",
        "axiom missing from reference",
        "differs from reference",
        "statement mismatch",
        "sorryAx is forbidden",
        "required constant",
        "audit requires",
        "universe parameter count changed",
        "reference statement must be a proposition",
        "expected a safe proposition",
    ]
    .iter()
    .any(|s| err.contains(s))
    {
        return "policy_violation";
    }
    "proof_rejected"
}

fn is_olean(path: &str) -> bool {
    [".olean", ".olean.private", ".olean.server"]
        .iter()
        .any(|ext| path.ends_with(ext))
}

fn validate_format(path: &str) -> Result<(), String> {
    let olean = is_olean(path);
    if !(olean || path.ends_with(".ndjson") || path.ends_with(".leanker")) {
        return Err(format!(
            "unsupported_format: unsupported artifact path {path:?}"
        ));
    }
    if !Path::new(path).is_file() {
        return Err(format!("missing_import: expected file {path:?}"));
    }
    if olean {
        return validate_olean_path(Path::new(path)).map_err(|e| e.to_string());
    }
    let file = std::fs::File::open(path).map_err(|e| format!("missing_import: {path}: {e}"))?;
    let mut magic = Vec::with_capacity(5);
    file.take(5)
        .read_to_end(&mut magic)
        .map_err(|e| format!("unsupported_format: {path}: {e}"))?;
    if magic.is_empty()
        || magic.starts_with(b"olean")
        || magic.starts_with(&LEANKER_MAGIC) != path.ends_with(".leanker")
    {
        return Err(format!(
            "unsupported_format: format does not match {path:?}"
        ));
    }
    Ok(())
}

pub(super) fn load(
    path: &str,
    roots: &[PathBuf],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, String> {
    validate_format(path)?;
    let loaded = load_path(Path::new(path), roots, opts, syntax).map_err(|e| e.to_string())?;
    ensure_nonempty(path, loaded)
}

fn ensure_nonempty(path: &str, loaded: VerifiedExport) -> Result<VerifiedExport, String> {
    if loaded.report.declarations == 0 || loaded.env.is_empty() {
        return Err(format!("unsupported_format: empty export {path:?}"));
    }
    Ok(loaded)
}

pub(super) fn check(
    req: &DriverReq,
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<String, String> {
    if req.sources.is_empty() {
        return Err("unsupported_format: check and verify require at least one artifact".into());
    }
    let (mut constants, mut declarations) = (0, 0);
    let mut axioms = BTreeSet::new();
    let mut required: HashSet<_> = req.require.iter().collect();
    for path in &req.sources {
        // Verify each source independently, but satisfy requirements across their union.
        let (loaded, public) = if is_olean(path) && !req.require.is_empty() {
            validate_format(path)?;
            let (loaded, public) = load_olean_paths(
                &[PathBuf::from(path)],
                &req.olean_roots,
                opts,
                syntax,
                &req.require,
            )
            .map_err(|e| e.to_string())?;
            let filter_public = !path.ends_with(".olean.private");
            (
                ensure_nonempty(path, loaded)?,
                filter_public.then_some(public),
            )
        } else {
            (load(path, &req.olean_roots, opts, syntax)?, None)
        };
        required.retain(|name| {
            !lookup_policy_name(&loaded.env.names, name)
                .filter(|id| public.as_ref().is_none_or(|names| names.contains(id)))
                .and_then(|id| loaded.env.get(id))
                .is_some_and(|info| {
                    info.safety == Safety::Safe && !matches!(info.kind, DeclKind::Axiom)
                })
        });
        constants += loaded.report.constants;
        declarations += loaded.report.declarations;
        axioms.extend(loaded.report.axioms);
    }
    if let Some(name) = required.into_iter().min() {
        return Err(format!("policy_violation: missing required {name}"));
    }
    let axioms = fmt_str_array(&axioms.into_iter().collect::<Vec<_>>());
    let hit = syntax.is_some();
    Ok(format!(
        "{{\"ok\":true,\"sessionHit\":{hit},\"constants\":{constants},\"declarations\":{declarations},\"axioms\":{axioms}}}"
    ))
}

pub(super) fn export_olean(
    req: &DriverReq,
    mut opts: CheckOptions,
    syntax: Option<&Environment>,
) -> Result<String, String> {
    let [source] = req.sources.as_slice() else {
        return Err("unsupported_format: export_olean requires exactly one source artifact".into());
    };
    let output = Path::new(
        req.output
            .as_deref()
            .ok_or("unsupported_format: export_olean requires output")?,
    );
    validate_olean_output(output).map_err(|e| e.to_string())?;
    validate_format(source)?;
    opts.required_constants.clone_from(&req.require);
    let module = CheckedModule::load_artifact(
        Path::new(source),
        &req.olean_roots,
        &opts,
        req.imports.as_deref(),
        syntax,
    )
    .map_err(|e| e.to_string())?;
    write_olean_path(output, &module, &OleanEmitOptions::default()).map_err(|e| e.to_string())?;
    Ok("{\"ok\":true}".into())
}

pub(super) fn audit_claims(
    req: &DriverReq,
    mut policy: CheckOptions,
    syntax: Option<&mut Environment>,
) -> Result<String, String> {
    let against = req
        .against
        .as_deref()
        .ok_or("policy_violation: audit requires against")?;
    if req.candidate.is_empty() {
        return Err("policy_violation: audit requires at least one candidate".into());
    }
    let allowed = policy.allowed_axioms.get_or_insert_with(Vec::new).clone();
    let mut require = req.require.clone();
    let mut reference_policy = policy.clone();
    reference_policy.allowed_axioms = if require.is_empty() {
        None // Read the independent signatures before knowing their names.
    } else {
        let mut signatures = allowed.clone();
        signatures.extend(require.iter().cloned());
        Some(signatures)
    };
    let mut reference = load(
        against,
        &req.olean_roots,
        &reference_policy,
        syntax.as_deref(),
    )?
    .env;
    if require.is_empty() {
        // A binary reference's imported dependencies are pinned context, not
        // inferred targets. Decode the root's inventory in the leased scratch.
        let root_names = if is_olean(against) {
            let arena = syntax.unwrap_or(&mut reference);
            Some(
                decode_olean_path_decls(Path::new(against), arena)
                    .map_err(|e| e.to_string())?
                    .into_iter()
                    .map(|(decl, _)| format_name(&arena.names, decl.name))
                    .collect::<HashSet<_>>(),
            )
        } else {
            None
        };
        for decl in reference.declarations() {
            let name = format_name(&reference.names, decl.name);
            if root_names
                .as_ref()
                .is_none_or(|names| names.contains(&name))
                && (matches!(decl.kind, DeclKind::Theorem)
                    || matches!(decl.kind, DeclKind::Axiom) && !allowed.contains(&name))
            {
                require.push(name);
            }
        }
    }
    require.sort();
    require.dedup();
    if allowed.iter().chain(&require).any(|ax| ax == "sorryAx") {
        return Err("policy_violation: sorryAx is forbidden in an audit".into());
    }
    reference_policy.allowed_axioms = Some(allowed.iter().chain(&require).cloned().collect());
    reference_policy
        .validate_policy(&reference)
        .map_err(|e| e.to_string())?;
    let goals = require
        .iter()
        .map(|name| {
            lookup_policy_name(&reference.names, name)
                .ok_or_else(|| format!("policy_violation: missing reference statement {name}"))
        })
        .collect::<Result<_, _>>()?;
    policy.required_constants = require.clone();
    let claims = ClaimSet::from_checked_env(reference, goals, policy).map_err(|e| e.to_string())?;
    let mut axioms = BTreeSet::new();
    for path in &req.candidate {
        validate_format(path)?;
        let report = claims
            .check_path(Path::new(path), &req.olean_roots)
            .map_err(|e| e.to_string())?;
        axioms.extend(report.axioms);
    }
    Ok(format!(
        "{{\"ok\":true,\"verified_theorems\":{},\"axioms\":{}}}",
        fmt_str_array(&require),
        fmt_str_array(&axioms.into_iter().collect::<Vec<_>>())
    ))
}
