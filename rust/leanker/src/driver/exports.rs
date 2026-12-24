// SPDX-License-Identifier: BSD-2-Clause

use crate::audit::ClaimSet;
use crate::io::import::CheckOptions;
use crate::io::olean::load_path;
use crate::syntax::theory::DeclKind;
use flexser::{Error as SerError, ErrorCode, JsonCursor};
use std::path::{Path, PathBuf};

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
        "reading Python module",
        "foundation load error",
        "missing import",
        "file not found",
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
        "todo holes",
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

pub(crate) fn supported_path(path: &str) -> bool {
    [".py", ".ndjson", ".leanker", ".olean", ".olean.private"]
        .iter()
        .any(|s| path.ends_with(s))
}

pub(crate) fn validate_path(path: &str) -> Result<(), String> {
    if !Path::new(path).exists() {
        return Err(format!("missing_import: file not found {}", path));
    }
    if !supported_path(path) {
        return Err(format!("unsupported_format: unsupported path {}", path));
    }
    Ok(())
}

fn json_array(items: &[String]) -> String {
    format!(
        "[{}]",
        items
            .iter()
            .map(|s| super::session::json_str(s))
            .collect::<Vec<_>>()
            .join(",")
    )
}

type AuditRequest = (
    String,
    Vec<String>,
    Vec<String>,
    Vec<String>,
    usize,
    Vec<String>,
);

fn parse_audit(req_json: &str) -> Result<AuditRequest, String> {
    let (mut against, mut candidates, mut require, mut allowed, mut roots) = (
        String::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let mut jobs = 1;
    let mut scratch = Vec::new();
    let mut cur = JsonCursor::new(req_json.as_bytes(), &mut scratch);
    cur.read_object(|key, c| match key {
        "against" => {
            against = c.read_str()?.as_str().to_owned();
            Ok(())
        }
        "candidate" => {
            if req_json.contains("\"candidate\":[") {
                c.read_array(|e| {
                    candidates.push(e.read_str()?.as_str().to_owned());
                    Ok(())
                })
            } else {
                candidates.push(c.read_str()?.as_str().to_owned());
                Ok(())
            }
        }
        "require" => c.read_array(|e| {
            require.push(e.read_str()?.as_str().to_owned());
            Ok(())
        }),
        "allowed_axioms" => c.read_array(|e| {
            allowed.push(e.read_str()?.as_str().to_owned());
            Ok(())
        }),
        "jobs" => {
            jobs = c.read_u64()? as usize;
            Ok(())
        }
        "olean_roots" => c.read_array(|e| {
            roots.push(e.read_str()?.as_str().to_owned());
            Ok(())
        }),
        _ => c.skip_value(),
    })
    .map_err(|e: SerError| {
        format!(
            "malformed driver request JSON ({:?}): {e}",
            ErrorCode::InvalidSyntax
        )
    })?;
    Ok((against, candidates, require, allowed, jobs, roots))
}

pub(crate) fn dispatch_audit_claims(req_json: &str) -> Result<String, String> {
    let (against, candidates, mut require, allowed, jobs, root_strings) = parse_audit(req_json)?;
    if against.is_empty() || candidates.is_empty() {
        return Err("policy_violation: against and candidate are required".to_owned());
    }
    validate_path(&against)?;
    if against.ends_with(".py") != candidates.iter().all(|c| c.ends_with(".py")) {
        return Err(
            "unsupported_format: audit_claims requires matching Python or kernel export formats"
                .to_owned(),
        );
    }
    for path in &candidates {
        validate_path(path)?;
    }
    let roots: Vec<PathBuf> = root_strings.into_iter().map(PathBuf::from).collect();
    if against.ends_with(".py") {
        return crate::io::claims::run_audit_claims(req_json);
    }
    let opts = CheckOptions {
        jobs,
        ..Default::default()
    };
    if require.is_empty() {
        let loaded = load_path(Path::new(&against), &roots, &opts, None)
            .map_err(|e| format!("policy_violation: {e}"))?;
        let allowed_set = allowed.iter().collect::<std::collections::HashSet<_>>();
        for decl in loaded.env.declarations() {
            let name = crate::syntax::format_name(&loaded.env.names, decl.name);
            match decl.kind {
                DeclKind::Axiom if !allowed_set.contains(&name) => require.push(name),
                DeclKind::Theorem => require.push(name),
                _ => {}
            }
        }
        if require.is_empty() {
            return Err(
                "policy_violation: specification declares zero required theorems".to_owned(),
            );
        }
    }
    let mut reference_axioms = allowed;
    reference_axioms.extend(require.iter().cloned());
    let claim_opts = CheckOptions {
        jobs,
        allowed_axioms: Some(reference_axioms),
        required_constants: require.clone(),
        ..Default::default()
    };
    let claims = ClaimSet::from_path(Path::new(&against), &roots, &claim_opts)
        .map_err(|e| format!("policy_violation: {e}"))?;
    let mut verified = Vec::new();
    let mut axioms = Vec::new();
    for path in &candidates {
        let report = claims
            .check_path(Path::new(path), &roots)
            .map_err(|e| e.to_string())?;
        verified.extend(require.iter().cloned());
        axioms.extend(report.axioms);
    }
    verified.sort();
    verified.dedup();
    axioms.sort();
    axioms.dedup();
    Ok(format!(
        "{{\"ok\":true,\"verified_theorems\":{},\"axioms\":{}}}",
        json_array(&verified),
        json_array(&axioms)
    ))
}

pub(crate) fn check_standalone(
    paths: &[String],
    roots: &[PathBuf],
    jobs: usize,
    allowed_axioms: Option<Vec<String>>,
    required: &[String],
) -> Result<(usize, usize, Vec<String>, Vec<String>), String> {
    let opts = CheckOptions {
        jobs,
        allowed_axioms,
        ..Default::default()
    };
    let mut constants = 0;
    let mut declarations = 0;
    let mut axioms = Vec::new();
    let mut names = std::collections::HashSet::new();
    for path in paths {
        let report = crate::io::olean::check_path_auto(Path::new(path), roots, &opts)
            .map_err(|e| e.to_string())?;
        let loaded = load_path(Path::new(path), roots, &opts, None).map_err(|e| e.to_string())?;
        for decl in loaded.env.declarations() {
            if decl.safety == crate::syntax::theory::Safety::Safe
                && !matches!(decl.kind, DeclKind::Axiom)
            {
                names.insert(crate::syntax::format_name(&loaded.env.names, decl.name));
            }
        }
        constants += report.constants;
        declarations += report.declarations;
        axioms.extend(report.axioms);
    }
    for name in required {
        if !names.contains(name) {
            return Err(format!("policy_violation: missing required {name}"));
        }
    }
    axioms.sort();
    axioms.dedup();
    let mut names: Vec<_> = names.into_iter().collect();
    names.sort();
    Ok((constants, declarations, axioms, names))
}
