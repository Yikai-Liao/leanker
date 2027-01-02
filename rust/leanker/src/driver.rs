// SPDX-License-Identifier: BSD-2-Clause

//! JSON command driver for standalone proof artifacts and process-local sessions.

use crate::io::import::CheckOptions;
pub use crate::perf::json_quote;
use crate::syntax::theory::{EnvMark, Environment};

mod exports;
mod req;
mod session;

struct VerifierSession {
    env: Environment,
    base_mark: EnvMark,
    allowed_axioms: Option<Vec<String>>,
}

struct SessionLease {
    session: Option<VerifierSession>,
    handle: u64,
}

impl Drop for SessionLease {
    fn drop(&mut self) {
        if let Some(mut session) = self.session.take() {
            session.env.rollback(&session.base_mark);
            session::restore(self.handle, session);
        }
    }
}

/// Executes `check`, `verify`, `audit_claims`, `export_olean`, `session_open` or `session_close`.
/// Artifacts are checked as standalone exports. Sessions share checked syntax
/// and constrain the axiom policy, but never lend declarations to a candidate.
/// Handles are valid only inside the process that opened them.
pub fn run_json_cmd(req_json: &str) -> String {
    match run_inner(req_json) {
        Ok(json) => json,
        Err(err) => format!(
            "{{\"ok\":false,\"error_kind\":{},\"error\":{}}}",
            json_quote(exports::classify_error_kind(&err)),
            json_quote(&err)
        ),
    }
}

fn run_inner(json: &str) -> Result<String, String> {
    let req = req::parse_req(json)?;
    let mut opts = CheckOptions {
        jobs: req.jobs,
        allowed_axioms: req.allowed_axioms.clone(),
        ..Default::default()
    };
    match req.cmd.as_str() {
        "session_open" => {
            let mut env = if let Some(base) = req.base.as_deref() {
                exports::load(base, &req.olean_roots, &opts, None)?.env
            } else {
                crate::io::prelude::build_core_prelude()
                    .map_err(|err| format!("engine_internal: core prelude: {err}"))?
            };
            let base_mark = env.checkpoint();
            return session::open(VerifierSession {
                env,
                base_mark,
                allowed_axioms: opts.allowed_axioms,
            });
        }
        "session_close" => return session::close(req.session_id),
        _ => {}
    }
    let mut lease = req
        .session_id
        .map(|handle| {
            session::take(handle).map(|session| SessionLease {
                session: Some(session),
                handle,
            })
        })
        .transpose()?;
    let mut syntax = None;
    if let Some(session) = lease.as_mut().and_then(|l| l.session.as_mut()) {
        if let Some(allowed) = &session.allowed_axioms {
            match &mut opts.allowed_axioms {
                Some(requested) => requested.retain(|ax| allowed.contains(ax)),
                None => opts.allowed_axioms = Some(allowed.clone()),
            }
        }
        opts.validate_policy(&session.env)
            .map_err(|e| e.to_string())?;
        syntax = Some(&mut session.env);
    }
    match req.cmd.as_str() {
        "audit_claims" => exports::audit_claims(&req, opts, syntax),
        "export_olean" => exports::export_olean(&req, opts, syntax.as_deref()),
        _ => exports::check(&req, &opts, syntax.as_deref()),
    }
}
