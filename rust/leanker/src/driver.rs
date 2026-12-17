// SPDX-License-Identifier: BSD-2-Clause

//! Single-owner `VerifierSession` JSON command driver (`check`, `verify`, `lift`, `stubgen`)
//! backed by `Environment` `EnvMark` rollback.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Instant;

use flexser::{Error as SerError, ErrorCode, JsonCursor};

use crate::env::{EnvMark, Environment};
use crate::io::equiv::{
    ComparatorConfig, audit_against_challenge_ndjson, audit_strict_olean_equivalence,
};
use crate::io::lift::{ExtractedDecl, lift_decls_to_python, load_ndjson_foundation_and_extract};
use crate::io::resugar::generate_pyi_stubs;
use crate::lang::{CompileMode, compile_module_in_session};
use crate::syntax::{NameId, format_name};

mod session;

#[derive(Clone, Debug, PartialEq, Eq)]
struct SessionKey {
    foundation_ndjson: Option<String>,
    withhold: Vec<String>,
}

struct VerifierSession {
    key: SessionKey,
    env: Environment,
    base_mark: EnvMark,
    extracted: Vec<ExtractedDecl>,
    base_axiom_names: Vec<String>,
    base_axioms_len: usize,
    const_axiom_masks: HashMap<NameId, u32>,
    allowed_axioms: Option<Vec<String>>,
}

impl VerifierSession {
    fn reset_to_base(&mut self) {
        let masks = &mut self.const_axiom_masks;
        self.env.rollback_with(&self.base_mark, |removed| {
            let _ = masks.remove(&removed);
        });
        self.base_axiom_names.truncate(self.base_axioms_len);
    }
}

static CACHED_SESSION: Mutex<Option<VerifierSession>> = Mutex::new(None);

struct SessionLease {
    sess: Option<VerifierSession>,
    handle: Option<u64>,
}

impl Drop for SessionLease {
    fn drop(&mut self) {
        if let Some(mut s) = self.sess.take() {
            s.reset_to_base();
            if let Some(id) = self.handle {
                session::restore(id, s);
            } else if let Ok(mut slot) = CACHED_SESSION.lock() {
                *slot = Some(s);
            }
        }
    }
}

struct DriverReq {
    cmd: String,
    foundation_ndjson: Option<String>,
    withhold: Vec<String>,
    lift_targets: Vec<String>,
    lift_out_path: Option<String>,
    sources: Vec<String>,
    inline_sources: Vec<String>,
    challenge_ndjson: Option<String>,
    comparator_json: Option<String>,
    oracle_oleans: Vec<String>,
    check_withheld_equiv: bool,
    session_id: Option<u64>,
    allowed_axioms: Option<Vec<String>>,
}

/// Executes a UTF-8 JSON command (`"check"`, `"verify"`, `"lift"`, or `"stubgen"`)
/// and returns a UTF-8 JSON response.
pub fn run_json_cmd(req_json: &str) -> String {
    match run_inner(req_json) {
        Ok(json) => json,
        Err(err) => format!(
            "{{\"ok\":false,\"error_kind\":{},\"error\":{}}}",
            session::json_str(if err.contains("session") {
                "engine_internal"
            } else if err.starts_with("policy_violation:") {
                "policy_violation"
            } else if err.starts_with("missing_import:")
                || err.contains("reading Python module")
                || err.contains("foundation load error")
            {
                "missing_import"
            } else {
                "proof_rejected"
            }),
            session::json_str(&err)
        ),
    }
}

fn parse_req(req_json: &str) -> Result<DriverReq, String> {
    let mut scratch = Vec::with_capacity(128);
    let mut cur = JsonCursor::new(req_json.as_bytes(), &mut scratch);
    let mut req = DriverReq {
        cmd: "verify".to_owned(),
        foundation_ndjson: None,
        withhold: Vec::new(),
        lift_targets: Vec::new(),
        lift_out_path: None,
        sources: Vec::new(),
        inline_sources: Vec::new(),
        challenge_ndjson: None,
        comparator_json: None,
        oracle_oleans: Vec::new(),
        check_withheld_equiv: false,
        session_id: None,
        allowed_axioms: None,
    };
    cur.read_object(|k, c| match k {
        "cmd" => {
            req.cmd = c.read_str()?.as_str().to_owned();
            Ok(())
        }
        "base" | "foundation_ndjson" => {
            if req_json.contains(r#""base":null"#) {
                c.skip_value()
            } else {
                let value = c.read_str()?.as_str().to_owned();
                if value != "core" {
                    req.foundation_ndjson = Some(value);
                }
                Ok(())
            }
        }
        "withhold" => c.read_array(|c2| {
            req.withhold.push(c2.read_str()?.as_str().to_owned());
            Ok(())
        }),
        "lift_targets" => c.read_array(|c2| {
            req.lift_targets.push(c2.read_str()?.as_str().to_owned());
            Ok(())
        }),
        "lift_out_path" => {
            req.lift_out_path = Some(c.read_str()?.as_str().to_owned());
            Ok(())
        }
        "sources" => c.read_array(|c2| {
            req.sources.push(c2.read_str()?.as_str().to_owned());
            Ok(())
        }),
        "inline_sources" => c.read_array(|c2| {
            req.inline_sources.push(c2.read_str()?.as_str().to_owned());
            Ok(())
        }),
        "challenge_ndjson" => {
            req.challenge_ndjson = Some(c.read_str()?.as_str().to_owned());
            Ok(())
        }
        "comparator_json" => {
            req.comparator_json = Some(c.read_str()?.as_str().to_owned());
            Ok(())
        }
        "oracle_oleans" => c.read_array(|c2| {
            req.oracle_oleans.push(c2.read_str()?.as_str().to_owned());
            Ok(())
        }),
        "allowed_axioms" => {
            req.allowed_axioms = Some(Vec::new());
            c.read_array(|c2| {
                req.allowed_axioms
                    .as_mut()
                    .unwrap()
                    .push(c2.read_str()?.as_str().to_owned());
                Ok(())
            })
        }
        "session_id" => {
            req.session_id = Some(c.read_u64()?);
            Ok(())
        }
        "check_withheld_equiv" => {
            req.check_withheld_equiv = c.read_bool()?;
            Ok(())
        }
        _ => c.skip_value(),
    })
    .map_err(|se: SerError| {
        format!(
            "malformed driver request JSON ({:?}): {se}",
            ErrorCode::InvalidSyntax
        )
    })?;
    Ok(req)
}

fn build_session(
    key: SessionKey,
    allowed_axioms: Option<Vec<String>>,
) -> Result<(VerifierSession, f64), String> {
    let t_load = Instant::now();
    let (mut env, extracted, base_axiom_names, const_axiom_masks) =
        if let Some(ref fpath) = key.foundation_ndjson {
            let b = load_ndjson_foundation_and_extract(Path::new(fpath), &key.withhold)
                .map_err(|e| format!("foundation load error: {e}"))?;
            (b.env, b.extracted, b.axiom_names, b.const_axiom_masks)
        } else {
            (
                crate::io::prelude::build_core_prelude()
                    .map_err(|e| format!("core prelude error: {e}"))?,
                Vec::new(),
                Vec::new(),
                HashMap::new(),
            )
        };
    let base_mark = env.checkpoint();
    let base_axioms_len = base_axiom_names.len();
    let sess = VerifierSession {
        key,
        env,
        base_mark,
        extracted,
        base_axiom_names,
        base_axioms_len,
        const_axiom_masks,
        allowed_axioms,
    };
    Ok((sess, t_load.elapsed().as_secs_f64() * 1000.0))
}

fn acquire_session(
    key: SessionKey,
    allowed_axioms: Option<Vec<String>>,
) -> Result<(SessionLease, bool, f64), String> {
    let t_load = Instant::now();
    if let Ok(mut guard) = CACHED_SESSION.lock()
        && let Some(cached) = guard.take()
    {
        if cached.key == key {
            let mut cached = cached;
            cached.allowed_axioms = allowed_axioms;
            let ms = t_load.elapsed().as_secs_f64() * 1000.0;
            return Ok((
                SessionLease {
                    sess: Some(cached),
                    handle: None,
                },
                true,
                ms,
            ));
        }
        drop(cached);
    }

    let (sess, load_ms) = build_session(key, allowed_axioms)?;
    Ok((
        SessionLease {
            sess: Some(sess),
            handle: None,
        },
        false,
        load_ms,
    ))
}

fn run_inner(req_json: &str) -> Result<String, String> {
    let req = parse_req(req_json)?;
    if req.cmd == "audit_claims" {
        return crate::io::claims::run_audit_claims(req_json);
    }
    if req.cmd == "verify_vectors" {
        return crate::io::vectors::run_verify_vectors(req_json);
    }
    let key = SessionKey {
        foundation_ndjson: req.foundation_ndjson.clone(),
        withhold: req.withhold.clone(),
    };
    if req.cmd == "session_open" {
        return session::open(build_session(key, req.allowed_axioms.clone())?.0);
    }
    if req.cmd == "session_close" {
        return session::close(req.session_id);
    }
    let (mut lease, session_hit, load_ms) = if let Some(id) = req.session_id {
        let sess = session::take(id)?;
        (
            SessionLease {
                sess: Some(sess),
                handle: Some(id),
            },
            true,
            0.0,
        )
    } else {
        acquire_session(key, req.allowed_axioms.clone())?
    };
    let s = lease.sess.as_mut().expect("active session");

    if req.cmd == "stubgen" {
        let t_stub = Instant::now();
        let pyi = generate_pyi_stubs(&s.env, &req.lift_targets);
        let stub_lines = pyi.lines().count();
        if let Some(ref out_path) = req.lift_out_path {
            if let Some(parent) = Path::new(out_path).parent() {
                let _ = fs::create_dir_all(parent);
            }
            fs::write(out_path, &pyi)
                .map_err(|e| format!("failed writing `.pyi` stubs `{out_path}`: {e}"))?;
        }
        let stub_ms = t_stub.elapsed().as_secs_f64() * 1000.0;
        return Ok(format!(
            "{{\"ok\":true,\"sessionHit\":{session_hit},\"stubLines\":{stub_lines},\"loadMs\":{load_ms:.2},\"stubMs\":{stub_ms:.2}}}"
        ));
    }

    let t_lift = Instant::now();
    let mut lifted_lines = 0usize;
    let mut lifted_decls = 0usize;
    if let Some(ref out_path) = req.lift_out_path {
        let to_lift: Vec<ExtractedDecl> = if req.lift_targets.is_empty() {
            s.extracted.clone()
        } else {
            s.extracted
                .iter()
                .filter(|d| {
                    let dn = format_name(&s.env.names, d.info.name);
                    req.lift_targets.iter().any(|t| t == &dn)
                })
                .cloned()
                .collect()
        };
        lifted_decls = to_lift.len();
        let py_code = lift_decls_to_python(&s.env, &to_lift);
        lifted_lines = py_code.lines().count();
        if let Some(parent) = Path::new(out_path).parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(out_path, py_code)
            .map_err(|e| format!("failed writing lifted Python `{out_path}`: {e}"))?;
    }
    let lift_ms = t_lift.elapsed().as_secs_f64() * 1000.0;

    if req.cmd == "lift" {
        return Ok(format!(
            "{{\"ok\":true,\"sessionHit\":{session_hit},\"liftedDecls\":{lifted_decls},\"liftedLines\":{lifted_lines},\"loadMs\":{load_ms:.2},\"liftMs\":{lift_ms:.2}}}"
        ));
    }

    let mode = if req.cmd == "check" {
        CompileMode::Check
    } else {
        CompileMode::Verify
    };
    let mut run_axiom_names = s.base_axiom_names.clone();
    let t_comp = Instant::now();
    let mut compiled_all = Vec::new();
    let mut compiled_decls_all = Vec::new();
    let mut has_todo_holes = false;
    for spath in &req.sources {
        let src = fs::read_to_string(spath)
            .map_err(|e| format!("failed reading Python module `{spath}`: {e}"))?;
        let rep = compile_module_in_session(
            &mut s.env,
            &mut s.const_axiom_masks,
            &mut run_axiom_names,
            &src,
            mode,
        )
        .map_err(|e| format!("{spath}: {e}"))?;
        has_todo_holes |= rep.has_todo_holes;
        compiled_all.extend(rep.compiled_constants);
        compiled_decls_all.extend(rep.compiled_decls);
    }
    for (idx, inline) in req.inline_sources.iter().enumerate() {
        let rep = compile_module_in_session(
            &mut s.env,
            &mut s.const_axiom_masks,
            &mut run_axiom_names,
            inline,
            mode,
        )
        .map_err(|e| format!("<inline_{idx}>: {e}"))?;
        has_todo_holes |= rep.has_todo_holes;
        compiled_all.extend(rep.compiled_constants);
        compiled_decls_all.extend(rep.compiled_decls);
    }
    if req.cmd != "check" {
        session::validate_allowed_axioms(
            s.allowed_axioms.as_ref(),
            req.allowed_axioms.as_ref(),
            &s.env.axiom_names(),
            &run_axiom_names,
        )?;
    }
    let compile_ms = t_comp.elapsed().as_secs_f64() * 1000.0;

    let mut audit_json = String::from("null");
    let mut audit_ms = 0.0;
    let mut overall_ok = true;
    if let (Some(chal_path), Some(comp_path)) = (&req.challenge_ndjson, &req.comparator_json) {
        let t_aud = Instant::now();
        let comp_bytes =
            fs::read(comp_path).map_err(|e| format!("failed reading `{comp_path}`: {e}"))?;
        let cfg = ComparatorConfig::from_json_bytes(&comp_bytes)
            .map_err(|e| format!("comparator config error: {e}"))?;
        let rep = audit_against_challenge_ndjson(
            Path::new(chal_path),
            &mut s.env,
            &run_axiom_names,
            &s.const_axiom_masks,
            &cfg,
        )
        .map_err(|e| format!("audit execution error: {e}"))?;
        audit_ms += t_aud.elapsed().as_secs_f64() * 1000.0;
        overall_ok &= rep.ok;

        let verified_arr = session::fmt_str_array(&rep.verified_theorems);
        let viol_arr = session::fmt_str_array(&rep.violations);
        let mut fp_entries = Vec::new();
        for (thm, axs) in &rep.axiom_footprints {
            fp_entries.push(format!(
                "{}:{}",
                session::json_str(thm),
                session::fmt_str_array(axs)
            ));
        }
        audit_json = format!(
            "{{\"ok\":{},\"verifiedTheorems\":{verified_arr},\"axiomFootprints\":{{{}}},\"violations\":{viol_arr}}}",
            if rep.ok { "true" } else { "false" },
            fp_entries.join(",")
        );
    }

    let mut olean_equiv_json = String::from("null");
    if !req.oracle_oleans.is_empty() || req.check_withheld_equiv {
        let t_eq = Instant::now();
        let olean_paths: Vec<PathBuf> = req.oracle_oleans.iter().map(PathBuf::from).collect();
        let withheld_slice: &[ExtractedDecl] = if req.check_withheld_equiv {
            &s.extracted
        } else {
            &[]
        };
        let eq_rep = audit_strict_olean_equivalence(
            &mut s.env,
            &olean_paths,
            withheld_slice,
            &compiled_decls_all,
        )
        .map_err(|e| format!(".olean strict equivalence error: {e}"))?;
        audit_ms += t_eq.elapsed().as_secs_f64() * 1000.0;
        overall_ok &= eq_rep.ok;

        let mut cert_strs = Vec::with_capacity(eq_rep.decl_certs.len());
        for c in &eq_rep.decl_certs {
            cert_strs.push(format!(
                "{{\"name\":{},\"kind\":{},\"typeDefEq\":{},\"valueDefEq\":{},\"typeAlphaEq\":{},\"valueAlphaEq\":{},\"exactExprIdEq\":{}}}",
                session::json_str(&c.name),
                session::json_str(&c.kind),
                c.type_def_eq,
                c.value_def_eq,
                c.type_alpha_eq,
                c.value_alpha_eq,
                c.exact_expr_id_eq
            ));
        }
        olean_equiv_json = format!(
            "{{\"ok\":{},\"verifiedBinaryOleanDecls\":{},\"declCerts\":[{}],\"violations\":{}}}",
            eq_rep.ok,
            session::fmt_str_array(&eq_rep.verified_binary_olean_decls),
            cert_strs.join(","),
            session::fmt_str_array(&eq_rep.violations)
        );
    }

    Ok(format!(
        "{{\"ok\":{},\"sessionHit\":{session_hit},\"hasTodoHoles\":{has_todo_holes},\"compiledConstants\":{},\"liftedDecls\":{lifted_decls},\"liftedLines\":{lifted_lines},\"loadMs\":{load_ms:.2},\"liftMs\":{lift_ms:.2},\"compileMs\":{compile_ms:.2},\"auditMs\":{audit_ms:.2},\"audit\":{audit_json},\"oleanEquiv\":{olean_equiv_json}}}",
        if overall_ok { "true" } else { "false" },
        session::fmt_str_array(&compiled_all)
    ))
}
