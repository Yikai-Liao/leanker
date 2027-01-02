// SPDX-License-Identifier: BSD-2-Clause

use std::collections::HashSet;
use std::path::PathBuf;

use flexser::{Error, ErrorCode, JsonCursor};

pub(super) struct DriverReq {
    pub(super) cmd: String,
    pub(super) base: Option<String>,
    pub(super) sources: Vec<String>,
    pub(super) output: Option<String>,
    pub(super) imports: Option<Vec<String>>,
    pub(super) against: Option<String>,
    pub(super) candidate: Vec<String>,
    pub(super) session_id: Option<u64>,
    pub(super) allowed_axioms: Option<Vec<String>>,
    pub(super) jobs: usize,
    pub(super) require: Vec<String>,
    pub(super) olean_roots: Vec<PathBuf>,
}

fn strings(c: &mut JsonCursor<'_, '_>, items: &mut Vec<String>) -> flexser::Result<()> {
    c.read_array(|e| {
        items.push(e.read_str()?.as_str().to_owned());
        Ok(())
    })
}

pub(super) fn parse_req(json: &str) -> Result<DriverReq, String> {
    let mut scratch = Vec::new();
    let mut cur = JsonCursor::new(json.as_bytes(), &mut scratch);
    let mut fields = HashSet::new();
    let mut roots = Vec::new();
    let mut req = DriverReq {
        cmd: "verify".to_owned(),
        base: None,
        sources: Vec::new(),
        output: None,
        imports: None,
        against: None,
        candidate: Vec::new(),
        session_id: None,
        allowed_axioms: None,
        jobs: 1,
        require: Vec::new(),
        olean_roots: Vec::new(),
    };
    let error = |e| format!("unsupported_format: malformed driver request JSON: {e}");
    cur.read_object(|key, c| {
        if !fields.insert(key.to_owned()) {
            return Err(Error::new(ErrorCode::InvalidSyntax, c.position()));
        }
        match key {
            "cmd" => req.cmd = c.read_str()?.as_str().to_owned(),
            "base" if c.peek_ws()? == b'n' => c.read_null()?,
            "base" => req.base = Some(c.read_str()?.as_str().to_owned()),
            "against" => req.against = Some(c.read_str()?.as_str().to_owned()),
            "candidate" if c.peek_ws()? == b'[' => strings(c, &mut req.candidate)?,
            "candidate" => req.candidate.push(c.read_str()?.as_str().to_owned()),
            "sources" => strings(c, &mut req.sources)?,
            "output" => req.output = Some(c.read_str()?.as_str().to_owned()),
            "imports" => strings(c, req.imports.insert(Vec::new()))?,
            "allowed_axioms" => strings(c, req.allowed_axioms.insert(Vec::new()))?,
            "require" => strings(c, &mut req.require)?,
            "olean_roots" => strings(c, &mut roots)?,
            "jobs" => {
                req.jobs = usize::try_from(c.read_u64()?)
                    .map_err(|_| Error::new(ErrorCode::InvalidSyntax, c.position()))?
            }
            "session_id" => req.session_id = Some(c.read_u64()?),
            _ => c.skip_value()?,
        }
        Ok(())
    })
    .map_err(error)?;
    cur.finish().map_err(error)?;
    let allowed: &[&str] = match req.cmd.as_str() {
        "check" | "verify" => &[
            "sources",
            "session_id",
            "allowed_axioms",
            "require",
            "jobs",
            "olean_roots",
        ],
        "export_olean" => &[
            "sources",
            "output",
            "imports",
            "session_id",
            "allowed_axioms",
            "require",
            "jobs",
            "olean_roots",
        ],
        "audit_claims" => &[
            "against",
            "candidate",
            "session_id",
            "allowed_axioms",
            "require",
            "jobs",
            "olean_roots",
        ],
        "session_open" => &["base", "allowed_axioms", "jobs", "olean_roots"],
        "session_close" => &["session_id"],
        _ => {
            return Err(format!(
                "unsupported_format: unsupported command {}",
                req.cmd
            ));
        }
    };
    if let Some(field) = fields
        .iter()
        .find(|k| *k != "cmd" && !allowed.contains(&k.as_str()))
    {
        return Err(format!(
            "unsupported_format: unsupported field {field} for {}",
            req.cmd
        ));
    }
    req.olean_roots = roots.into_iter().map(PathBuf::from).collect();
    Ok(req)
}
