// SPDX-License-Identifier: BSD-2-Clause

use flexser::{Error as SerError, ErrorCode, JsonCursor};

pub(super) struct DriverReq {
    pub(super) cmd: String,
    pub(super) foundation_ndjson: Option<String>,
    pub(super) withhold: Vec<String>,
    pub(super) lift_targets: Vec<String>,
    pub(super) lift_out_path: Option<String>,
    pub(super) sources: Vec<String>,
    pub(super) inline_sources: Vec<String>,
    pub(super) challenge_ndjson: Option<String>,
    pub(super) comparator_json: Option<String>,
    pub(super) oracle_oleans: Vec<String>,
    pub(super) check_withheld_equiv: bool,
    pub(super) session_id: Option<u64>,
    pub(super) allowed_axioms: Option<Vec<String>>,
    pub(super) jobs: usize,
    pub(super) require: Vec<String>,
    pub(super) olean_roots: Vec<String>,
}

pub(super) fn parse_req(req_json: &str) -> Result<DriverReq, String> {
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
        jobs: 1,
        require: Vec::new(),
        olean_roots: Vec::new(),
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
        "require" => c.read_array(|c2| {
            req.require.push(c2.read_str()?.as_str().to_owned());
            Ok(())
        }),
        "jobs" => {
            req.jobs = c.read_u64()? as usize;
            Ok(())
        }
        "olean_roots" => c.read_array(|c2| {
            req.olean_roots.push(c2.read_str()?.as_str().to_owned());
            Ok(())
        }),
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
