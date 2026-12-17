// SPDX-License-Identifier: BSD-2-Clause

use crate::{
    env::{DeclKind, Safety},
    io::{
        equiv::{Xfer, def_eq_typed},
        lift::load_ndjson_foundation_and_extract,
        prelude::build_core_prelude,
    },
    lang::{CompileMode, compile_module_in_session},
    syntax::intern_dotted_name,
};
use flexser::{Error as SerError, ErrorCode, JsonCursor};
use std::{
    collections::{HashMap, HashSet},
    fs,
};

/// Audits candidate declarations against a separately compiled specification.
pub fn run_audit_claims(req_json: &str) -> Result<String, String> {
    let (mut against, mut candidates, mut require, mut allowed, mut base) =
        (String::new(), Vec::new(), Vec::new(), Vec::new(), None);
    let mut scratch = Vec::new();
    let mut cur = JsonCursor::new(req_json.as_bytes(), &mut scratch);
    cur.read_object(|k, c| match k {
        "base" | "foundation_ndjson" => {
            base = Some(c.read_str()?.as_str().to_owned());
            Ok(())
        }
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
        _ => c.skip_value(),
    })
    .map_err(|e: SerError| {
        format!(
            "malformed driver request JSON ({:?}): {e}",
            ErrorCode::InvalidSyntax
        )
    })?;
    if against.is_empty() || candidates.is_empty() {
        return Err("policy_violation: against and candidate are required".into());
    }
    let compile = |env: &mut _,
                   masks: &mut HashMap<_, _>,
                   axioms: &mut Vec<_>,
                   path: &str,
                   mode|
     -> Result<_, String> {
        let src = fs::read_to_string(path).map_err(|e| format!("missing_import: {path}: {e}"))?;
        compile_module_in_session(env, masks, axioms, &src, mode)
            .map_err(|e| format!("{path}: {e}"))
    };
    let mut spec = if let Some(ref fpath) = base.as_ref().filter(|p| !p.is_empty() && *p != "core")
    {
        load_ndjson_foundation_and_extract(std::path::Path::new(fpath), &[])
            .map_err(|e| format!("foundation load error: {e}"))?
            .env
    } else {
        build_core_prelude()?
    };
    let (mut sm, mut sa) = (HashMap::new(), Vec::new());
    let spec_rep = compile(&mut spec, &mut sm, &mut sa, &against, CompileMode::Check)?;
    if require.is_empty() {
        for decl in &spec_rep.compiled_decls {
            if spec
                .get(decl.name)
                .is_some_and(|d| matches!(d.kind, DeclKind::Theorem | DeclKind::Axiom))
            {
                require.push(decl.export_name.clone());
            }
        }
        if require.is_empty() {
            return Err("policy_violation: specification declares zero required theorems".into());
        }
    }
    let mut cand = if let Some(ref fpath) = base.as_ref().filter(|p| !p.is_empty() && *p != "core")
    {
        load_ndjson_foundation_and_extract(std::path::Path::new(fpath), &[])
            .map_err(|e| format!("foundation load error: {e}"))?
            .env
    } else {
        build_core_prelude()?
    };
    let (mut cm, mut ca) = (HashMap::new(), Vec::new());
    for path in &candidates {
        if compile(&mut cand, &mut cm, &mut ca, path, CompileMode::Verify)?.has_todo_holes {
            return Err("policy_violation: candidate contains todo holes".into());
        }
    }
    let axioms = cand.axiom_names();
    for ax in &axioms {
        if !allowed.contains(ax) {
            return Err(format!("policy_violation: unpermitted axiom {ax}"));
        }
    }
    for ax in &axioms {
        let sn = intern_dotted_name(&mut spec.names, ax);
        let cn = intern_dotted_name(&mut cand.names, ax);
        let oracle = spec.get(sn).cloned();
        let candidate = cand.get(cn).cloned();
        let pinned = match (oracle, candidate) {
            (Some(oracle), Some(candidate))
                if matches!(oracle.kind, DeclKind::Axiom)
                    && oracle.safety == Safety::Safe
                    && matches!(candidate.kind, DeclKind::Axiom)
                    && candidate.level_params.len() == oracle.level_params.len() =>
            {
                let mut x = Xfer {
                    src: &spec,
                    dst: &mut cand,
                    verified: HashSet::new(),
                    active: HashSet::new(),
                };
                x.expr(
                    oracle.ty,
                    (&oracle.level_params, &candidate.level_params),
                    &mut HashMap::new(),
                )
                .is_ok_and(|ty| def_eq_typed(x.dst, ty, candidate.ty))
            }
            _ => false,
        };
        if !pinned {
            return Err(format!(
                "policy_violation: axiom {ax} missing or changed type vs specification"
            ));
        }
    }
    let mut x = Xfer {
        src: &spec,
        dst: &mut cand,
        verified: HashSet::new(),
        active: HashSet::new(),
    };
    for target in &require {
        let sn = intern_dotted_name(&mut x.src.names.clone(), target);
        let oracle = x
            .src
            .get(sn)
            .cloned()
            .ok_or_else(|| format!("policy_violation: missing specification {target}"))?;
        let cn = intern_dotted_name(&mut x.dst.names, target);
        let solution = x
            .dst
            .get(cn)
            .cloned()
            .ok_or_else(|| format!("policy_violation: missing candidate {target}"))?;
        let def = matches!(oracle.kind, DeclKind::Def { .. });
        if solution.safety != Safety::Safe
            || !(if def {
                matches!(solution.kind, DeclKind::Def { .. })
            } else {
                matches!(solution.kind, DeclKind::Theorem)
            })
        {
            return Err(format!(
                "policy_violation: unsafe or wrong declaration kind for {target}"
            ));
        }
        let ty = x
            .expr(
                oracle.ty,
                (&oracle.level_params, &solution.level_params),
                &mut HashMap::new(),
            )
            .map_err(|e| format!("policy_violation: {target}: {e}"))?;
        if !def_eq_typed(x.dst, ty, solution.ty) {
            return Err(format!("policy_violation: statement mismatch for {target}"));
        }
    }
    let json = |v: &[String]| {
        v.iter()
            .map(|s| format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")))
            .collect::<Vec<_>>()
            .join(",")
    };
    Ok(format!(
        "{{\"ok\":true,\"verified_theorems\":[{}],\"axioms\":[{}]}}",
        json(&require),
        json(&axioms)
    ))
}
