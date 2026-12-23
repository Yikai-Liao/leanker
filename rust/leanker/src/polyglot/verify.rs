// SPDX-License-Identifier: BSD-2-Clause

use super::{extract, hash::sha256, ir};
use flexser::JsonCursor;

fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn vc_source(params: &str, hypotheses: &[String], conclusions: &[String]) -> String {
    let mut vcs = String::new();
    let solver_args = hypotheses.join(", ");
    let proof_params = hypotheses
        .iter()
        .enumerate()
        .map(|(i, hypothesis)| format!("_entry_{i}: {hypothesis}"))
        .collect::<Vec<_>>();
    let all_params = if proof_params.is_empty() {
        params.to_owned()
    } else if params.is_empty() {
        proof_params.join(", ")
    } else {
        format!("{params}, {}", proof_params.join(", "))
    };
    for (i, conclusion) in conclusions.iter().enumerate() {
        vcs.push_str(&format!(
            "@lk.theorem\ndef vc_{i}({all_params}) -> lk.Proof:\n"
        ));
        for (_j, hypothesis) in hypotheses.iter().enumerate() {
            vcs.push_str(&format!("    lk.given({hypothesis})\n"));
        }
        vcs.push_str(&format!(
            "    lk.ensures({conclusion})\n    return lk.qed({conclusion}, by=lk.omega({solver_args}))\n\n"
        ));
    }
    vcs
}

fn proves_entry_only_bound(
    entry: &[String],
    obligation: &str,
    params: &str,
    artifact: &str,
) -> bool {
    if prove_vcs(&vc_source(params, entry, &["(0 == 0)".into()]), artifact).is_err() {
        return false;
    }
    let normalized = obligation.replace(' ', "");
    entry.iter().any(|guard| {
        let guard = guard.replace(' ', "");
        if let Some((param, max)) = normalized
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .and_then(|s| s.split_once("<="))
        {
            if let Ok(max) = max.parse::<u128>() {
                return guard
                    .strip_prefix('(')
                    .and_then(|s| s.strip_suffix(')'))
                    .and_then(|s| s.split_once("<="))
                    .is_some_and(|(p, bound)| {
                        p == param && bound.parse::<u128>().is_ok_and(|n| n <= max)
                    });
            }
        }
        false
    })
}
fn prove_vcs(vcs: &str, artifact_hash: &str) -> Result<String, String> {
    let mut env = crate::io::prelude::build_core_prelude()?;
    let report = crate::lang::compile_module(&mut env, vcs).map_err(|e| e.to_string())?;
    if report.has_todo_holes || report.compiled_decls.is_empty() || !env.axiom_names().is_empty() {
        return Err("uncertified VC compilation".into());
    }
    let vc_hash = sha256(vcs);
    let mut ref_env = crate::io::prelude::build_core_prelude()?;
    let names: Vec<_> = (0..report.compiled_decls.len())
        .map(|i| {
            let name = format!("polyglot_{artifact_hash}_{vc_hash}_{i}");
            let id = crate::syntax::intern_dotted_name(&mut env.names, &name);
            (name, id)
        })
        .collect();
    ref_env.names = env.names.clone();
    ref_env.levels = env.levels.clone();
    ref_env.exprs = env.exprs.clone();
    let mut goals = stria::FlatSet::new();
    let mut theorem = String::new();
    for (d, (name, id)) in report.compiled_decls.iter().zip(names) {
        if !d.is_theorem {
            return Err("expected VC theorem".into());
        }
        crate::add_decl_checked(
            &mut ref_env,
            crate::ConstantInfo {
                name: id,
                level_params: d.level_params.clone(),
                ty: d.ty,
                safety: crate::Safety::Safe,
                order_id: 0,
                kind: crate::DeclKind::Axiom,
            },
        )?;
        goals.insert(id);
        crate::add_theorem_checked(&mut env, id, d.level_params.clone(), d.ty, d.value)?;
        theorem = name;
    }
    crate::ClaimSet::from_checked_env(ref_env, goals, crate::CheckOptions::default())
        .and_then(|claims| claims.verify_env(&env))
        .map_err(|e| e.to_string())?;
    Ok(theorem)
}

/// Verify one exact artifact. Parsing errors return `Err` and failed proofs return a denial receipt.
/// Caller-supplied PrimIR is unauthenticated and never establishes source/compiler correspondence or guard-elision authority.
pub fn verify_json(request: &str) -> Result<String, String> {
    let mut scratch = Vec::new();
    let mut cur = JsonCursor::new(request.as_bytes(), &mut scratch);
    let mut source = String::new();
    let mut language = String::new();
    let mut assurance = "prove".to_owned();
    let mut primir = None;
    cur.read_object(|k, c| {
        match k {
            "source" => source = c.read_str()?.as_str().into(),
            "language" => language = c.read_str()?.as_str().into(),
            "assurance_level" => assurance = c.read_str()?.as_str().into(),
            "primir_json" => primir = Some(c.read_str()?.as_str().to_owned()),
            _ => return c.skip_value(),
        }
        Ok(())
    })
    .map_err(|e| format!("malformed polyglot request: {e}"))?;
    if !["prove", "instance", "concolic"].contains(&assurance.as_str()) {
        return Err("unsupported assurance level".into());
    }
    let mut extracted = extract::parse(&source, &language)?;
    if let Some(json) = &primir {
        if language != "python" {
            return Err("PrimIR requires Python source".into());
        }
        ir::extract(json, &mut extracted)?;
    }
    let params = extracted
        .params
        .iter()
        .map(|(n, t)| format!("{n}: {t}"))
        .collect::<Vec<_>>()
        .join(", ");
    let source_hash = sha256(&source);
    let mut diagnostics = Vec::new();
    let mut admitted = false;
    let mut theorem = String::new();
    let mut internal_guards_redundant = false;
    let entry_hypotheses = extracted.entry_guards.clone();

    if assurance == "prove" {
        let hypotheses = extracted
            .requires
            .iter()
            .chain(&extracted.entry_guards)
            .cloned()
            .collect::<Vec<_>>();
        let contract_vcs = vc_source(&params, &hypotheses, &extracted.ensures);
        match prove_vcs(&contract_vcs, &source_hash) {
            Ok(name) => {
                theorem = name;
                admitted = true;
            }
            Err(e) => diagnostics.push(format!("VC proof rejected: {e}")),
        }

        if primir.is_some() {
            if !extracted.param_width_obligations.is_empty() {
                let width_ok = extracted.param_width_obligations.iter().all(|obligation| {
                    proves_entry_only_bound(&entry_hypotheses, obligation, &params, &source_hash)
                });
                if !width_ok {
                    diagnostics
                        .push("PrimIR parameter width bounds not proved by entry guards".into());
                    admitted = false;
                }
            }
            if admitted
                && extracted.entry_guards.len() == 1
                && !extracted.dominated_internal_guards.is_empty()
            {
                let internal_ok = extracted
                    .dominated_internal_guards
                    .iter()
                    .all(|obligation| {
                        let compact = obligation.replace(' ', "");
                        if let Some((param, max)) = compact
                            .strip_prefix("((")
                            .and_then(|s| s.split_once("+1)<="))
                            .and_then(|(p, m)| m.strip_suffix(')').map(|m| (p, m)))
                        {
                            let Ok(max) = max.parse::<u128>() else {
                                return false;
                            };
                            let target = format!("({param} <= {})", max.saturating_sub(1));
                            entry_hypotheses
                                .iter()
                                .any(|guard| guard.replace(' ', "") == target.replace(' ', ""))
                        } else {
                            proves_entry_only_bound(
                                &entry_hypotheses,
                                obligation,
                                &params,
                                &source_hash,
                            )
                        }
                    });
                if internal_ok {
                    internal_guards_redundant = true;
                } else {
                    admitted = false;
                    diagnostics.push(
                        "Internal guard redundancy was not established from entry guards alone"
                            .into(),
                    );
                }
            }
        }
    } else {
        diagnostics
            .push("Concrete execution evidence is not implemented for this assurance level".into());
    }

    let correspondence_tier = if primir.is_some() {
        "caller_supplied_primir_unauthenticated"
    } else {
        "surface_source_unverified"
    };
    let caveats = [
        "Extractor correspondence, machine overflow, and compiler correctness are outside the kernel TCB",
        if primir.is_some() {
            "Caller-supplied PrimIR is unauthenticated and cannot authorize guard elision"
        } else {
            "Surface source extraction cannot authorize guard elision"
        },
    ];
    let all_guards = extracted
        .guards
        .iter()
        .map(|s| quote(s))
        .collect::<Vec<_>>()
        .join(",");
    let entry_guards = extracted
        .entry_guards
        .iter()
        .map(|s| quote(s))
        .collect::<Vec<_>>()
        .join(",");
    let internal_guards = extracted
        .dominated_internal_guards
        .iter()
        .map(|s| quote(s))
        .collect::<Vec<_>>()
        .join(",");
    let diag = diagnostics
        .iter()
        .map(|s| quote(s))
        .collect::<Vec<_>>()
        .join(",");
    let caveat = caveats
        .iter()
        .map(|s| quote(s))
        .collect::<Vec<_>>()
        .join(",");
    let ir_hash = primir
        .as_ref()
        .map(|s| quote(&sha256(s)))
        .unwrap_or_else(|| "null".into());
    let vc_hash = quote(&sha256(&vc_source(
        &params,
        &extracted.requires,
        &extracted.ensures,
    )));
    Ok(format!(
        "{{\"ok\":true,\"source_sha256\":{},\"ir_sha256\":{ir_hash},\"extractor_version\":\"leanker-polyglot-0.1\",\"vc_sha256\":{vc_hash},\"assurance_level\":{},\"kernel_admitted\":{admitted},\"theorem_name\":{},\"correspondence_tier\":\"{correspondence_tier}\",\"guard_elision_authorized\":false,\"entry_guards\":[{entry_guards}],\"dominated_internal_guards\":[{internal_guards}],\"internal_guards_redundant\":{internal_guards_redundant},\"guards\":[{all_guards}],\"caveats\":[{caveat}],\"diagnostics\":[{diag}]}}",
        quote(&source_hash),
        quote(&assurance),
        quote(&theorem),
    ))
}
