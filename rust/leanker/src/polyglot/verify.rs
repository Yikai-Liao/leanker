// SPDX-License-Identifier: BSD-2-Clause

use super::{extract, hash::sha256, ir};
use flexser::JsonCursor;

pub(super) fn quote(s: &str) -> String {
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

pub(super) fn vc_source(
    params: &str,
    hypotheses: &[String],
    conclusions: &[String],
    proof: &str,
) -> String {
    let mut vcs = String::new();
    for (i, conclusion) in conclusions.iter().enumerate() {
        vcs.push_str(&format!("@lk.theorem\ndef vc_{i}({params}) -> lk.Proof:\n"));
        for (j, hypothesis) in hypotheses.iter().enumerate() {
            vcs.push_str(&format!("    lk.given(h{j}=({hypothesis}))\n"));
        }
        vcs.push_str(&format!(
            "    lk.ensures({conclusion})\n    return {proof}\n\n"
        ));
    }
    vcs
}

pub(super) fn prove_vcs(
    prelude: &crate::Environment,
    vcs: &str,
    artifact_hash: &str,
) -> Result<String, String> {
    let mut env = prelude.clone();
    let report = crate::lang::compile_module(&mut env, vcs).map_err(|e| e.to_string())?;
    if report.has_todo_holes || report.compiled_decls.is_empty() || !env.axiom_names().is_empty() {
        return Err("uncertified VC compilation".into());
    }
    let vc_hash = sha256(vcs);
    let mut ref_env = prelude.clone();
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
    let entry = &extracted.entry_guards;
    let hypotheses = extracted
        .requires
        .iter()
        .chain(entry)
        .cloned()
        .collect::<Vec<_>>();
    let contract = vc_source(&params, &hypotheses, &extracted.ensures, "lk.qed()");
    // Ask omega directly for widths. Trying simp first can compare unrelated
    // inequalities by unfolding subtraction all the way to the machine limit.
    let widths = vc_source(
        &params,
        entry,
        &extracted.param_width_obligations,
        "lk.qed(by=lk.omega())",
    );
    let internal = vc_source(
        &params,
        entry,
        &extracted.dominated_internal_guards,
        "lk.qed()",
    );
    let vc_hash = quote(&sha256(&format!("{contract}{widths}{internal}")));

    if assurance == "prove" {
        // No batch can see the declarations or hypotheses of another.
        let prelude = crate::io::prelude::build_core_prelude()?;
        match prove_vcs(&prelude, &contract, &source_hash) {
            Ok(name) => {
                theorem = name;
                admitted = true;
            }
            Err(e) => diagnostics.push(format!("VC proof rejected: {e}")),
        }

        if !widths.is_empty() && prove_vcs(&prelude, &widths, &source_hash).is_err() {
            diagnostics.push("PrimIR parameter width bounds not proved by entry guards".into());
            admitted = false;
        }
        if admitted && !internal.is_empty() {
            internal_guards_redundant = prove_vcs(&prelude, &internal, &source_hash).is_ok();
            if !internal_guards_redundant {
                admitted = false;
                diagnostics.push(
                    "Internal guard redundancy was not established from entry guards alone".into(),
                );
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
    Ok(format!(
        "{{\"ok\":true,\"source_sha256\":{},\"ir_sha256\":{ir_hash},\"extractor_version\":\"leanker-polyglot-0.1\",\"vc_sha256\":{vc_hash},\"assurance_level\":{},\"kernel_admitted\":{admitted},\"theorem_name\":{},\"correspondence_tier\":\"{correspondence_tier}\",\"guard_elision_authorized\":false,\"entry_guards\":[{entry_guards}],\"dominated_internal_guards\":[{internal_guards}],\"internal_guards_redundant\":{internal_guards_redundant},\"guards\":[{all_guards}],\"caveats\":[{caveat}],\"diagnostics\":[{diag}]}}",
        quote(&source_hash),
        quote(&assurance),
        quote(&theorem),
    ))
}
