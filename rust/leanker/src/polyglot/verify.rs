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

/// Verify one exact artifact. Parsing errors return `Err` and failed proofs return a denial receipt.
/// Receipts cover the extracted mathematical proposition. Source/compiler correspondence is unverified.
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
    let mut vcs = String::new();
    for (i, p) in extracted
        .ensures
        .iter()
        .chain(&extracted.guards)
        .enumerate()
    {
        vcs.push_str(&format!("@lk.theorem\ndef vc_{i}({params}) -> lk.Proof:\n"));
        for (j, h) in extracted.requires.iter().enumerate() {
            vcs.push_str(&format!("    lk.given(h{j}=({h}))\n"));
        }
        vcs.push_str(&format!("    lk.ensures({p})\n    return lk.qed()\n\n"));
    }
    let source_hash = sha256(&source);
    let vc_hash = sha256(&vcs);
    let ir_hash = primir
        .as_ref()
        .map(|s| quote(&sha256(s)))
        .unwrap_or_else(|| "null".into());
    let mut diagnostics = Vec::new();
    let correspondence_tier = if primir.is_some() {
        "formal_compiler_ir"
    } else {
        "surface_source_unverified"
    };
    let mut caveats = vec![
        "Extractor correspondence, machine overflow, and compiler correctness are outside the kernel TCB"
            .to_owned(),
    ];
    if primir.is_none() {
        caveats.push("Surface source extraction without a formal compiler IR (PrimIR) cannot authorize guard elision".into());
    }
    let mut admitted = false;
    let mut theorem = String::new();
    if assurance == "prove" {
        let mut env = crate::io::prelude::build_core_prelude()?;
        match crate::lang::compile_module(&mut env, &vcs) {
            Ok(report) => {
                if report.has_todo_holes
                    || report.compiled_decls.is_empty()
                    || !env.axiom_names().is_empty()
                {
                    return Err("uncertified VC compilation".into());
                }
                let mut ref_env = crate::io::prelude::build_core_prelude()?;
                let names: Vec<_> = (0..report.compiled_decls.len())
                    .map(|i| {
                        let name = format!("polyglot_{source_hash}_{vc_hash}_{i}");
                        let id = crate::syntax::intern_dotted_name(&mut env.names, &name);
                        (name, id)
                    })
                    .collect();
                // Share syntax IDs without copying candidate declarations into the reference.
                ref_env.names = env.names.clone();
                ref_env.levels = env.levels.clone();
                ref_env.exprs = env.exprs.clone();
                let mut goals = stria::FlatSet::new();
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
                    crate::add_theorem_checked(
                        &mut env,
                        id,
                        d.level_params.clone(),
                        d.ty,
                        d.value,
                    )?;
                    theorem = name;
                }
                crate::ClaimSet::from_checked_env(ref_env, goals, crate::CheckOptions::default())
                    .and_then(|claims| claims.verify_env(&env))
                    .map_err(|e| e.to_string())?;
                admitted = true;
            }
            Err(e) => diagnostics.push(format!("VC proof rejected: {e}")),
        }
    } else {
        diagnostics
            .push("Concrete execution evidence is not implemented for this assurance level".into());
    }
    let guards = extracted
        .guards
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
    let guard_elision_authorized = admitted
        && assurance == "prove"
        && primir.is_some()
        && correspondence_tier == "formal_compiler_ir"
        && !extracted.guards.is_empty()
        && diagnostics.is_empty();
    Ok(format!(
        "{{\"ok\":true,\"source_sha256\":{},\"ir_sha256\":{ir_hash},\"extractor_version\":\"leanker-polyglot-0.1\",\"vc_sha256\":{},\"assurance_level\":{},\"kernel_admitted\":{admitted},\"theorem_name\":{},\"correspondence_tier\":\"{correspondence_tier}\",\"guard_elision_authorized\":{},\"guards\":[{guards}],\"caveats\":[{caveat}],\"diagnostics\":[{diag}]}}",
        quote(&source_hash),
        quote(&vc_hash),
        quote(&assurance),
        quote(&theorem),
        guard_elision_authorized
    ))
}
