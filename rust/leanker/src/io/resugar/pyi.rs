// SPDX-License-Identifier: BSD-2-Clause

//! Typed Python stub generation for resugared declarations.

use std::collections::HashSet;
use std::fmt::Write as _;

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::io::mangle::encode_name;
use crate::io::resugar::{escape_docstring, sanitize_py_ident};
use crate::syntax::theory::Environment;
use crate::syntax::{LEVEL_ZERO, NameId, format_name, lookup_dotted_name};

/// Generates `# pyright: strict`-valid `.pyi` declaration stubs from `ConstantInfo` + `DeclSigMeta`.
pub fn generate_pyi_stubs(env: &Environment, targets: &[String]) -> String {
    let mut out = String::from(
        "# SPDX-License-Identifier: BSD-2-Clause\n# pyright: strict\nfrom __future__ import annotations\n\nimport leanker as lk\n\n",
    );
    let names_to_emit: Vec<String> = if targets.is_empty() {
        env.axiom_names()
    } else {
        targets.to_vec()
    };
    for raw in &names_to_emit {
        let Some(nid) = lookup_dotted_name(&env.names, raw) else {
            continue;
        };
        let Some(info) = env.get(nid) else {
            continue;
        };
        let ident = sanitize_py_ident(&encode_name(&env.names, nid), 0, &mut HashSet::new());
        let (params, ret_ty) = collect_stub_params(env, nid, info.ty);
        let _ = writeln!(
            out,
            "def {ident}({}) -> {ret_ty}:\n    \"\"\"Lean constant `{}`.\"\"\"\n    ...\n",
            params.join(", "),
            escape_docstring(raw)
        );
    }
    out
}

pub(super) fn collect_stub_params(
    env: &Environment,
    nid: NameId,
    mut ty: ExprId,
) -> (Vec<String>, String) {
    let meta = env.get_sig_meta(nid);
    let mut used = HashSet::new();
    let mut out = Vec::new();
    let mut idx = 0usize;
    while let ExprKind::Pi(p_name, p_bi, _dom, body) = env.exprs.kind(ty) {
        let ExprKind::Pi(_, _, dom, _) = env.exprs.kind(ty) else {
            unreachable!()
        };
        let (nm_id, bi) = meta
            .and_then(|m| m.params.get(idx).copied())
            .map_or((p_name, p_bi), |pm| (pm.name, pm.bi));
        let raw = if nm_id != 0 {
            format_name(&env.names, nm_id)
        } else {
            format!("arg_{idx}")
        };
        let py_nm = sanitize_py_ident(&raw, idx, &mut used);
        let ann = if bi == BinderInfo::Default {
            stub_type(env, dom, false)
        } else {
            "object".to_owned()
        };
        out.push(format!("{py_nm}: {ann} = ..."));
        ty = body;
        idx += 1;
    }
    (out, stub_type(env, ty, true))
}

fn stub_type(env: &Environment, ty: ExprId, proposition: bool) -> String {
    match env.exprs.kind(ty) {
        ExprKind::Sort(LEVEL_ZERO) => "lk.Prop".into(),
        ExprKind::Sort(_) => "type".into(),
        ExprKind::Const(n, _) => match format_name(&env.names, n).as_str() {
            "Nat" => "lk.Nat",
            "Int" => "lk.Int",
            "Rat" => "lk.Rat",
            "Real" => "lk.Real",
            "Complex" => "lk.Complex",
            "Bool" => "bool",
            "Eq" | "And" | "Or" | "Not" => "lk.Proof",
            _ if proposition => "lk.Proof",
            _ => "object",
        }
        .into(),
        ExprKind::App(head, _) if matches!(env.exprs.kind(head), ExprKind::Const(n, _) if matches!(format_name(&env.names, n).as_str(), "Eq" | "And" | "Or" | "Not")) => {
            "lk.Proof".into()
        }
        _ => if proposition { "lk.Proof" } else { "object" }.into(),
    }
}
