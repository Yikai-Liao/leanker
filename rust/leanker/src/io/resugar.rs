// SPDX-License-Identifier: BSD-2-Clause

//! Direct-on-`ExprArena` single-pass DAG resugarer and `# pyright: strict` `.pyi` stub generator.
//!
//! Operates directly over [`Environment`] and [`DeclSigMeta`] without constructing a secondary IR:
//! - Small structured declarations peel outer `(Pi, Lam)` telescopes using `DeclSigMeta` binder
//!   names and emit idiomatic Python 3.12+ `lk` (`def`, `lk.param`, `lk.requires`, `==`, `~`, `&`,
//!   `|`, `lk.implies`, `lk.forall`, `lambda`).
//! - Large tactic-expanded proof DAGs hoist shared `ExprId` nodes in strictly linear `O(|DAG|)`
//!   topological postorder, flatten unshared multi-argument `App` chains, fold logical connectives,
//!   and annotate the human signature from `DeclSigMeta`.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use crate::env::{DeclKind, Environment, ParamMeta, Reducibility};
use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::io::lift::ExtractedDecl;
use crate::io::mangle::encode_name;
use crate::level::{LevelArena, LevelData, LevelId, NameId};
use crate::syntax::{NatLit, format_name, lookup_dotted_name, nat_div_rem};

const STRUCTURED_NODE_CAP: usize = 96;

/// Decompiles extracted kernel declarations into resugared, lossless Python 3.12+ `lk` source.
pub fn lift_decls_resugared(env: &Environment, decls: &[ExtractedDecl]) -> String {
    let mut out = String::from(
        "# SPDX-License-Identifier: BSD-2-Clause\n# pyright: strict\nfrom __future__ import annotations\n\nfrom typing import Any\nimport leanker as lk\n\n",
    );
    for decl in decls {
        resugar_single_decl(env, decl, &mut out);
        out.push('\n');
    }
    out
}

/// Generates `# pyright: strict`-valid `.pyi` declaration stubs from `ConstantInfo` + `DeclSigMeta`.
pub fn generate_pyi_stubs(env: &Environment, targets: &[String]) -> String {
    let mut out = String::from(
        "# SPDX-License-Identifier: BSD-2-Clause\n# pyright: strict\nfrom __future__ import annotations\n\nfrom typing import Any\nimport leanker as lk\n\n",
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
        let params = collect_stub_params(env, nid, info.ty);
        let _ = writeln!(
            out,
            "def {ident}({}) -> Any:\n    \"\"\"Lean constant `{}`.\"\"\"\n    ...\n",
            params.join(", "),
            escape_docstring(raw)
        );
    }
    out
}

fn collect_stub_params(env: &Environment, nid: NameId, mut ty: ExprId) -> Vec<String> {
    let meta = env.get_sig_meta(nid);
    let mut used = HashSet::new();
    let mut out = Vec::new();
    let mut idx = 0usize;
    while let ExprKind::Pi(p_name, p_bi, _dom, body) = env.exprs.kind(ty) {
        let (nm_id, bi) = meta
            .and_then(|m| m.params.get(idx).copied())
            .map_or((p_name, p_bi), |pm| (pm.name, pm.bi));
        let raw = if nm_id != 0 {
            format_name(&env.names, nm_id)
        } else {
            format!("arg_{idx}")
        };
        let py_nm = sanitize_py_ident(&raw, idx, &mut used);
        let ann = match bi {
            BinderInfo::Default => "Any",
            BinderInfo::Implicit => "lk.Impl[Any]",
            BinderInfo::StrictImplicit => "lk.StrictImpl[Any]",
            BinderInfo::InstImplicit => "lk.Inst[Any]",
        };
        out.push(format!("{py_nm}: {ann} = ..."));
        ty = body;
        idx += 1;
    }
    out
}

fn resugar_single_decl(env: &Environment, decl: &ExtractedDecl, out: &mut String) {
    if try_resugar_structured_decl(env, decl, out).is_some() {
        return;
    }
    resugar_dag_decl(env, decl, out);
}

fn try_resugar_structured_decl(
    env: &Environment,
    decl: &ExtractedDecl,
    out: &mut String,
) -> Option<()> {
    let mut val = decl.value?;
    if !decl.info.level_params.is_empty() {
        return None;
    }
    let node_count = count_dag_nodes_bounded(env, &[decl.info.ty, val], STRUCTURED_NODE_CAP + 1);
    if node_count > STRUCTURED_NODE_CAP {
        return None;
    }

    let mut ty = decl.info.ty;
    let meta = env.get_sig_meta(decl.info.name);
    let mut used_names = HashSet::new();
    let fn_ident = encode_name(&env.names, decl.info.name);
    used_names.insert(fn_ident.clone());
    used_names.insert("lk".to_owned());
    used_names.insert("Any".to_owned());

    let mut scope_names: Vec<String> = Vec::new();
    let mut param_stmts: Vec<String> = Vec::new();
    let mut idx = 0usize;
    while let (ExprKind::Pi(pn, pbi, pdom, pbody), ExprKind::Lam(ln, lbi, ldom, lbody)) =
        (env.exprs.kind(ty), env.exprs.kind(val))
    {
        if pdom != ldom {
            break;
        }
        let pm = meta
            .and_then(|m| m.params.get(idx).copied())
            .unwrap_or(ParamMeta {
                name: if ln != 0 { ln } else { pn },
                bi: if pbi != BinderInfo::Default { pbi } else { lbi },
            });
        let dom_py = render_clean_expr(env, pdom, &scope_names, &mut used_names)?;
        let raw_nm = if pm.name != 0 {
            format_name(&env.names, pm.name)
        } else {
            format!("p_{idx}")
        };
        let py_nm = sanitize_py_ident(&raw_nm, idx, &mut used_names);
        let kw = match pm.bi {
            BinderInfo::Default => "",
            BinderInfo::Implicit => ", implicit=True",
            BinderInfo::StrictImplicit => ", strict_implicit=True",
            BinderInfo::InstImplicit => ", inst=True",
        };
        param_stmts.push(format!("    {py_nm} = lk.param({dom_py}{kw})"));
        scope_names.push(py_nm);
        ty = pbody;
        val = lbody;
        idx += 1;
    }

    let ty_py = render_clean_expr(env, ty, &scope_names, &mut used_names)?;
    let val_py = render_clean_expr(env, val, &scope_names, &mut used_names)?;
    let raw_name = format_name(&env.names, decl.info.name);

    match &decl.info.kind {
        DeclKind::Theorem => {
            let _ = writeln!(out, "@lk.theorem(export_name={})", py_escape_str(&raw_name));
        }
        DeclKind::Def { reducibility, .. } => {
            let red_s = fmt_reducibility(*reducibility);
            let _ = writeln!(
                out,
                "@lk._raw.def_decl(export_name={}, reducibility={red_s})",
                py_escape_str(&raw_name)
            );
        }
        _ => return None,
    }
    let _ = writeln!(out, "def {fn_ident}() -> Any:");
    for st in &param_stmts {
        let _ = writeln!(out, "{st}");
    }
    let _ = writeln!(out, "    assert {ty_py}, {val_py}");
    Some(())
}

fn render_clean_expr(
    env: &Environment,
    u: ExprId,
    scope: &[String],
    used: &mut HashSet<String>,
) -> Option<String> {
    match env.exprs.kind(u) {
        ExprKind::BVar(idx) => {
            let d = scope.len();
            if (idx as usize) < d {
                Some(scope[d - 1 - (idx as usize)].clone())
            } else {
                None
            }
        }
        ExprKind::FVar(_) => None,
        ExprKind::Sort(LevelArena::ZERO) => Some("lk.Prop".to_owned()),
        ExprKind::Sort(l) => Some(format!("lk._raw.sort({})", fmt_level(env, l))),
        ExprKind::NatVal(nid) => Some(format!(
            "lk._raw.nat_lit({})",
            fmt_nat_arg(env.exprs.nat(nid))
        )),
        ExprKind::StrVal(sid) => Some(format!(
            "lk._raw.str_lit({})",
            py_escape_str(env.exprs.string(sid))
        )),
        ExprKind::Const(name, sl) => {
            let nstr = py_escape_str(&format_name(&env.names, name));
            let lvls = env.exprs.level_slice(sl);
            if lvls.is_empty() {
                Some(format!("lk._raw.const({nstr})"))
            } else {
                let ls: Vec<String> = lvls.iter().map(|&l| fmt_level(env, l)).collect();
                Some(format!("lk._raw.const({nstr}, [{}])", ls.join(", ")))
            }
        }
        ExprKind::Proj(sname, idx, s) => {
            let ss = render_clean_expr(env, s, scope, used)?;
            Some(format!(
                "lk._raw.proj({}, {idx}, {ss})",
                py_escape_str(&format_name(&env.names, sname))
            ))
        }
        ExprKind::App(_, _) => {
            let mut args = Vec::new();
            let head = unfold_app_chain(env, u, &mut args);
            if let Some(op_s) = try_render_logical_app(env, head, &args, scope, used) {
                return Some(op_s);
            }
            let hs = render_clean_expr(env, head, scope, used)?;
            let mut out_args = Vec::with_capacity(args.len() + 1);
            out_args.push(hs);
            for a in args {
                out_args.push(render_clean_expr(env, a, scope, used)?);
            }
            Some(format!("lk._raw.app({})", out_args.join(", ")))
        }
        ExprKind::Pi(nm, bi, dom, body) => {
            let ds = render_clean_expr(env, dom, scope, used)?;
            if bi == BinderInfo::Default && env.exprs.loose_bvar_range(body) == 0 {
                let bs = render_clean_expr(env, body, scope, used)?;
                return Some(format!("lk.implies({ds}, {bs})"));
            }
            let raw = if nm != 0 {
                format_name(&env.names, nm)
            } else {
                format!("x_{}", scope.len())
            };
            let v = sanitize_py_ident(&raw, scope.len(), used);
            let mut inner_scope = scope.to_vec();
            inner_scope.push(v.clone());
            let bs = render_clean_expr(env, body, &inner_scope, used)?;
            match bi {
                BinderInfo::Default => Some(format!("lk.forall({ds}, lambda {v}: {bs})")),
                BinderInfo::Implicit => {
                    Some(format!("lk.forall({ds}, lambda {v}: {bs}, implicit=True)"))
                }
                BinderInfo::InstImplicit => {
                    Some(format!("lk.forall({ds}, lambda {v}: {bs}, inst=True)"))
                }
                BinderInfo::StrictImplicit => Some(format!(
                    "lk._raw.pi({}, \"strict\", {ds}, lambda {v}: {bs})",
                    py_escape_str(&v)
                )),
            }
        }
        ExprKind::Lam(nm, bi, dom, body) => {
            let ds = render_clean_expr(env, dom, scope, used)?;
            let raw = if nm != 0 {
                format_name(&env.names, nm)
            } else {
                format!("x_{}", scope.len())
            };
            let v = sanitize_py_ident(&raw, scope.len(), used);
            let mut inner_scope = scope.to_vec();
            inner_scope.push(v.clone());
            let bs = render_clean_expr(env, body, &inner_scope, used)?;
            Some(format!(
                "lk._raw.lam({}, {}, {ds}, lambda {v}: {bs})",
                py_escape_str(&v),
                bi_tag(bi)
            ))
        }
        ExprKind::Let(nm, ty, val, body) => {
            let ts = render_clean_expr(env, ty, scope, used)?;
            let vs = render_clean_expr(env, val, scope, used)?;
            let raw = if nm != 0 {
                format_name(&env.names, nm)
            } else {
                format!("let_{}", scope.len())
            };
            let v = sanitize_py_ident(&raw, scope.len(), used);
            let mut inner_scope = scope.to_vec();
            inner_scope.push(v.clone());
            let bs = render_clean_expr(env, body, &inner_scope, used)?;
            Some(format!(
                "lk._raw.let_({}, {ts}, {vs}, lambda {v}: {bs})",
                py_escape_str(&v)
            ))
        }
    }
}

fn try_render_logical_app(
    env: &Environment,
    head: ExprId,
    args: &[ExprId],
    scope: &[String],
    used: &mut HashSet<String>,
) -> Option<String> {
    let ExprKind::Const(cname, sl) = env.exprs.kind(head) else {
        return None;
    };
    let lvls = env.exprs.level_slice(sl);
    match (format_name(&env.names, cname).as_str(), args) {
        ("Not", [p]) if lvls.is_empty() => {
            Some(format!("(~{})", render_clean_expr(env, *p, scope, used)?))
        }
        ("And", [a, b]) if lvls.is_empty() => Some(format!(
            "({} & {})",
            render_clean_expr(env, *a, scope, used)?,
            render_clean_expr(env, *b, scope, used)?
        )),
        ("Or", [a, b]) if lvls.is_empty() => Some(format!(
            "({} | {})",
            render_clean_expr(env, *a, scope, used)?,
            render_clean_expr(env, *b, scope, used)?
        )),
        ("Eq", [_ty, a, b]) if !is_bare_lit(env, *a) => Some(format!(
            "({} == {})",
            render_clean_expr(env, *a, scope, used)?,
            render_clean_expr(env, *b, scope, used)?
        )),
        ("Ne", [_ty, a, b]) if !is_bare_lit(env, *a) => Some(format!(
            "({} != {})",
            render_clean_expr(env, *a, scope, used)?,
            render_clean_expr(env, *b, scope, used)?
        )),
        _ => None,
    }
}

fn is_bare_lit(env: &Environment, e: ExprId) -> bool {
    matches!(env.exprs.kind(e), ExprKind::NatVal(_) | ExprKind::StrVal(_))
}

fn resugar_dag_decl(env: &Environment, decl: &ExtractedDecl, out: &mut String) {
    let raw_name = format_name(&env.names, decl.info.name);
    let fn_ident = encode_name(&env.names, decl.info.name);
    let lvls_py: Vec<String> = decl
        .info
        .level_params
        .iter()
        .map(|&p| py_escape_str(&format_name(&env.names, p)))
        .collect();
    let lvls_list = format!("[{}]", lvls_py.join(", "));

    match &decl.info.kind {
        DeclKind::Theorem => {
            let _ = writeln!(
                out,
                "@lk.theorem(export_name={}, levels={lvls_list})",
                py_escape_str(&raw_name)
            );
        }
        DeclKind::Def { reducibility, .. } => {
            let _ = writeln!(
                out,
                "@lk._raw.def_decl(export_name={}, levels={lvls_list}, reducibility={})",
                py_escape_str(&raw_name),
                fmt_reducibility(*reducibility)
            );
        }
        _ => return,
    }
    let _ = writeln!(out, "def {fn_ident}() -> Any:");
    let sig_params = collect_stub_params(env, decl.info.name, decl.info.ty);
    if !sig_params.is_empty() {
        let _ = writeln!(
            out,
            "    \"\"\"Lean `{}` ({}).\"\"\"",
            escape_docstring(&raw_name),
            sig_params.join(", ")
        );
    }

    let mut roots = vec![decl.info.ty];
    if let Some(v) = decl.value {
        roots.push(v);
    }

    // Pass 1: count raw parent->child edges so we only flatten `App` spines whose intermediate
    // partial applications are single-use (`ref_counts[mid] == 1`).
    let mut state: HashMap<ExprId, u8> = HashMap::new();
    let mut postorder: Vec<ExprId> = Vec::new();
    let mut ref_counts: HashMap<ExprId, u32> = HashMap::new();
    for &r in &roots {
        *ref_counts.entry(r).or_insert(0) += 1;
    }
    let mut stack: Vec<(ExprId, bool)> = roots.iter().rev().map(|&r| (r, false)).collect();
    while let Some((u, done)) = stack.pop() {
        if done {
            state.insert(u, 2);
            postorder.push(u);
            continue;
        }
        if state.get(&u).copied().unwrap_or(0) != 0 {
            continue;
        }
        state.insert(u, 1);
        stack.push((u, true));
        for ch in raw_children(env, u).into_iter().rev() {
            *ref_counts.entry(ch).or_insert(0) += 1;
            if state.get(&ch).copied().unwrap_or(0) == 0 {
                stack.push((ch, false));
            }
        }
    }

    let mut spine_mid: HashSet<ExprId> = HashSet::new();
    for &u in &postorder {
        if spine_mid.contains(&u) {
            continue;
        }
        if let ExprKind::App(mut cur_f, _) = env.exprs.kind(u) {
            let mut n = 1usize;
            while ref_counts.get(&cur_f).copied().unwrap_or(0) == 1
                && let ExprKind::App(nf, _) = env.exprs.kind(cur_f)
                && n < 16
            {
                spine_mid.insert(cur_f);
                cur_f = nf;
                n += 1;
            }
        }
    }

    let mut table: HashMap<ExprId, (String, u32)> = HashMap::with_capacity(postorder.len());
    let mut tmp_idx = 0u32;
    for u in postorder {
        if spine_mid.contains(&u) {
            continue;
        }
        let refs = ref_counts.get(&u).copied().unwrap_or(1);
        let (py, d) = render_dag_node(env, u, &spine_mid, &table);
        let trivial = matches!(
            env.exprs.kind(u),
            ExprKind::BVar(_) | ExprKind::Sort(LevelArena::ZERO) | ExprKind::NatVal(_)
        ) || matches!(env.exprs.kind(u), ExprKind::Const(_, sl) if env.exprs.level_slice(sl).is_empty());
        if !trivial && (refs >= 2 || d >= 6) {
            let var = format!("_t{tmp_idx}");
            tmp_idx += 1;
            let _ = writeln!(out, "    {var} = {py}");
            table.insert(u, (var, 1));
        } else {
            table.insert(u, (py, d));
        }
    }

    let _ = writeln!(out, "    lk._raw.goal_type({})", table[&decl.info.ty].0);
    if let Some(v) = decl.value {
        let _ = writeln!(out, "    return {}", table[&v].0);
    } else {
        let _ = writeln!(out, "    return lk.todo()");
    }
}

fn render_dag_node(
    env: &Environment,
    u: ExprId,
    spine_mid: &HashSet<ExprId>,
    table: &HashMap<ExprId, (String, u32)>,
) -> (String, u32) {
    match env.exprs.kind(u) {
        ExprKind::BVar(i) => (format!("lk._raw.bvar({i})"), 1),
        ExprKind::FVar(i) => (format!("lk._raw.fvar({i})"), 1),
        ExprKind::Sort(LevelArena::ZERO) => ("lk.Prop".to_owned(), 1),
        ExprKind::Sort(l) => (format!("lk._raw.sort({})", fmt_level(env, l)), 2),
        ExprKind::Const(name, sl) => {
            let nstr = py_escape_str(&format_name(&env.names, name));
            let lvls = env.exprs.level_slice(sl);
            if lvls.is_empty() {
                (format!("lk._raw.const({nstr})"), 1)
            } else {
                let ls: Vec<String> = lvls.iter().map(|&l| fmt_level(env, l)).collect();
                (format!("lk._raw.const({nstr}, [{}])", ls.join(", ")), 2)
            }
        }
        ExprKind::NatVal(nid) => (
            format!("lk._raw.nat_lit({})", fmt_nat_arg(env.exprs.nat(nid))),
            1,
        ),
        ExprKind::StrVal(sid) => (
            format!("lk._raw.str_lit({})", py_escape_str(env.exprs.string(sid))),
            1,
        ),
        ExprKind::App(f0, a0) => {
            let mut rev_args = vec![a0];
            let mut cur_f = f0;
            while spine_mid.contains(&cur_f)
                && let ExprKind::App(nf, na) = env.exprs.kind(cur_f)
            {
                rev_args.push(na);
                cur_f = nf;
            }
            rev_args.reverse();
            if let ExprKind::Const(cname, sl) = env.exprs.kind(cur_f)
                && env.exprs.level_slice(sl).is_empty()
            {
                match (format_name(&env.names, cname).as_str(), rev_args.as_slice()) {
                    ("Not", [p]) => {
                        let (ps, pd) = &table[p];
                        return (format!("(~{ps})"), pd + 1);
                    }
                    ("And", [a, b]) => {
                        let (as_, ad) = &table[a];
                        let (bs, bd) = &table[b];
                        return (format!("({as_} & {bs})"), (*ad).max(*bd) + 1);
                    }
                    ("Or", [a, b]) => {
                        let (as_, ad) = &table[a];
                        let (bs, bd) = &table[b];
                        return (format!("({as_} | {bs})"), (*ad).max(*bd) + 1);
                    }
                    _ => {}
                }
            }
            let (fs, mut max_d) = table[&cur_f].clone();
            let mut parts = Vec::with_capacity(rev_args.len() + 1);
            parts.push(fs);
            for a in rev_args {
                let (as_, ad) = &table[&a];
                max_d = max_d.max(*ad);
                parts.push(as_.clone());
            }
            (format!("lk._raw.app({})", parts.join(", ")), max_d + 1)
        }
        ExprKind::Lam(nm, bi, dom, body) => {
            let (ds, dd) = &table[&dom];
            let (bs, bd) = &table[&body];
            (
                format!(
                    "lk._raw.raw_lam({}, {}, {ds}, {bs})",
                    py_escape_str(&format_name(&env.names, nm)),
                    bi_tag(bi)
                ),
                (*dd).max(*bd) + 1,
            )
        }
        ExprKind::Pi(nm, bi, dom, body) => {
            let (ds, dd) = &table[&dom];
            let (bs, bd) = &table[&body];
            (
                format!(
                    "lk._raw.raw_pi({}, {}, {ds}, {bs})",
                    py_escape_str(&format_name(&env.names, nm)),
                    bi_tag(bi)
                ),
                (*dd).max(*bd) + 1,
            )
        }
        ExprKind::Let(nm, ty, val, body) => {
            let (ts, td) = &table[&ty];
            let (vs, vd) = &table[&val];
            let (bs, bd) = &table[&body];
            (
                format!(
                    "lk._raw.raw_let({}, {ts}, {vs}, {bs})",
                    py_escape_str(&format_name(&env.names, nm))
                ),
                (*td).max(*vd).max(*bd) + 1,
            )
        }
        ExprKind::Proj(sname, idx, s) => {
            let (ss, sd) = &table[&s];
            (
                format!(
                    "lk._raw.proj({}, {idx}, {ss})",
                    py_escape_str(&format_name(&env.names, sname))
                ),
                sd + 1,
            )
        }
    }
}

fn unfold_app_chain(env: &Environment, mut e: ExprId, args: &mut Vec<ExprId>) -> ExprId {
    while let ExprKind::App(f, a) = env.exprs.kind(e) {
        args.push(a);
        e = f;
    }
    args.reverse();
    e
}

fn count_dag_nodes_bounded(env: &Environment, roots: &[ExprId], limit: usize) -> usize {
    let mut seen = HashSet::new();
    let mut stack: Vec<ExprId> = roots.to_vec();
    while let Some(u) = stack.pop() {
        if !seen.insert(u) {
            continue;
        }
        if seen.len() >= limit {
            return seen.len();
        }
        stack.extend(raw_children(env, u));
    }
    seen.len()
}

fn raw_children(env: &Environment, u: ExprId) -> Vec<ExprId> {
    match env.exprs.kind(u) {
        ExprKind::App(f, a) | ExprKind::Lam(_, _, f, a) | ExprKind::Pi(_, _, f, a) => vec![f, a],
        ExprKind::Let(_, t, v, b) => vec![t, v, b],
        ExprKind::Proj(_, _, s) => vec![s],
        _ => Vec::new(),
    }
}

fn fmt_reducibility(r: Reducibility) -> String {
    match r {
        Reducibility::Abbrev => "\"abbrev\"".to_owned(),
        Reducibility::Opaque => "\"opaque\"".to_owned(),
        Reducibility::Regular(h) => format!("{h}"),
    }
}

fn bi_tag(bi: BinderInfo) -> &'static str {
    match bi {
        BinderInfo::Default => "\"default\"",
        BinderInfo::Implicit => "\"implicit\"",
        BinderInfo::StrictImplicit => "\"strict\"",
        BinderInfo::InstImplicit => "\"inst\"",
    }
}

fn fmt_level(env: &Environment, lid: LevelId) -> String {
    let mut k = 0u32;
    let mut cur = lid;
    while let LevelData::Succ(inner) = env.levels.get(cur) {
        k += 1;
        cur = inner;
    }
    match env.levels.get(cur) {
        LevelData::Zero => format!("{k}"),
        LevelData::Param(p) => {
            let ps = py_escape_str(&format_name(&env.names, p));
            if k == 0 {
                ps
            } else {
                format!("lk._raw.lsucc({ps}, {k})")
            }
        }
        LevelData::Max(a, b) => {
            let base = format!("lk._raw.lmax({}, {})", fmt_level(env, a), fmt_level(env, b));
            if k == 0 {
                base
            } else {
                format!("lk._raw.lsucc({base}, {k})")
            }
        }
        LevelData::IMax(a, b) => {
            let base = format!(
                "lk._raw.limax({}, {})",
                fmt_level(env, a),
                fmt_level(env, b)
            );
            if k == 0 {
                base
            } else {
                format!("lk._raw.lsucc({base}, {k})")
            }
        }
        LevelData::Succ(_) => unreachable!(),
    }
}

fn fmt_nat_arg(n: &NatLit) -> String {
    let dec = fmt_nat_lit(n);
    if dec.len() <= 18 {
        dec
    } else {
        py_escape_str(&dec)
    }
}

fn fmt_nat_lit(n: &NatLit) -> String {
    if let Some(v) = n.as_u64() {
        return v.to_string();
    }
    let rad = NatLit::Small(1_000_000_000);
    let mut cur = n.clone();
    let mut chunks = Vec::new();
    while !cur.is_zero() {
        let (q, r) = nat_div_rem(&cur, &rad);
        chunks.push(r.as_u64().unwrap_or(0));
        cur = q;
    }
    let mut out = chunks.pop().unwrap_or(0).to_string();
    for c in chunks.into_iter().rev() {
        let _ = write!(&mut out, "{c:09}");
    }
    out
}

fn sanitize_py_ident(raw: &str, idx: usize, used: &mut HashSet<String>) -> String {
    let mut s = String::with_capacity(raw.len() + 4);
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            s.push(ch);
        } else if ch == '\'' {
            s.push_str("_p");
        } else {
            s.push('_');
        }
    }
    if s.is_empty() || s.as_bytes()[0].is_ascii_digit() {
        s = format!("v_{idx}_{s}");
    }
    if is_py_keyword(&s) {
        s.push('_');
    }
    let base = s.clone();
    let mut suffix = 1usize;
    while !used.insert(s.clone()) {
        s = format!("{base}_{suffix}");
        suffix += 1;
    }
    s
}

fn is_py_keyword(s: &str) -> bool {
    matches!(
        s,
        "False"
            | "None"
            | "True"
            | "and"
            | "as"
            | "assert"
            | "async"
            | "await"
            | "break"
            | "case"
            | "class"
            | "continue"
            | "def"
            | "del"
            | "elif"
            | "else"
            | "except"
            | "finally"
            | "for"
            | "from"
            | "global"
            | "if"
            | "import"
            | "in"
            | "is"
            | "lambda"
            | "match"
            | "nonlocal"
            | "not"
            | "or"
            | "pass"
            | "raise"
            | "return"
            | "try"
            | "type"
            | "while"
            | "with"
            | "yield"
    )
}

fn escape_docstring(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn py_escape_str(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => o.push_str("\\\\"),
            '"' => o.push_str("\\\""),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\x{:02x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
    o
}
