// SPDX-License-Identifier: BSD-2-Clause

use crate::lang::parser::{BinOp, CallArg, Expr, Item, Stmt, UnaryOp};
use std::collections::BTreeMap;

pub(super) struct Extracted {
    pub params: Vec<(String, String)>,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub guards: Vec<String>,
    pub result: String,
}

pub(super) fn expression(
    e: &Expr,
    vars: &BTreeMap<String, String>,
    guards: &mut Vec<String>,
) -> Result<String, String> {
    Ok(match e {
        Expr::Ident(n, _) => vars
            .get(n)
            .cloned()
            .ok_or_else(|| format!("unknown identifier {n}"))?,
        Expr::IntLit(n, _) if n.chars().all(|c| c.is_ascii_digit()) => n.clone(),
        Expr::BoolLit(b, _) => if *b { "True" } else { "False" }.into(),
        Expr::Unary { op, operand, .. } => {
            let op = match op {
                UnaryOp::Pos => "+",
                UnaryOp::Neg => "-",
                UnaryOp::Not => "not ",
                _ => return Err("unsupported unary operator".into()),
            };
            format!("({op}{})", expression(operand, vars, guards)?)
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let a = expression(lhs, vars, guards)?;
            let b = expression(rhs, vars, guards)?;
            let op = match op {
                BinOp::Add => "+",
                BinOp::Sub => return Err("unsupported subtraction semantics".into()),
                BinOp::Mul => "*",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "and",
                BinOp::Or => "or",
                // Integer division semantics and machine overflow require additional correspondence work.
                BinOp::Div | BinOp::FloorDiv | BinOp::Mod => {
                    return Err("unsupported integer division semantics".into());
                }
                _ => return Err("unsupported binary operator".into()),
            };
            format!("({a} {op} {b})")
        }
        Expr::IfExpr {
            cond,
            then_branch,
            else_branch,
            ..
        } => format!(
            "({} if {} else {})",
            expression(then_branch, vars, guards)?,
            expression(cond, vars, guards)?,
            expression(else_branch, vars, guards)?
        ),
        _ => return Err("unsupported expression node".into()),
    })
}

pub(super) fn parse(source: &str, language: &str) -> Result<Extracted, String> {
    let text = match language {
        "python" => source.to_owned(),
        "rust" | "cpp" => translate(source, language)?,
        _ => return Err("unsupported language".into()),
    };
    let tokens = crate::lang::lexer::tokenize(&text).map_err(|e| e.to_string())?;
    let module = crate::lang::parser::parse_module(&tokens).map_err(|e| e.to_string())?;
    let mut functions = Vec::new();
    for item in module.items {
        match item {
            Item::FnDef(f) => functions.push(f),
            Item::Import => {}
            _ => return Err("unsupported module item".into()),
        }
    }
    if functions.len() != 1 {
        return Err("expected exactly one function".into());
    }
    let f = functions.remove(0);
    if !f.decorators.is_empty() || !f.level_params.is_empty() {
        return Err("unsupported function decorator or type parameter".into());
    }
    let mut out = Extracted {
        params: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        guards: Vec::new(),
        result: String::new(),
    };
    let mut vars = BTreeMap::new();
    for p in f.params {
        let ty = match &p.ty {
            Expr::Ident(t, _) if t == "int" => "lk.Nat",
            Expr::Ident(t, _) if t == "bool" => "Bool",
            Expr::Attr { base, attr, .. }
                if matches!(base.as_ref(),Expr::Ident(n,_) if n=="lk") && attr == "Nat" =>
            {
                "lk.Nat"
            }
            _ => return Err("unsupported parameter type".into()),
        };
        if vars.insert(p.name.clone(), p.name.clone()).is_some() || p.name == "result" {
            return Err("duplicate or reserved parameter".into());
        }
        out.params.push((p.name, ty.into()));
    }
    let mut posts = Vec::new();
    for s in f.body {
        if !out.result.is_empty() {
            return Err("unsupported statement after return".into());
        }
        match s {
            Stmt::Assign { target, value, .. } => {
                let v = expression(&value, &vars, &mut out.guards)?;
                vars.insert(target, v);
            }
            Stmt::Return { value: Some(v), .. } => {
                out.result = expression(&v, &vars, &mut out.guards)?
            }
            Stmt::Expr {
                expr: Expr::Call { func, args, .. },
            } => {
                let name = match *func {
                    Expr::Attr { base, attr, .. } if matches!(*base,Expr::Ident(ref n,_) if n=="lk") => {
                        attr
                    }
                    _ => return Err("unsupported call".into()),
                };
                if name != "given" && name != "ensures" {
                    return Err("unsupported call".into());
                }
                for a in args {
                    let e = match a {
                        CallArg::Pos(e) | CallArg::Kw { value: e, .. } => e,
                    };
                    if name == "given" {
                        out.requires.push(expression(&e, &vars, &mut out.guards)?);
                    } else {
                        posts.push(e);
                    }
                }
            }
            _ => return Err("unsupported statement node".into()),
        }
    }
    if out.result.is_empty() || posts.is_empty() {
        return Err("return and ensures required".into());
    }
    vars.insert("result".into(), out.result.clone());
    for e in posts {
        out.ensures.push(expression(&e, &vars, &mut out.guards)?);
    }
    Ok(out)
}

// This grammar accepts a single pure function with immutable bindings and a return.
fn translate(source: &str, language: &str) -> Result<String, String> {
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut code = String::new();
    for line in source.lines() {
        let s = line.trim();
        if let Some(comment) = s.strip_prefix("//") {
            let comment = comment.trim_start_matches('/').trim();
            if let Some(p) = comment.strip_prefix("@requires:") {
                requires.push(p.trim().to_owned());
            } else if let Some(p) = comment.strip_prefix("@ensures:") {
                ensures.push(p.trim().to_owned());
            } else if !comment.is_empty() {
                return Err("unsupported comment".into());
            }
        } else if s.starts_with("#[lk::") || s.starts_with("[[leanker::") {
            let (head, tail) = if language == "rust" {
                ("#[lk::", ")]")
            } else {
                ("[[leanker::", ")]]")
            };
            let inner = s
                .strip_prefix(head)
                .and_then(|x| x.strip_suffix(tail))
                .ok_or("malformed contract attribute")?;
            let (kind, p) = inner
                .split_once('(')
                .ok_or("malformed contract attribute")?;
            match kind {
                "requires" => requires.push(p.into()),
                "ensures" => ensures.push(p.into()),
                _ => return Err("unsupported attribute".into()),
            }
        } else {
            code.push_str(s);
            code.push(' ');
        }
    }
    let (sig, body) = code.split_once('{').ok_or("missing function body")?;
    let body = body
        .trim()
        .strip_suffix('}')
        .ok_or("missing closing brace")?;
    if body.contains(['{', '}']) {
        return Err("unsupported block construct".into());
    }
    let (prefix, args) = sig.split_once('(').ok_or("missing signature")?;
    let (args, ret) = args.split_once(')').ok_or("missing signature close")?;
    let valid_type = |s: &str| {
        matches!(
            s.trim(),
            "i8" | "i16" | "i32" | "i64" | "int" | "long" | "bool"
        )
    };
    let name = if language == "rust" {
        prefix
            .trim()
            .strip_prefix("fn ")
            .ok_or("unsupported Rust signature")?
            .trim()
    } else {
        let (ty, name) = prefix
            .trim()
            .rsplit_once(' ')
            .ok_or("unsupported C++ signature")?;
        if !valid_type(ty) {
            return Err("unsupported return type".into());
        }
        name
    };
    if language == "rust" {
        if !valid_type(ret.trim().strip_prefix("->").ok_or("missing return type")?) {
            return Err("unsupported return type".into());
        }
    } else if !ret.trim().is_empty() {
        return Err("unsupported signature suffix".into());
    }
    let mut params = Vec::new();
    if !args.trim().is_empty() {
        for arg in args.split(',') {
            let (n, t) = if language == "rust" {
                arg.trim().split_once(':').ok_or("unsupported parameter")?
            } else {
                let (t, n) = arg.trim().rsplit_once(' ').ok_or("unsupported parameter")?;
                (n, t)
            };
            if !valid_type(t) {
                return Err("unsupported parameter type".into());
            }
            params.push(format!(
                "{}: {}",
                n.trim(),
                if t.trim() == "bool" { "bool" } else { "lk.Nat" }
            ));
        }
    }
    let mut out = format!("def {name}({}) -> lk.Nat:\n", params.join(", "));
    let convert = |s: &str| -> Result<String, String> {
        if s.contains(['[', ']', '&', '|', '!']) && !s.contains("!=") {
            return Err("unsupported operator".into());
        }
        Ok(s.replace("true", "True").replace("false", "False"))
    };
    for p in requires {
        out.push_str(&format!("    lk.given(h=({}))\n", convert(&p)?));
    }
    for p in ensures {
        out.push_str(&format!("    lk.ensures({})\n", convert(&p)?));
    }
    let chunks: Vec<_> = body.split(';').filter(|s| !s.trim().is_empty()).collect();
    for (i, s) in chunks.iter().enumerate() {
        let s = s.trim();
        if let Some(e) = s.strip_prefix("return ") {
            out.push_str(&format!("    return {}\n", convert(e)?));
        } else if let Some(binding) = s.strip_prefix("let ") {
            out.push_str(&format!("    {}\n", convert(binding)?));
        } else if language == "rust" && i + 1 == chunks.len() {
            out.push_str(&format!("    return {}\n", convert(s)?));
        } else {
            let (t, rest) = s.split_once(' ').ok_or("unsupported statement")?;
            if !valid_type(t) {
                return Err("unsupported statement".into());
            }
            out.push_str(&format!("    {}\n", convert(rest)?));
        }
    }
    Ok(out)
}
