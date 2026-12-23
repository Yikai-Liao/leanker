// SPDX-License-Identifier: BSD-2-Clause

use crate::lang::parser::{BinOp, CallArg, Expr, Item, Stmt, UnaryOp};
use std::collections::BTreeMap;

pub(super) struct Extracted {
    pub params: Vec<(String, String)>,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub guards: Vec<String>,
    pub entry_guards: Vec<String>,
    pub dominated_internal_guards: Vec<String>,
    pub param_width_obligations: Vec<String>,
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
    if language == "rust" || language == "cpp" {
        return native::parse(source, language);
    }
    if language != "python" {
        return Err("unsupported language".into());
    }
    let text = source;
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
        entry_guards: Vec::new(),
        dominated_internal_guards: Vec::new(),
        param_width_obligations: Vec::new(),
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

mod native {
    // SPDX-License-Identifier: BSD-2-Clause
    //! Closed Rust/C++ source grammar. Tokens become an AST before typed VC lowering.
    use super::Extracted;
    use std::collections::{BTreeMap, BTreeSet};

    type Res<T> = Result<T, String>;
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Ty {
        Bool,
        Unsigned(u32),
        Signed,
    }
    #[derive(Clone, Debug)]
    enum Expr {
        Let(String, Option<Ty>, Box<Expr>, Box<Expr>),
        Int(String),
        Bool(bool),
        Ident(String),
        Unary(String, Box<Expr>),
        Binary(String, Box<Expr>, Box<Expr>),
        If(Box<Expr>, Box<Expr>, Box<Expr>),
    }
    #[derive(Clone, Debug)]
    enum Stmt {
        Let(String, Option<Ty>, Expr),
        Return(Expr),
    }
    #[derive(Clone, Debug)]
    struct Block {
        stmts: Vec<Stmt>,
        tail: Option<Expr>,
    }
    #[derive(Clone, Debug, PartialEq)]
    enum Token {
        Word(String),
        Int(String),
        Sym(String),
        Contract(String, Vec<Token>),
    }

    fn lex(source: &str, contracts: bool) -> Res<Vec<Token>> {
        let b = source.as_bytes();
        let mut i = 0;
        let mut out = Vec::new();
        while i < b.len() {
            if b[i].is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if source[i..].starts_with("//") {
                if !contracts {
                    return Err("comment inside predicate".into());
                }
                i += 2;
                if b.get(i) == Some(&b'/') {
                    i += 1;
                }
                let start = i;
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
                let text = source[start..i].trim();
                let (kind, predicate) = if let Some(p) = text.strip_prefix("@requires:") {
                    ("requires", p)
                } else if let Some(p) = text.strip_prefix("@ensures:") {
                    ("ensures", p)
                } else {
                    return Err("unsupported comment".into());
                };
                out.push(Token::Contract(kind.into(), lex(predicate, false)?));
                continue;
            }
            let c = b[i];
            if c.is_ascii_alphabetic() || c == b'_' {
                let start = i;
                i += 1;
                while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                    i += 1;
                }
                out.push(Token::Word(source[start..i].into()));
                continue;
            }
            if c.is_ascii_digit() {
                let start = i;
                i += 1;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                if i < b.len() && (b[i].is_ascii_alphabetic() || b[i] == b'_') {
                    return Err("invalid integer suffix".into());
                }
                out.push(Token::Int(source[start..i].into()));
                continue;
            }
            let pair = ["==", "!=", "<=", ">=", "&&", "||", "->", "::"]
                .into_iter()
                .find(|s| source[i..].starts_with(s));
            if let Some(s) = pair {
                out.push(Token::Sym(s.into()));
                i += 2;
                continue;
            }
            if b"+-*/%!<>=(){}:;,&#[ ]".contains(&c) && c != b' ' {
                out.push(Token::Sym((c as char).to_string()));
                i += 1;
                continue;
            }
            return Err(format!("unrecognized character at byte {i}"));
        }
        Ok(out)
    }
    struct Parser {
        tokens: Vec<Token>,
        at: usize,
        rust: bool,
    }
    impl Parser {
        fn is(&self, s: &str) -> bool {
            matches!(self.tokens.get(self.at), Some(Token::Word(t) | Token::Sym(t)) if t == s)
        }
        fn eat(&mut self, s: &str) -> bool {
            if self.is(s) {
                self.at += 1;
                true
            } else {
                false
            }
        }
        fn need(&mut self, s: &str) -> Res<()> {
            if self.eat(s) {
                Ok(())
            } else {
                Err(format!("expected {s} at token {}", self.at))
            }
        }
        fn ident(&mut self) -> Res<String> {
            match self.tokens.get(self.at).cloned() {
                Some(Token::Word(s))
                    if ![
                        "true",
                        "false",
                        "let",
                        "mut",
                        "const",
                        "return",
                        "if",
                        "else",
                        "while",
                        "for",
                        "loop",
                        "do",
                        "switch",
                        "match",
                        "unsafe",
                        "async",
                        "extern",
                        "as",
                        "static_cast",
                        "fn",
                    ]
                    .contains(&s.as_str()) =>
                {
                    self.at += 1;
                    Ok(s)
                }
                _ => Err("expected identifier".into()),
            }
        }
        fn ty(&mut self) -> Res<Ty> {
            let s = self.ident()?;
            if matches!(
                s.as_str(),
                "i8" | "i16" | "i32" | "i64" | "i128" | "isize" if self.rust
            ) || matches!(
                s.as_str(),
                "int" | "long" | "short" | "signed" | "char" | "int8_t" | "int16_t" | "int32_t" | "int64_t" | "intptr_t" | "ssize_t" if !self.rust
            ) {
                return Err("unsupported signed/overflowing integer type; use unsigned fixed-width u8..u64 / uint8_t..uint64_t or bool".into());
            }
            let ty = match s.as_str() {
                "bool" => Ty::Bool,
                "u8" if self.rust => Ty::Unsigned(8),
                "u16" if self.rust => Ty::Unsigned(16),
                "u32" if self.rust => Ty::Unsigned(32),
                "u64" if self.rust => Ty::Unsigned(64),
                "uint8_t" if !self.rust => Ty::Unsigned(8),
                "uint16_t" if !self.rust => Ty::Unsigned(16),
                "uint32_t" if !self.rust => Ty::Unsigned(32),
                "uint64_t" if !self.rust => Ty::Unsigned(64),
                _ => return Err("unsupported type".into()),
            };
            Ok(ty)
        }
        fn expr(&mut self, min: u8) -> Res<Expr> {
            let mut left = if self.eat("!") {
                Expr::Unary("!".into(), Box::new(self.expr(7)?))
            } else if self.eat("-") {
                Expr::Unary("-".into(), Box::new(self.expr(7)?))
            } else if self.eat("(") {
                let e = self.expr(0)?;
                self.need(")")?;
                e
            } else if self.is("if") && self.rust {
                self.if_expr()?
            } else {
                match self.tokens.get(self.at).cloned() {
                    Some(Token::Int(n)) => {
                        self.at += 1;
                        Expr::Int(n)
                    }
                    Some(Token::Word(s)) if s == "true" || s == "false" => {
                        self.at += 1;
                        Expr::Bool(s == "true")
                    }
                    _ => Expr::Ident(self.ident()?),
                }
            };
            loop {
                let op = match self.tokens.get(self.at) {
                    Some(Token::Sym(s)) => s.clone(),
                    _ => break,
                };
                let prec = match op.as_str() {
                    "||" => 1,
                    "&&" => 2,
                    "==" | "!=" => 3,
                    "<" | "<=" | ">" | ">=" => 4,
                    "+" | "-" => 5,
                    "*" | "/" | "%" => 6,
                    _ => break,
                };
                if prec < min {
                    break;
                }
                self.at += 1;
                left = Expr::Binary(op, Box::new(left), Box::new(self.expr(prec + 1)?));
            }
            Ok(left)
        }
        fn if_expr(&mut self) -> Res<Expr> {
            self.need("if")?;
            let cond = if self.rust {
                self.expr(0)?
            } else {
                self.need("(")?;
                let e = self.expr(0)?;
                self.need(")")?;
                e
            };
            let a = self.block()?.value()?;
            self.need("else")?;
            let b = self.block()?.value()?;
            Ok(Expr::If(Box::new(cond), Box::new(a), Box::new(b)))
        }
        fn block(&mut self) -> Res<Block> {
            self.need("{")?;
            let mut block = Block {
                stmts: Vec::new(),
                tail: None,
            };
            while !self.eat("}") {
                if self.at == self.tokens.len() {
                    return Err("unterminated block".into());
                }
                if block.tail.is_some() || matches!(block.stmts.last(), Some(Stmt::Return(_))) {
                    return Err("unreachable statement after return".into());
                }
                if self.eat("return") {
                    let e = self.expr(0)?;
                    self.need(";")?;
                    block.stmts.push(Stmt::Return(e));
                } else if (self.rust && self.eat("let")) || (!self.rust && self.eat("const")) {
                    let (name, ty) = if self.rust {
                        let n = self.ident()?;
                        let t = if self.eat(":") {
                            Some(self.ty()?)
                        } else {
                            None
                        };
                        (n, t)
                    } else {
                        let t = self.ty()?;
                        (self.ident()?, Some(t))
                    };
                    self.need("=")?;
                    let e = self.expr(0)?;
                    self.need(";")?;
                    block.stmts.push(Stmt::Let(name, ty, e));
                } else if self.is("if") {
                    block.tail = Some(self.if_expr()?);
                } else if self.rust {
                    block.tail = Some(self.expr(0)?);
                } else {
                    return Err("unsupported mutable statement or control flow".into());
                }
            }
            Ok(block)
        }
    }
    impl Block {
        fn value(self) -> Res<Expr> {
            // Bindings remain structured until lexical substitution into the expression AST.
            let mut value = self.tail;
            let mut bindings = Vec::new();
            for stmt in self.stmts {
                match stmt {
                    Stmt::Let(n, t, e) => bindings.push((n, t, e)),
                    Stmt::Return(e) => value = Some(e),
                }
            }
            let mut e = value.ok_or("branch must return a value")?;
            for (n, t, v) in bindings.into_iter().rev() {
                e = Expr::Let(n, t, Box::new(v), Box::new(e));
            }
            Ok(e)
        }
    }
    #[derive(Clone)]
    struct Value {
        ty: Ty,
        text: String,
    }
    struct Lower {
        vars: BTreeMap<String, Value>,
        names: BTreeSet<String>,
        guards: Vec<String>,
    }
    impl Lower {
        fn hint(&self, e: &Expr) -> Option<Ty> {
            match e {
                Expr::Ident(n) => self.vars.get(n).map(|v| v.ty),
                Expr::Bool(_) => Some(Ty::Bool),
                Expr::Unary(op, a) if op == "!" => {
                    let _ = a;
                    Some(Ty::Bool)
                }
                Expr::Unary(_, a) => self.hint(a),
                Expr::Binary(op, a, b) if ["+", "-", "*", "/", "%"].contains(&op.as_str()) => {
                    self.hint(a).or_else(|| self.hint(b))
                }
                Expr::Binary(..) => Some(Ty::Bool),
                Expr::If(_, a, b) => self.hint(a).or_else(|| self.hint(b)),
                _ => None,
            }
        }
        fn lower(&mut self, e: &Expr, expected: Option<Ty>) -> Res<Value> {
            let v = match e {
                Expr::Int(n) => {
                    let ty = expected.unwrap_or(Ty::Signed);
                    if ty == Ty::Bool {
                        return Err("integer used as bool".into());
                    }
                    let num = n
                        .parse::<u64>()
                        .map_err(|_| "integer literal out of range")?;
                    if let Ty::Unsigned(w) = ty {
                        if u128::from(num) > ((1u128 << w) - 1) {
                            return Err("integer literal exceeds unsigned bitwidth".into());
                        }
                    }
                    Value {
                        ty,
                        text: n.clone(),
                    }
                }
                Expr::Bool(b) => Value {
                    ty: Ty::Bool,
                    text: if *b { "True" } else { "False" }.into(),
                },
                Expr::Ident(n) => self
                    .vars
                    .get(n)
                    .cloned()
                    .ok_or_else(|| format!("unknown identifier {n}"))?,
                Expr::Let(n, t, v, body) => {
                    if !self.names.insert(n.clone()) || n == "result" {
                        return Err("shadowing or reserved binding".into());
                    }
                    let v = self.lower(v, *t)?;
                    self.vars.insert(n.clone(), v);
                    let result = self.lower(body, expected);
                    self.vars.remove(n);
                    return result;
                }
                Expr::Unary(op, a) => {
                    if op == "-" {
                        return Err("unsupported signed/overflowing arithmetic semantics".into());
                    }
                    let a = self.lower(a, Some(Ty::Bool))?;
                    Value {
                        ty: Ty::Bool,
                        text: format!("(not {})", a.text),
                    }
                }
                Expr::Binary(op, a, b) => {
                    let arithmetic = ["+", "-", "*", "/", "%"].contains(&op.as_str());
                    let logical = op == "&&" || op == "||";
                    let ty = if logical {
                        Ty::Bool
                    } else {
                        self.hint(a)
                            .or_else(|| self.hint(b))
                            .or(if arithmetic { expected } else { None })
                            .unwrap_or(Ty::Signed)
                    };
                    let a = self.lower(a, Some(ty))?;
                    let b = self.lower(b, Some(ty))?;
                    if arithmetic && ty == Ty::Signed {
                        return Err("unsupported signed/overflowing arithmetic semantics".into());
                    }
                    if (arithmetic || ["<", "<=", ">", ">="].contains(&op.as_str()))
                        && ty == Ty::Bool
                    {
                        return Err("boolean arithmetic/comparison".into());
                    }
                    if arithmetic && !["+", "*"].contains(&op.as_str()) {
                        return Err("unsupported unsigned arithmetic semantics".into());
                    }
                    let spelling = match op.as_str() {
                        "&&" => "and",
                        "||" => "or",
                        s => s,
                    };
                    let text = format!("({} {spelling} {})", a.text, b.text);
                    if let (true, Ty::Unsigned(w)) = (arithmetic, ty) {
                        self.guards
                            .push(format!("({text} <= {})", (1u128 << w) - 1));
                    }
                    Value {
                        ty: if arithmetic { ty } else { Ty::Bool },
                        text,
                    }
                }
                Expr::If(c, a, b) => {
                    let c = self.lower(c, Some(Ty::Bool))?;
                    let ty = expected.or_else(|| self.hint(a)).or_else(|| self.hint(b));
                    let a = self.lower(a, ty)?;
                    let b = self.lower(b, Some(a.ty))?;
                    Value {
                        ty: a.ty,
                        text: if a.text == b.text {
                            a.text
                        } else {
                            format!("({} if {} else {})", a.text, c.text, b.text)
                        },
                    }
                }
            };
            if expected.is_some_and(|t| t != v.ty) {
                return Err("expression type mismatch".into());
            }
            Ok(v)
        }
    }

    pub(super) fn parse(source: &str, language: &str) -> Res<Extracted> {
        let rust = language == "rust";
        let mut p = Parser {
            tokens: lex(source, true)?,
            at: 0,
            rust,
        };
        let mut contracts = Vec::new();
        loop {
            if let Some(Token::Contract(kind, tokens)) = p.tokens.get(p.at).cloned() {
                p.at += 1;
                let mut predicate = Parser {
                    tokens,
                    at: 0,
                    rust,
                };
                let expr = predicate.expr(0)?;
                if predicate.at != predicate.tokens.len() {
                    return Err("trailing contract tokens".into());
                }
                contracts.push((kind, expr));
            } else if p.is("#") || p.is("[") {
                if rust {
                    p.need("#")?;
                    p.need("[")?;
                    p.need("lk")?;
                } else {
                    p.need("[")?;
                    p.need("[")?;
                    p.need("leanker")?;
                }
                p.need("::")?;
                let kind = p.ident()?;
                if kind != "requires" && kind != "ensures" {
                    return Err("unsupported attribute".into());
                }
                p.need("(")?;
                let e = p.expr(0)?;
                p.need(")")?;
                p.need("]")?;
                if !rust {
                    p.need("]")?;
                }
                contracts.push((kind, e));
            } else {
                break;
            }
        }
        let ret_cpp = if rust {
            p.need("fn")?;
            None
        } else {
            Some(p.ty()?)
        };
        let _name = p.ident()?;
        p.need("(")?;
        let mut params = Vec::new();
        if !p.eat(")") {
            loop {
                let (n, t) = if rust {
                    let n = p.ident()?;
                    p.need(":")?;
                    (n, p.ty()?)
                } else {
                    let t = p.ty()?;
                    (p.ident()?, t)
                };
                params.push((n, t));
                if p.eat(")") {
                    break;
                }
                p.need(",")?;
            }
        }
        let ret = if rust {
            p.need("->")?;
            p.ty()?
        } else {
            ret_cpp.unwrap()
        };
        let body = p.block()?.value()?;
        if p.at != p.tokens.len() {
            return Err("extra items after function".into());
        }
        let mut lower = Lower {
            vars: BTreeMap::new(),
            names: BTreeSet::new(),
            guards: Vec::new(),
        };
        let mut out = Extracted {
            params: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            guards: Vec::new(),
            entry_guards: Vec::new(),
            dominated_internal_guards: Vec::new(),
            param_width_obligations: Vec::new(),
            result: String::new(),
        };
        for (n, t) in params {
            if n == "result" || !lower.names.insert(n.clone()) {
                return Err("duplicate or reserved parameter".into());
            }
            out.params.push((
                n.clone(),
                if t == Ty::Bool { "Bool" } else { "lk.Nat" }.into(),
            ));
            lower.vars.insert(
                n.clone(),
                Value {
                    ty: t,
                    text: n.clone(),
                },
            );
            if let Ty::Unsigned(w) = t {
                out.requires.push(format!("({n} <= {})", (1u128 << w) - 1));
            }
        }
        for (kind, e) in &contracts {
            if kind == "requires" {
                out.requires.push(lower.lower(e, Some(Ty::Bool))?.text);
            }
        }
        let value = lower.lower(&body, Some(ret))?;
        out.result = value.text.clone();
        lower.vars.insert("result".into(), value);
        for (kind, e) in &contracts {
            if kind == "ensures" {
                out.ensures.push(lower.lower(e, Some(Ty::Bool))?.text);
            }
        }
        if out.ensures.is_empty() {
            return Err("ensures required".into());
        }
        out.guards = lower.guards;
        Ok(out)
    }
}
