// SPDX-License-Identifier: BSD-2-Clause

//! Recursive-descent AST parser for the restricted Python 3.12+ `lk` subset.

use dct8::{Trace, Tracer};

use crate::lang::lexer::{Token, TokenKind};
use crate::lang::{CompileError, Span};

#[derive(Clone, Debug)]
pub(crate) struct Module {
    pub(crate) items: Vec<Item>,
}

impl Trace for Module {
    fn trace(&self, _tracer: &mut Tracer<'_>) {}
}

#[derive(Clone, Debug)]
pub(crate) enum Item {
    Import,
    FromImport {
        module: Vec<String>,
        names: Vec<(String, String)>,
    },
    StructDef(StructDef),
    TypeUnion(TypeUnionDef),
    FnDef(FnDef),
    IgnoreAssign,
}

#[derive(Clone, Debug)]
pub(crate) struct StructDef {
    pub(crate) decorators: Vec<Decorator>,
    pub(crate) name: String,
    pub(crate) type_params: Vec<String>,
    pub(crate) bases: Vec<Expr>,
    pub(crate) fields: Vec<(String, Expr)>,
    pub(crate) invalid_member: Option<(Span, String)>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct UnionVariant {
    pub(crate) name: String,
    pub(crate) fields: Vec<(Option<String>, Expr)>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct TypeUnionDef {
    pub(crate) name: String,
    pub(crate) type_params: Vec<String>,
    pub(crate) variants: Vec<UnionVariant>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct Decorator {
    pub(crate) path: Vec<String>,
    pub(crate) args: Vec<CallArg>,
}

#[derive(Clone, Debug)]
pub(crate) struct Param {
    pub(crate) name: String,
    pub(crate) ty: Expr,
}

#[derive(Clone, Debug)]
pub(crate) struct FnDef {
    pub(crate) decorators: Vec<Decorator>,
    pub(crate) name: String,
    pub(crate) level_params: Vec<String>,
    pub(crate) params: Vec<Param>,
    pub(crate) ret_ty: Option<Expr>,
    pub(crate) body: Vec<Stmt>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct MatchArm {
    pub(crate) ctor_path: Vec<String>,
    pub(crate) binders: Vec<String>,
    pub(crate) is_wildcard: bool,
    pub(crate) body: Vec<Stmt>,
    pub(crate) span: Span,
}

#[derive(Clone, Debug)]
pub(crate) enum Stmt {
    Assign {
        target: String,
        ty: Option<Expr>,
        value: Expr,
    },
    Assert {
        test: Expr,
        proof: Option<Expr>,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    With {
        items: Vec<Expr>,
        body: Vec<Stmt>,
        span: Span,
    },
    Match {
        subject: Expr,
        arms: Vec<MatchArm>,
        span: Span,
    },
    Expr {
        expr: Expr,
    },
    Ellipsis,
    Pass,
}

#[derive(Clone, Debug)]
pub(crate) enum CallArg {
    Pos(Expr),
    Kw { name: String, value: Expr },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnaryOp {
    Pos,
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Clone, Debug)]
pub(crate) enum Expr {
    Ident(String, Span),
    IntLit(String, Span),
    StrLit(String, Span),
    BoolLit(bool, Span),
    NoneLit(Span),
    Ellipsis(Span),
    List(Vec<Expr>, Span),
    Attr {
        base: Box<Expr>,
        attr: String,
        span: Span,
    },
    Subscript {
        base: Box<Expr>,
        indices: Vec<Expr>,
        span: Span,
    },
    Call {
        func: Box<Expr>,
        args: Vec<CallArg>,
        span: Span,
    },
    Lambda {
        params: Vec<String>,
        body: Box<Expr>,
        span: Span,
    },
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
        span: Span,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
}

impl Expr {
    pub(crate) fn span(&self) -> Span {
        match self {
            Self::Ident(_, s)
            | Self::IntLit(_, s)
            | Self::StrLit(_, s)
            | Self::BoolLit(_, s)
            | Self::NoneLit(s)
            | Self::Ellipsis(s)
            | Self::List(_, s)
            | Self::Attr { span: s, .. }
            | Self::Subscript { span: s, .. }
            | Self::Call { span: s, .. }
            | Self::Lambda { span: s, .. }
            | Self::Unary { span: s, .. }
            | Self::Binary { span: s, .. } => *s,
        }
    }
}

pub(crate) fn parse_module(tokens: &[Token]) -> Result<Module, CompileError> {
    Parser { tokens, pos: 0 }.parse_all()
}

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn cur(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.cur().kind
    }

    fn peek_at(&self, delta: usize) -> &TokenKind {
        &self.tokens[(self.pos + delta).min(self.tokens.len() - 1)].kind
    }

    fn bump(&mut self) -> &Token {
        let t = &self.tokens[self.pos.min(self.tokens.len() - 1)];
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn expect(&mut self, expected: &TokenKind) -> Result<Span, CompileError> {
        if self.peek_kind() == expected {
            Ok(self.bump().span)
        } else {
            Err(CompileError::new(
                Some(self.cur().span),
                format!("expected {:?}, found {:?}", expected, self.peek_kind()),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), CompileError> {
        match &self.cur().kind {
            TokenKind::Ident(s) => {
                let s = s.clone();
                let sp = self.bump().span;
                Ok((s, sp))
            }
            other => Err(CompileError::new(
                Some(self.cur().span),
                format!("expected identifier, found {other:?}"),
            )),
        }
    }

    fn skip_newlines(&mut self) {
        while matches!(self.peek_kind(), TokenKind::Newline) {
            self.bump();
        }
    }

    fn skip_to_newline(&mut self) {
        while !matches!(self.peek_kind(), TokenKind::Newline | TokenKind::Eof) {
            self.bump();
        }
        self.skip_newlines();
    }

    fn parse_all(&mut self) -> Result<Module, CompileError> {
        let mut items = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::Eof) {
            match self.peek_kind() {
                TokenKind::Import => {
                    self.skip_to_newline();
                    items.push(Item::Import);
                }
                TokenKind::From => {
                    items.push(self.parse_from_import()?);
                }
                TokenKind::Str(_) => {
                    self.bump();
                    self.skip_newlines();
                }
                TokenKind::At | TokenKind::Def | TokenKind::Class => {
                    let mut decs = Vec::new();
                    while matches!(self.peek_kind(), TokenKind::At) {
                        decs.push(self.parse_decorator()?);
                        self.skip_newlines();
                    }
                    if matches!(self.peek_kind(), TokenKind::Def) {
                        items.push(Item::FnDef(self.parse_fn_def(decs)?));
                    } else if matches!(self.peek_kind(), TokenKind::Class) {
                        items.push(Item::StructDef(self.parse_struct_def(decs)?));
                    } else {
                        return Err(CompileError::new(
                            Some(self.cur().span),
                            "expected `def` or `class` after decorator",
                        ));
                    }
                }
                TokenKind::Ident(kw)
                    if kw == "type" && matches!(self.peek_at(1), TokenKind::Ident(_)) =>
                {
                    items.push(Item::TypeUnion(self.parse_type_union()?));
                }
                TokenKind::Ident(_)
                    if matches!(self.peek_at(1), TokenKind::Assign | TokenKind::Colon) =>
                {
                    self.skip_to_newline();
                    items.push(Item::IgnoreAssign);
                }
                _ => {
                    return Err(CompileError::new(
                        Some(self.cur().span),
                        format!("unexpected top-level token {:?}", self.peek_kind()),
                    ));
                }
            }
            self.skip_newlines();
        }
        Ok(Module { items })
    }

    fn parse_from_import(&mut self) -> Result<Item, CompileError> {
        self.expect(&TokenKind::From)?;
        while matches!(self.peek_kind(), TokenKind::Dot) {
            self.bump();
        }
        let mut module = Vec::new();
        if let TokenKind::Ident(_) = self.peek_kind() {
            let (first, _) = self.expect_ident()?;
            module.push(first);
            while matches!(self.peek_kind(), TokenKind::Dot) {
                self.bump();
                let (seg, _) = self.expect_ident()?;
                module.push(seg);
            }
        }
        self.expect(&TokenKind::Import)?;
        if matches!(self.peek_kind(), TokenKind::Star) {
            self.skip_to_newline();
            return Ok(Item::Import);
        }
        let parens = if matches!(self.peek_kind(), TokenKind::LParen) {
            self.bump();
            true
        } else {
            false
        };
        let mut names = Vec::new();
        loop {
            if parens && matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
                break;
            }
            if !parens && matches!(self.peek_kind(), TokenKind::Newline | TokenKind::Eof) {
                break;
            }
            let (orig, _) = self.expect_ident()?;
            let alias = if matches!(self.peek_kind(), TokenKind::As) {
                self.bump();
                self.expect_ident()?.0
            } else {
                orig.clone()
            };
            names.push((orig, alias));
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        if parens {
            self.expect(&TokenKind::RParen)?;
        }
        self.skip_to_newline();
        Ok(Item::FromImport { module, names })
    }

    fn parse_bracket_type_params(&mut self) -> Result<Vec<String>, CompileError> {
        let mut tparams = Vec::new();
        if matches!(self.peek_kind(), TokenKind::LBracket) {
            self.bump();
            while !matches!(self.peek_kind(), TokenKind::RBracket | TokenKind::Eof) {
                let (tp, _) = self.expect_ident()?;
                if matches!(self.peek_kind(), TokenKind::Colon) {
                    self.bump();
                    let _ = self.parse_expr()?;
                }
                tparams.push(tp);
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket)?;
        }
        Ok(tparams)
    }

    fn parse_struct_def(&mut self, decorators: Vec<Decorator>) -> Result<StructDef, CompileError> {
        let sp = self.expect(&TokenKind::Class)?;
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_bracket_type_params()?;
        let mut bases = Vec::new();
        if matches!(self.peek_kind(), TokenKind::LParen) {
            self.bump();
            while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
                bases.push(self.parse_expr()?);
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(&TokenKind::RParen)?;
        }
        self.expect(&TokenKind::Colon)?;
        let mut fields = Vec::new();
        let mut invalid_member = None;
        if matches!(self.peek_kind(), TokenKind::Pass | TokenKind::Ellipsis) {
            self.bump();
            self.expect(&TokenKind::Newline)?;
            return Ok(StructDef {
                decorators,
                name,
                type_params,
                bases,
                fields,
                invalid_member,
                span: sp,
            });
        }
        self.expect(&TokenKind::Newline)?;
        self.expect(&TokenKind::Indent)?;
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::Dedent | TokenKind::Eof) {
            match self.peek_kind() {
                TokenKind::Pass | TokenKind::Ellipsis | TokenKind::Str(_) => {
                    self.bump();
                    let _ = self.expect(&TokenKind::Newline);
                }
                TokenKind::Ident(_) if matches!(self.peek_at(1), TokenKind::Colon) => {
                    let (fname, fsp) = self.expect_ident()?;
                    self.expect(&TokenKind::Colon)?;
                    let fty = self.parse_expr()?;
                    if matches!(self.peek_kind(), TokenKind::Assign) && invalid_member.is_none() {
                        invalid_member = Some((
                            fsp,
                            "default field values are forbidden in `lk.Struct`".to_owned(),
                        ));
                        self.skip_to_newline();
                    } else {
                        self.expect(&TokenKind::Newline)?;
                        fields.push((fname, fty));
                    }
                }
                TokenKind::Def | TokenKind::At => {
                    let msp = self.cur().span;
                    if invalid_member.is_none() {
                        invalid_member = Some((
                            msp,
                            "OOP methods are forbidden inside `lk.Struct`".to_owned(),
                        ));
                    }
                    self.skip_block()?;
                }
                _ => {
                    let msp = self.cur().span;
                    if invalid_member.is_none() {
                        invalid_member = Some((
                            msp,
                            "only typed fields `name: Type` are allowed in `lk.Struct`".to_owned(),
                        ));
                    }
                    self.skip_to_newline();
                }
            }
            self.skip_newlines();
        }
        self.expect(&TokenKind::Dedent)?;
        Ok(StructDef {
            decorators,
            name,
            type_params,
            bases,
            fields,
            invalid_member,
            span: sp,
        })
    }

    fn parse_type_union(&mut self) -> Result<TypeUnionDef, CompileError> {
        let (_, sp) = self.expect_ident()?; // `type`
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_bracket_type_params()?;
        self.expect(&TokenKind::Assign)?;
        let mut variants = Vec::new();
        loop {
            let (vname, vsp) = self.expect_ident()?;
            let mut fields = Vec::new();
            if matches!(self.peek_kind(), TokenKind::LParen) {
                self.bump();
                for arg in self.parse_call_args()? {
                    match arg {
                        CallArg::Pos(e) => fields.push((None, e)),
                        CallArg::Kw { name: fnm, value } => fields.push((Some(fnm), value)),
                    }
                }
                self.expect(&TokenKind::RParen)?;
            }
            variants.push(UnionVariant {
                name: vname,
                fields,
                span: vsp,
            });
            if matches!(self.peek_kind(), TokenKind::Pipe) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::Newline)?;
        Ok(TypeUnionDef {
            name,
            type_params,
            variants,
            span: sp,
        })
    }

    fn skip_block(&mut self) -> Result<(), CompileError> {
        self.skip_to_newline();
        if matches!(self.peek_kind(), TokenKind::Indent) {
            self.bump();
            let mut depth = 1usize;
            while depth > 0 && !matches!(self.peek_kind(), TokenKind::Eof) {
                match self.bump().kind {
                    TokenKind::Indent => depth += 1,
                    TokenKind::Dedent => depth -= 1,
                    _ => {}
                }
            }
        }
        Ok(())
    }

    fn parse_decorator(&mut self) -> Result<Decorator, CompileError> {
        self.expect(&TokenKind::At)?;
        let (first, _) = self.expect_ident()?;
        let mut path = vec![first];
        while matches!(self.peek_kind(), TokenKind::Dot) {
            self.bump();
            let (seg, _) = self.expect_ident()?;
            path.push(seg);
        }
        let mut args = Vec::new();
        if matches!(self.peek_kind(), TokenKind::LParen) {
            self.bump();
            args = self.parse_call_args()?;
            self.expect(&TokenKind::RParen)?;
        }
        self.expect(&TokenKind::Newline)?;
        Ok(Decorator { path, args })
    }

    fn parse_fn_def(&mut self, decorators: Vec<Decorator>) -> Result<FnDef, CompileError> {
        let sp = self.expect(&TokenKind::Def)?;
        let (name, _) = self.expect_ident()?;
        let mut level_params = Vec::new();
        if matches!(self.peek_kind(), TokenKind::LBracket) {
            self.bump();
            while !matches!(self.peek_kind(), TokenKind::RBracket | TokenKind::Eof) {
                let (lp, _) = self.expect_ident()?;
                if matches!(self.peek_kind(), TokenKind::Colon) {
                    self.bump();
                    let _ = self.parse_expr()?;
                }
                level_params.push(lp);
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket)?;
        }

        self.expect(&TokenKind::LParen)?;
        let mut params = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
            if matches!(self.peek_kind(), TokenKind::Star) {
                self.bump();
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                }
                continue;
            }
            let (pname, _) = self.expect_ident()?;
            self.expect(&TokenKind::Colon)?;
            let pty = self.parse_expr()?;
            params.push(Param {
                name: pname,
                ty: pty,
            });
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::RParen)?;

        let mut ret_ty = None;
        if matches!(self.peek_kind(), TokenKind::Arrow) {
            self.bump();
            ret_ty = Some(self.parse_expr()?);
        }
        self.expect(&TokenKind::Colon)?;
        let body = self.parse_suite()?;

        Ok(FnDef {
            decorators,
            name,
            level_params,
            params,
            ret_ty,
            body,
            span: sp,
        })
    }

    fn parse_suite(&mut self) -> Result<Vec<Stmt>, CompileError> {
        if !matches!(self.peek_kind(), TokenKind::Newline) {
            let single = self.parse_stmt()?;
            return Ok(vec![single]);
        }
        self.expect(&TokenKind::Newline)?;
        self.expect(&TokenKind::Indent)?;
        let mut body = Vec::new();
        self.skip_newlines();
        while !matches!(self.peek_kind(), TokenKind::Dedent | TokenKind::Eof) {
            body.push(self.parse_stmt()?);
            self.skip_newlines();
        }
        self.expect(&TokenKind::Dedent)?;
        Ok(body)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, CompileError> {
        let sp = self.cur().span;
        match self.peek_kind() {
            TokenKind::Pass => {
                self.bump();
                self.expect(&TokenKind::Newline)?;
                Ok(Stmt::Pass)
            }
            TokenKind::Ellipsis => {
                self.bump();
                self.expect(&TokenKind::Newline)?;
                Ok(Stmt::Ellipsis)
            }
            TokenKind::With => {
                self.bump();
                let mut items = Vec::new();
                loop {
                    items.push(self.parse_expr()?);
                    if matches!(self.peek_kind(), TokenKind::As) {
                        self.bump();
                        let _ = self.expect_ident()?;
                    }
                    if matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect(&TokenKind::Colon)?;
                let body = self.parse_suite()?;
                Ok(Stmt::With {
                    items,
                    body,
                    span: sp,
                })
            }
            TokenKind::Ident(kw)
                if kw == "match"
                    && !matches!(
                        self.peek_at(1),
                        TokenKind::Assign | TokenKind::Colon | TokenKind::LParen
                    ) =>
            {
                self.bump();
                let subject = self.parse_expr()?;
                self.expect(&TokenKind::Colon)?;
                self.expect(&TokenKind::Newline)?;
                self.expect(&TokenKind::Indent)?;
                let mut arms = Vec::new();
                self.skip_newlines();
                while !matches!(self.peek_kind(), TokenKind::Dedent | TokenKind::Eof) {
                    let (ckw, csp) = self.expect_ident()?;
                    if ckw != "case" {
                        return Err(CompileError::new(
                            Some(csp),
                            format!("expected `case` inside `match`, found `{ckw}`"),
                        ));
                    }
                    let (first, _) = self.expect_ident()?;
                    let mut is_wildcard = false;
                    let mut ctor_path = Vec::new();
                    let mut binders = Vec::new();
                    if first == "_" && matches!(self.peek_kind(), TokenKind::Colon) {
                        is_wildcard = true;
                    } else {
                        ctor_path.push(first);
                        while matches!(self.peek_kind(), TokenKind::Dot) {
                            self.bump();
                            ctor_path.push(self.expect_ident()?.0);
                        }
                        if matches!(self.peek_kind(), TokenKind::LParen) {
                            self.bump();
                            while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
                                let (b, _) = self.expect_ident()?;
                                if matches!(self.peek_kind(), TokenKind::Assign) {
                                    self.bump();
                                    let (real_b, _) = self.expect_ident()?;
                                    binders.push(real_b);
                                } else {
                                    binders.push(b);
                                }
                                if matches!(self.peek_kind(), TokenKind::Comma) {
                                    self.bump();
                                } else {
                                    break;
                                }
                            }
                            self.expect(&TokenKind::RParen)?;
                        }
                    }
                    self.expect(&TokenKind::Colon)?;
                    let body = self.parse_suite()?;
                    arms.push(MatchArm {
                        ctor_path,
                        binders,
                        is_wildcard,
                        body,
                        span: csp,
                    });
                    self.skip_newlines();
                }
                self.expect(&TokenKind::Dedent)?;
                Ok(Stmt::Match {
                    subject,
                    arms,
                    span: sp,
                })
            }
            TokenKind::Return => {
                self.bump();
                let value = if matches!(self.peek_kind(), TokenKind::Newline) {
                    None
                } else {
                    Some(self.parse_expr()?)
                };
                self.expect(&TokenKind::Newline)?;
                Ok(Stmt::Return { value, span: sp })
            }
            TokenKind::Assert => {
                self.bump();
                let test = self.parse_expr()?;
                let proof = if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                self.expect(&TokenKind::Newline)?;
                Ok(Stmt::Assert {
                    test,
                    proof,
                    span: sp,
                })
            }
            TokenKind::Ident(_)
                if matches!(self.peek_at(1), TokenKind::Assign | TokenKind::Colon) =>
            {
                let (target, _) = self.expect_ident()?;
                let ty = if matches!(self.peek_kind(), TokenKind::Colon) {
                    self.bump();
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                self.expect(&TokenKind::Assign)?;
                let value = self.parse_expr()?;
                self.expect(&TokenKind::Newline)?;
                Ok(Stmt::Assign { target, ty, value })
            }
            _ => {
                let expr = self.parse_expr()?;
                self.expect(&TokenKind::Newline)?;
                Ok(Stmt::Expr { expr })
            }
        }
    }

    fn parse_call_args(&mut self) -> Result<Vec<CallArg>, CompileError> {
        let mut args = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
            if matches!(self.peek_kind(), TokenKind::Star) {
                self.bump();
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                }
                continue;
            }
            if let TokenKind::Ident(_) = self.peek_kind()
                && matches!(self.peek_at(1), TokenKind::Assign)
            {
                let (kname, _) = self.expect_ident()?;
                self.bump();
                let val = self.parse_expr()?;
                args.push(CallArg::Kw {
                    name: kname,
                    value: val,
                });
            } else {
                args.push(CallArg::Pos(self.parse_expr()?));
            }
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        Ok(args)
    }

    fn parse_expr(&mut self) -> Result<Expr, CompileError> {
        if matches!(self.peek_kind(), TokenKind::Lambda) {
            return self.parse_lambda();
        }
        let body = self.parse_or()?;
        if matches!(self.peek_kind(), TokenKind::If) {
            let sp = self.bump().span;
            return Err(CompileError::new(
                Some(sp),
                "conditional `if ... else ...` expressions are outside the static `lk` subset",
            ));
        }
        Ok(body)
    }

    fn parse_lambda(&mut self) -> Result<Expr, CompileError> {
        let sp = self.expect(&TokenKind::Lambda)?;
        let mut params = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::Colon | TokenKind::Eof) {
            let (p, _) = self.expect_ident()?;
            params.push(p);
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokenKind::Colon)?;
        let body = self.parse_expr()?;
        Ok(Expr::Lambda {
            params,
            body: Box::new(body),
            span: sp,
        })
    }

    fn parse_or(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek_kind(), TokenKind::Or) {
            let sp = self.bump().span;
            let rhs = self.parse_and()?;
            lhs = Expr::Binary {
                op: BinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_not()?;
        while matches!(self.peek_kind(), TokenKind::And) {
            let sp = self.bump().span;
            let rhs = self.parse_not()?;
            lhs = Expr::Binary {
                op: BinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_not(&mut self) -> Result<Expr, CompileError> {
        if matches!(self.peek_kind(), TokenKind::Not) {
            let sp = self.bump().span;
            let operand = self.parse_not()?;
            return Ok(Expr::Unary {
                op: UnaryOp::Not,
                operand: Box::new(operand),
                span: sp,
            });
        }
        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_bitor()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::EqEq => BinOp::Eq,
                TokenKind::NotEq => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                _ => break,
            };
            let sp = self.bump().span;
            let rhs = self.parse_bitor()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.peek_kind(), TokenKind::Pipe) {
            let sp = self.bump().span;
            let rhs = self.parse_bitand()?;
            lhs = Expr::Binary {
                op: BinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_add()?;
        while matches!(self.peek_kind(), TokenKind::Amp) {
            let sp = self.bump().span;
            let rhs = self.parse_add()?;
            lhs = Expr::Binary {
                op: BinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            let sp = self.bump().span;
            let rhs = self.parse_mul()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                _ => break,
            };
            let sp = self.bump().span;
            let rhs = self.parse_unary()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, CompileError> {
        let op = match self.peek_kind() {
            TokenKind::Plus => Some(UnaryOp::Pos),
            TokenKind::Minus => Some(UnaryOp::Neg),
            TokenKind::Tilde => Some(UnaryOp::Not),
            _ => None,
        };
        if let Some(op) = op {
            let sp = self.bump().span;
            let operand = self.parse_unary()?;
            return Ok(Expr::Unary {
                op,
                operand: Box::new(operand),
                span: sp,
            });
        }
        self.parse_pow()
    }

    fn parse_pow(&mut self) -> Result<Expr, CompileError> {
        let lhs = self.parse_postfix()?;
        if matches!(self.peek_kind(), TokenKind::Pow) {
            let sp = self.bump().span;
            let rhs = self.parse_unary()?;
            return Ok(Expr::Binary {
                op: BinOp::Pow,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            });
        }
        Ok(lhs)
    }

    fn parse_postfix(&mut self) -> Result<Expr, CompileError> {
        let mut base = self.parse_atom()?;
        loop {
            match self.peek_kind() {
                TokenKind::Dot => {
                    let sp = self.bump().span;
                    let (attr, _) = self.expect_ident()?;
                    base = Expr::Attr {
                        base: Box::new(base),
                        attr,
                        span: sp,
                    };
                }
                TokenKind::LBracket => {
                    let sp = self.bump().span;
                    let mut indices = Vec::new();
                    while !matches!(self.peek_kind(), TokenKind::RBracket | TokenKind::Eof) {
                        indices.push(self.parse_expr()?);
                        if matches!(self.peek_kind(), TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RBracket)?;
                    base = Expr::Subscript {
                        base: Box::new(base),
                        indices,
                        span: sp,
                    };
                }
                TokenKind::LParen => {
                    let sp = self.bump().span;
                    let args = self.parse_call_args()?;
                    self.expect(&TokenKind::RParen)?;
                    base = Expr::Call {
                        func: Box::new(base),
                        args,
                        span: sp,
                    };
                }
                _ => break,
            }
        }
        Ok(base)
    }

    fn parse_atom(&mut self) -> Result<Expr, CompileError> {
        let sp = self.cur().span;
        match &self.cur().kind {
            TokenKind::Ident(s) => {
                let s = s.clone();
                self.bump();
                Ok(Expr::Ident(s, sp))
            }
            TokenKind::Int(s) => {
                let s = s.clone();
                self.bump();
                Ok(Expr::IntLit(s, sp))
            }
            TokenKind::Str(s) => {
                let s = s.clone();
                self.bump();
                Ok(Expr::StrLit(s, sp))
            }
            TokenKind::TrueKw => {
                self.bump();
                Ok(Expr::BoolLit(true, sp))
            }
            TokenKind::FalseKw => {
                self.bump();
                Ok(Expr::BoolLit(false, sp))
            }
            TokenKind::NoneKw => {
                self.bump();
                Ok(Expr::NoneLit(sp))
            }
            TokenKind::Ellipsis => {
                self.bump();
                Ok(Expr::Ellipsis(sp))
            }
            TokenKind::LBracket => {
                self.bump();
                let mut items = Vec::new();
                while !matches!(self.peek_kind(), TokenKind::RBracket | TokenKind::Eof) {
                    items.push(self.parse_expr()?);
                    if matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect(&TokenKind::RBracket)?;
                Ok(Expr::List(items, sp))
            }
            TokenKind::LParen => {
                self.bump();
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RParen)?;
                Ok(inner)
            }
            other => Err(CompileError::new(
                Some(sp),
                format!("unexpected token in expression: {other:?}"),
            )),
        }
    }
}
