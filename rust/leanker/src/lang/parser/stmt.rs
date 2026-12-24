// SPDX-License-Identifier: BSD-2-Clause

//! Statement suites and pattern matching.

use crate::lang::CompileError;
use crate::lang::lexer::TokenKind;
use crate::lang::parser::*;

impl<'a> Parser<'a> {
    pub(super) fn parse_suite(&mut self) -> Result<Vec<Stmt>, CompileError> {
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
            TokenKind::Ident(_) if matches!(self.peek_at(1), TokenKind::Comma) => {
                let (witness, span) = self.expect_ident()?;
                self.bump();
                let (hyp, _) = self.expect_ident()?;
                self.expect(&TokenKind::Assign)?;
                let value = self.parse_expr()?;
                self.expect(&TokenKind::Newline)?;
                Ok(Stmt::Obtain {
                    witness,
                    hyp,
                    value,
                    span,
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
}
