// SPDX-License-Identifier: BSD-2-Clause

//! Parser cursor, token expectations, and call arguments.

use crate::lang::lexer::{Token, TokenKind};
use crate::lang::parser::{CallArg, Module};
use crate::lang::{CompileError, Span};

pub(crate) fn parse_module(tokens: &[Token]) -> Result<Module, CompileError> {
    Parser { tokens, pos: 0 }.parse_all()
}

pub(crate) struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
}

impl<'a> Parser<'a> {
    pub(in crate::lang) fn cur(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    pub(in crate::lang) fn peek_kind(&self) -> &TokenKind {
        &self.cur().kind
    }

    pub(in crate::lang) fn peek_at(&self, delta: usize) -> &TokenKind {
        &self.tokens[(self.pos + delta).min(self.tokens.len() - 1)].kind
    }

    pub(in crate::lang) fn bump(&mut self) -> &Token {
        let t = &self.tokens[self.pos.min(self.tokens.len() - 1)];
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        t
    }

    pub(in crate::lang) fn expect(&mut self, expected: &TokenKind) -> Result<Span, CompileError> {
        if self.peek_kind() == expected {
            Ok(self.bump().span)
        } else {
            Err(CompileError::new(
                Some(self.cur().span),
                format!("expected {:?}, found {:?}", expected, self.peek_kind()),
            ))
        }
    }

    pub(in crate::lang) fn expect_ident(&mut self) -> Result<(String, Span), CompileError> {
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

    pub(super) fn skip_newlines(&mut self) {
        while matches!(self.peek_kind(), TokenKind::Newline) {
            self.bump();
        }
    }

    pub(super) fn skip_to_newline(&mut self) {
        while !matches!(self.peek_kind(), TokenKind::Newline | TokenKind::Eof) {
            self.bump();
        }
        self.skip_newlines();
    }

    pub(in crate::lang) fn parse_call_args(&mut self) -> Result<Vec<CallArg>, CompileError> {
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
                let expr = self.parse_expr()?;
                let expr = if matches!(self.peek_kind(), TokenKind::For) {
                    self.parse_gencomp(expr, self.cur().span)?
                } else {
                    expr
                };
                args.push(CallArg::Pos(expr));
            }
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        Ok(args)
    }
}
