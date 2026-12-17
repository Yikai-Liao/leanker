// SPDX-License-Identifier: BSD-2-Clause

//! Expression precedence parsing for the restricted Python subset.

use super::parser::{BinOp, Expr, Parser, UnaryOp};
use crate::lang::CompileError;
use crate::lang::lexer::TokenKind;

impl<'a> Parser<'a> {
    pub(super) fn parse_gencomp(
        &mut self,
        body: Expr,
        span: crate::lang::Span,
    ) -> Result<Expr, CompileError> {
        self.expect(&TokenKind::For)?;
        let (var, _) = self.expect_ident()?;
        self.expect(&TokenKind::In)?;
        let domain = self.parse_bitor()?;
        let guard = if matches!(self.peek_kind(), TokenKind::If) {
            self.bump();
            Some(Box::new(self.parse_or()?))
        } else {
            None
        };
        Ok(Expr::GenComp {
            body: Box::new(body),
            var,
            domain: Box::new(domain),
            guard,
            span,
        })
    }
    pub(super) fn parse_expr(&mut self) -> Result<Expr, CompileError> {
        if matches!(self.peek_kind(), TokenKind::Lambda) {
            return self.parse_lambda();
        }
        let body = self.parse_or()?;
        if matches!(self.peek_kind(), TokenKind::If) {
            let span = self.bump().span;
            let cond = self.parse_or()?;
            self.expect(&TokenKind::Else)?;
            let else_branch = self.parse_expr()?;
            return Ok(Expr::IfExpr {
                cond: Box::new(cond),
                then_branch: Box::new(body),
                else_branch: Box::new(else_branch),
                span,
            });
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
        let mut comparisons = Vec::new();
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
            comparisons.push((op, lhs, rhs, sp));
            lhs = comparisons.last().unwrap().2.clone();
        }
        if comparisons.is_empty() {
            return Ok(lhs);
        }
        let mut out = {
            let (op, left, right, sp) = comparisons.remove(0);
            Expr::Binary {
                op,
                lhs: Box::new(left),
                rhs: Box::new(right),
                span: sp,
            }
        };
        for (op, left, right, sp) in comparisons {
            let cmp = Expr::Binary {
                op,
                lhs: Box::new(left),
                rhs: Box::new(right),
                span: sp,
            };
            out = Expr::Binary {
                op: BinOp::And,
                lhs: Box::new(out),
                rhs: Box::new(cmp),
                span: sp,
            };
        }
        Ok(out)
    }

    fn parse_bitor(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_bitxor()?;
        while matches!(self.peek_kind(), TokenKind::Pipe) {
            let sp = self.bump().span;
            let rhs = self.parse_bitxor()?;
            lhs = Expr::Binary {
                op: BinOp::BitOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.peek_kind(), TokenKind::Caret) {
            let sp = self.bump().span;
            let rhs = self.parse_bitand()?;
            lhs = Expr::Binary {
                op: BinOp::BitXor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }
    fn parse_bitand(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_shift()?;
        while matches!(self.peek_kind(), TokenKind::Amp) {
            let sp = self.bump().span;
            let rhs = self.parse_shift()?;
            lhs = Expr::Binary {
                op: BinOp::BitAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, CompileError> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Shl => BinOp::Shl,
                TokenKind::Shr => BinOp::Shr,
                _ => break,
            };
            let sp = self.bump().span;
            let rhs = self.parse_add()?;
            lhs = Expr::Binary {
                op,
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
                TokenKind::SlashSlash => BinOp::FloorDiv,
                TokenKind::Percent => BinOp::Mod,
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
            TokenKind::Tilde => Some(UnaryOp::BitNot),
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
                if matches!(self.peek_kind(), TokenKind::For) {
                    let comp = self.parse_gencomp(inner, sp)?;
                    self.expect(&TokenKind::RParen)?;
                    Ok(comp)
                } else if matches!(self.peek_kind(), TokenKind::Comma) {
                    let mut items = vec![inner];
                    while matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                        if matches!(self.peek_kind(), TokenKind::RParen) {
                            break;
                        }
                        items.push(self.parse_expr()?);
                    }
                    self.expect(&TokenKind::RParen)?;
                    Ok(Expr::Tuple(items, sp))
                } else {
                    self.expect(&TokenKind::RParen)?;
                    Ok(inner)
                }
            }
            other => Err(CompileError::new(
                Some(sp),
                format!("unexpected token in expression: {other:?}"),
            )),
        }
    }
}
