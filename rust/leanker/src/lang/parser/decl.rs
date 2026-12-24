// SPDX-License-Identifier: BSD-2-Clause

//! Module imports, decorators, and declaration parsing.

use crate::lang::CompileError;
use crate::lang::lexer::TokenKind;
use crate::lang::parser::*;

impl<'a> Parser<'a> {
    pub(super) fn parse_all(&mut self) -> Result<Module, CompileError> {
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
            if matches!(self.peek_kind(), TokenKind::LBracket) {
                self.bump();
                while !matches!(self.peek_kind(), TokenKind::RBracket | TokenKind::Eof) {
                    fields.push((None, self.parse_expr()?));
                    if matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect(&TokenKind::RBracket)?;
            } else if matches!(self.peek_kind(), TokenKind::LParen) {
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
}
