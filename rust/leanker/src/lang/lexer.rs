// SPDX-License-Identifier: BSD-2-Clause

//! Indentation-aware Python 3.12+ subset lexer.

use crate::lang::{CompileError, Span};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TokenKind {
    Ident(String),
    Int(String),
    Str(String),
    Def,
    Class,
    Return,
    Assert,
    Lambda,
    Import,
    From,
    As,
    With,
    Pass,
    Ellipsis,
    TrueKw,
    FalseKw,
    NoneKw,
    And,
    Or,
    Not,
    If,
    Else,
    For,
    In,
    Newline,
    Indent,
    Dedent,
    Eof,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Colon,
    Dot,
    At,
    Arrow,
    Assign,
    Plus,
    Minus,
    Star,
    Pow,
    Slash,
    SlashSlash,
    Percent,
    Caret,
    Shl,
    Shr,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    Amp,
    Pipe,
    Tilde,
}

#[derive(Clone, Debug)]
pub(crate) struct Token {
    pub(crate) kind: TokenKind,
    pub(crate) span: Span,
}

pub(crate) fn tokenize(src: &str) -> Result<Vec<Token>, CompileError> {
    let bytes = src.as_bytes();
    let mut pos = 0usize;
    let mut line = 1u32;
    let mut col = 1u32;
    let mut indents = vec![0usize];
    let mut paren_depth = 0usize;
    let mut at_line_start = true;
    let mut emitted_on_line = false;
    let mut out = Vec::new();

    while pos < bytes.len() {
        if at_line_start && paren_depth == 0 {
            loop {
                let start_line = line;
                let mut indent = 0usize;
                while pos < bytes.len() && bytes[pos] == b' ' {
                    indent += 1;
                    pos += 1;
                    col += 1;
                }
                if pos < bytes.len() && bytes[pos] == b'\t' {
                    return Err(CompileError::new(
                        Some(Span { line, col }),
                        "tabs are forbidden in indentation",
                    ));
                }
                if pos >= bytes.len() {
                    at_line_start = false;
                    break;
                }
                if bytes[pos] == b'#' {
                    while pos < bytes.len() && bytes[pos] != b'\n' {
                        pos += 1;
                    }
                    continue;
                }
                if bytes[pos] == b'\r' || bytes[pos] == b'\n' {
                    if bytes[pos] == b'\r' {
                        pos += 1;
                    }
                    if pos < bytes.len() && bytes[pos] == b'\n' {
                        pos += 1;
                    }
                    line += 1;
                    col = 1;
                    continue;
                }
                let sp = Span {
                    line: start_line,
                    col: 1,
                };
                let top = *indents.last().unwrap_or(&0);
                if indent > top {
                    indents.push(indent);
                    out.push(Token {
                        kind: TokenKind::Indent,
                        span: sp,
                    });
                } else if indent < top {
                    while *indents.last().unwrap_or(&0) > indent {
                        indents.pop();
                        out.push(Token {
                            kind: TokenKind::Dedent,
                            span: sp,
                        });
                    }
                    if *indents.last().unwrap_or(&0) != indent {
                        return Err(CompileError::new(Some(sp), "inconsistent dedent level"));
                    }
                }
                at_line_start = false;
                emitted_on_line = false;
                break;
            }
            if pos >= bytes.len() {
                break;
            }
        }

        let b = bytes[pos];
        let sp = Span { line, col };
        match b {
            b' ' | b'\t' => {
                pos += 1;
                col += 1;
            }
            b'\\' => {
                pos += 1;
                if pos < bytes.len() && bytes[pos] == b'\r' {
                    pos += 1;
                }
                if pos < bytes.len() && bytes[pos] == b'\n' {
                    pos += 1;
                    line += 1;
                    col = 1;
                } else {
                    return Err(CompileError::new(
                        Some(Span { line, col: col + 1 }),
                        "expected newline after line-continuation `\\`",
                    ));
                }
            }
            b'#' => {
                while pos < bytes.len() && bytes[pos] != b'\n' {
                    pos += 1;
                }
            }
            b'\r' | b'\n' => {
                if b == b'\r' {
                    pos += 1;
                }
                if pos < bytes.len() && bytes[pos] == b'\n' {
                    pos += 1;
                }
                line += 1;
                col = 1;
                if paren_depth == 0 {
                    if emitted_on_line {
                        out.push(Token {
                            kind: TokenKind::Newline,
                            span: sp,
                        });
                        emitted_on_line = false;
                    }
                    at_line_start = true;
                }
            }
            b'(' | b'[' | b'{' => {
                paren_depth += 1;
                pos += 1;
                col += 1;
                let kind = match b {
                    b'(' => TokenKind::LParen,
                    b'[' => TokenKind::LBracket,
                    _ => TokenKind::LBrace,
                };
                out.push(Token { kind, span: sp });
                emitted_on_line = true;
            }
            b')' | b']' | b'}' => {
                if paren_depth == 0 {
                    return Err(CompileError::new(Some(sp), "unmatched closing delimiter"));
                }
                paren_depth -= 1;
                pos += 1;
                col += 1;
                let kind = match b {
                    b')' => TokenKind::RParen,
                    b']' => TokenKind::RBracket,
                    _ => TokenKind::RBrace,
                };
                out.push(Token { kind, span: sp });
                emitted_on_line = true;
            }
            b'"' | b'\'' => {
                let (s, new_pos, new_line, new_col) = lex_str(src, pos, line, col, false)?;
                pos = new_pos;
                line = new_line;
                col = new_col;
                out.push(Token {
                    kind: TokenKind::Str(s),
                    span: sp,
                });
                emitted_on_line = true;
            }
            b'r' | b'R' if pos + 1 < bytes.len() && matches!(bytes[pos + 1], b'"' | b'\'') => {
                let (s, new_pos, new_line, new_col) = lex_str(src, pos + 1, line, col + 1, true)?;
                pos = new_pos;
                line = new_line;
                col = new_col;
                out.push(Token {
                    kind: TokenKind::Str(s),
                    span: sp,
                });
                emitted_on_line = true;
            }
            b'0'..=b'9' => {
                let mut num = String::new();
                while pos < bytes.len() && (bytes[pos].is_ascii_digit() || bytes[pos] == b'_') {
                    if bytes[pos] != b'_' {
                        num.push(bytes[pos] as char);
                    }
                    pos += 1;
                    col += 1;
                }
                if pos + 1 < bytes.len() && bytes[pos] == b'.' && bytes[pos + 1].is_ascii_digit() {
                    return Err(CompileError::new(
                        Some(sp),
                        "floating-point literals are unsupported; use `lk.Rat(p, q)` instead of IEEE-754 floats",
                    ));
                }
                out.push(Token {
                    kind: TokenKind::Int(num),
                    span: sp,
                });
                emitted_on_line = true;
            }
            _ if b.is_ascii_alphabetic() || b == b'_' => {
                let start = pos;
                while pos < bytes.len()
                    && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_')
                {
                    pos += 1;
                    col += 1;
                }
                let word = &src[start..pos];
                let kind = match word {
                    "def" => TokenKind::Def,
                    "class" => TokenKind::Class,
                    "return" => TokenKind::Return,
                    "assert" => TokenKind::Assert,
                    "lambda" => TokenKind::Lambda,
                    "import" => TokenKind::Import,
                    "from" => TokenKind::From,
                    "as" => TokenKind::As,
                    "with" => TokenKind::With,
                    "pass" => TokenKind::Pass,
                    "True" => TokenKind::TrueKw,
                    "False" => TokenKind::FalseKw,
                    "None" => TokenKind::NoneKw,
                    "and" => TokenKind::And,
                    "or" => TokenKind::Or,
                    "not" => TokenKind::Not,
                    "if" => TokenKind::If,
                    "else" => TokenKind::Else,
                    "for" => TokenKind::For,
                    "in" => TokenKind::In,
                    _ => TokenKind::Ident(word.to_owned()),
                };
                out.push(Token { kind, span: sp });
                emitted_on_line = true;
            }
            _ => {
                if b == b'.'
                    && pos + 2 < bytes.len()
                    && bytes[pos + 1] == b'.'
                    && bytes[pos + 2] == b'.'
                {
                    pos += 3;
                    col += 3;
                    out.push(Token {
                        kind: TokenKind::Ellipsis,
                        span: sp,
                    });
                    emitted_on_line = true;
                    continue;
                }
                let next = bytes.get(pos + 1).copied();
                let (kind, width) = match (b, next) {
                    (b'-', Some(b'>')) => (TokenKind::Arrow, 2),
                    (b'*', Some(b'*')) => (TokenKind::Pow, 2),
                    (b'/', Some(b'/')) => (TokenKind::SlashSlash, 2),
                    (b'<', Some(b'<')) => (TokenKind::Shl, 2),
                    (b'>', Some(b'>')) => (TokenKind::Shr, 2),
                    (b'=', Some(b'=')) => (TokenKind::EqEq, 2),
                    (b'!', Some(b'=')) => (TokenKind::NotEq, 2),
                    (b'<', Some(b'=')) => (TokenKind::Le, 2),
                    (b'>', Some(b'=')) => (TokenKind::Ge, 2),
                    (b'=', _) => (TokenKind::Assign, 1),
                    (b',', _) => (TokenKind::Comma, 1),
                    (b':', _) => (TokenKind::Colon, 1),
                    (b'.', _) => (TokenKind::Dot, 1),
                    (b'@', _) => (TokenKind::At, 1),
                    (b'+', _) => (TokenKind::Plus, 1),
                    (b'-', _) => (TokenKind::Minus, 1),
                    (b'*', _) => (TokenKind::Star, 1),
                    (b'/', _) => (TokenKind::Slash, 1),
                    (b'%', _) => (TokenKind::Percent, 1),
                    (b'^', _) => (TokenKind::Caret, 1),
                    (b'<', _) => (TokenKind::Lt, 1),
                    (b'>', _) => (TokenKind::Gt, 1),
                    (b'&', _) => (TokenKind::Amp, 1),
                    (b'|', _) => (TokenKind::Pipe, 1),
                    (b'~', _) => (TokenKind::Tilde, 1),
                    _ => {
                        return Err(CompileError::new(
                            Some(sp),
                            format!("unexpected character `{}`", b as char),
                        ));
                    }
                };
                pos += width;
                col += width as u32;
                out.push(Token { kind, span: sp });
                emitted_on_line = true;
            }
        }
    }

    if paren_depth != 0 {
        return Err(CompileError::new(
            Some(Span { line, col }),
            "unclosed parenthesis/bracket",
        ));
    }
    let eof_sp = Span { line, col };
    if emitted_on_line {
        out.push(Token {
            kind: TokenKind::Newline,
            span: eof_sp,
        });
    }
    while indents.len() > 1 {
        indents.pop();
        out.push(Token {
            kind: TokenKind::Dedent,
            span: eof_sp,
        });
    }
    out.push(Token {
        kind: TokenKind::Eof,
        span: eof_sp,
    });
    Ok(out)
}

fn lex_str(
    src: &str,
    mut pos: usize,
    mut line: u32,
    mut col: u32,
    raw: bool,
) -> Result<(String, usize, u32, u32), CompileError> {
    let bytes = src.as_bytes();
    let start_sp = Span { line, col };
    let q = bytes[pos];
    let triple = pos + 2 < bytes.len() && bytes[pos + 1] == q && bytes[pos + 2] == q;
    if triple {
        pos += 3;
        col += 3;
    } else {
        pos += 1;
        col += 1;
    }
    let mut buf = String::new();
    while pos < bytes.len() {
        if triple {
            if pos + 2 < bytes.len()
                && bytes[pos] == q
                && bytes[pos + 1] == q
                && bytes[pos + 2] == q
            {
                pos += 3;
                col += 3;
                return Ok((buf, pos, line, col));
            }
        } else if bytes[pos] == q {
            pos += 1;
            col += 1;
            return Ok((buf, pos, line, col));
        } else if bytes[pos] == b'\n' {
            return Err(CompileError::new(
                Some(start_sp),
                "unterminated single-line string literal",
            ));
        }

        if !raw && bytes[pos] == b'\\' {
            pos += 1;
            col += 1;
            if pos >= bytes.len() {
                break;
            }
            let esc = bytes[pos];
            pos += 1;
            col += 1;
            match esc {
                b'n' => buf.push('\n'),
                b'r' => buf.push('\r'),
                b't' => buf.push('\t'),
                b'\\' => buf.push('\\'),
                b'"' => buf.push('"'),
                b'\'' => buf.push('\''),
                b'x' if pos + 1 < bytes.len() => {
                    let hex = &src[pos..pos + 2];
                    let v = u8::from_str_radix(hex, 16)
                        .map_err(|_| CompileError::new(Some(start_sp), "bad \\x escape"))?;
                    buf.push(v as char);
                    pos += 2;
                    col += 2;
                }
                other => {
                    buf.push('\\');
                    buf.push(other as char);
                }
            }
            continue;
        }

        let ch = src[pos..].chars().next().unwrap();
        pos += ch.len_utf8();
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
        buf.push(ch);
    }
    Err(CompileError::new(
        Some(start_sp),
        "unterminated string literal",
    ))
}
