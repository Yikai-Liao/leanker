// SPDX-License-Identifier: BSD-2-Clause

//! Indentation-aware Python 3.12+ subset lexer for `leanker` (`lk`).

use crate::lang::{CompileError, Span};

/// Lexical token categories emitted by the Python 3.12+ subset tokenizer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    /// ASCII identifier (non-keyword).
    Ident(String),
    /// Non-negative decimal integer literal (underscore separators stripped).
    Int(String),
    /// String literal (single, double, raw, or triple-quoted).
    Str(String),
    /// `def` keyword.
    Def,
    /// `class` keyword.
    Class,
    /// `return` keyword.
    Return,
    /// `assert` keyword.
    Assert,
    /// `lambda` keyword.
    Lambda,
    /// `import` keyword.
    Import,
    /// `from` keyword.
    From,
    /// `as` keyword.
    As,
    /// `with` keyword.
    With,
    /// `pass` keyword.
    Pass,
    /// `...` ellipsis token.
    Ellipsis,
    /// `True` boolean literal keyword.
    TrueKw,
    /// `False` boolean literal keyword.
    FalseKw,
    /// `None` literal keyword.
    NoneKw,
    /// `and` logical operator keyword.
    And,
    /// `or` logical operator keyword.
    Or,
    /// `not` logical operator keyword.
    Not,
    /// `if` keyword.
    If,
    /// `else` keyword.
    Else,
    /// Logical line terminator outside parenthesized expressions.
    Newline,
    /// Indentation increase token.
    Indent,
    /// Indentation decrease token.
    Dedent,
    /// End-of-file sentinel token.
    Eof,
    /// `(` delimiter.
    LParen,
    /// `)` delimiter.
    RParen,
    /// `[` delimiter.
    LBracket,
    /// `]` delimiter.
    RBracket,
    /// `{` delimiter.
    LBrace,
    /// `}` delimiter.
    RBrace,
    /// `,` separator.
    Comma,
    /// `:` separator.
    Colon,
    /// `.` attribute/module dot.
    Dot,
    /// `@` decorator prefix.
    At,
    /// `->` return annotation arrow.
    Arrow,
    /// `=` assignment operator.
    Assign,
    /// `+` operator.
    Plus,
    /// `-` operator.
    Minus,
    /// `*` operator.
    Star,
    /// `**` exponentiation operator.
    Pow,
    /// `/` division operator.
    Slash,
    /// `==` equality operator.
    EqEq,
    /// `!=` inequality operator.
    NotEq,
    /// `<` comparison operator.
    Lt,
    /// `<=` comparison operator.
    Le,
    /// `>` comparison operator.
    Gt,
    /// `>=` comparison operator.
    Ge,
    /// `&` conjunction / bitwise-and operator.
    Amp,
    /// `|` union / disjunction operator.
    Pipe,
    /// `~` negation operator.
    Tilde,
}

/// Source-anchored lexical token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    /// Categorized token payload.
    pub kind: TokenKind,
    /// 1-based start line and byte column.
    pub span: Span,
}

/// Tokenizes Python 3.12+ `lk` source text into an indentation-structured token stream.
pub fn tokenize(src: &str) -> Result<Vec<Token>, CompileError> {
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

        let Some(ch) = src[pos..].chars().next() else {
            break;
        };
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tokenizes_indents_implicit_continuations_strings_and_operators() {
        let src = r#"@lk.theorem
def add_eq(
    a: lk.Nat,
    b: lk.Nat,
) -> lk.Prop:
    """Docstring
    spanning two lines."""
    x = 1_000 + 2 ** 3
    s = r"raw\n"
    return a + b == b + a
"#;
        let kinds: Vec<TokenKind> = tokenize(src)
            .expect("valid Python 3.12 subset")
            .into_iter()
            .map(|t| t.kind)
            .collect();

        assert_eq!(kinds[0], TokenKind::At);
        assert!(kinds.contains(&TokenKind::Arrow));
        assert!(kinds.contains(&TokenKind::Indent));
        assert!(kinds.contains(&TokenKind::Dedent));
        assert!(kinds.contains(&TokenKind::Int("1000".to_owned())));
        assert!(kinds.contains(&TokenKind::Pow));
        assert!(kinds.contains(&TokenKind::EqEq));
        assert!(kinds.contains(&TokenKind::Str("raw\\n".to_owned())));
        assert_eq!(kinds.last(), Some(&TokenKind::Eof));
    }

    #[test]
    fn rejects_tabs_inconsistent_dedents_and_unclosed_delimiters() {
        assert!(tokenize("def f():\n\tpass\n").is_err());
        assert!(tokenize("def f():\n    x = 1\n  return x\n").is_err());
        assert!(tokenize("def f(x:\n").is_err());
        assert!(tokenize("x = \"unterminated\n").is_err());
    }
}
