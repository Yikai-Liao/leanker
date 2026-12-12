// SPDX-License-Identifier: BSD-2-Clause

//! Zero-dependency Python 3.12+ `lk` static frontend diagnostics, lexical tokens,
//! AST representation, and CIC kernel lowering pipeline.

pub mod lexer;
pub mod parser;

use std::fmt;

/// Bitmask flag stamped into `const_axiom_masks` whenever `lk.todo()` is used in `Check` mode.
pub const TODO_HOLE_BIT: u32 = 1u32 << 29;

/// Compilation strictness tier (`lk.check` vs `lk.verify`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompileMode {
    /// Interactive exploration (`lk.check`): allows `lk.todo()` holes (tainting masks).
    Check,
    /// Production certification (`lk.verify`): rejects `lk.todo()` immediately.
    Verify,
}

/// Source span for diagnostics (`1`-based line and byte column).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Span {
    /// 1-based line number.
    pub line: u32,
    /// 1-based byte column.
    pub col: u32,
}

/// Frontend compilation error covering lexing, parsing, lowering, and kernel typechecking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompileError {
    /// Source location if anchored to a specific token or expression.
    pub span: Option<Span>,
    /// Diagnostic message.
    pub message: String,
}

impl CompileError {
    /// Creates a diagnostic error optionally anchored at `span`.
    pub fn new(span: Option<Span>, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
        }
    }
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(s) = self.span {
            write!(f, "line {}, col {}: {}", s.line, s.col, self.message)
        } else {
            write!(f, "{}", self.message)
        }
    }
}

impl std::error::Error for CompileError {}
