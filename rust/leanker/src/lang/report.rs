// SPDX-License-Identifier: BSD-2-Clause

use crate::expr::ExprId;
use crate::syntax::NameId;
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Controls whether compiled declarations are checked or verified.
pub enum CompileMode {
    /// Check declarations without requiring proof verification.
    Check,
    /// Verify declarations before admitting them.
    Verify,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
/// Source location of a compile error.
pub struct Span {
    /// One-based source line.
    pub line: u32,
    /// One-based source column.
    pub col: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
/// A declaration produced by module compilation.
pub struct CompiledDecl {
    /// External name used to export the declaration.
    pub export_name: String,
    /// Interned declaration name.
    pub name: NameId,
    /// Universe parameters of the declaration.
    pub level_params: Vec<NameId>,
    /// Declaration type.
    pub ty: ExprId,
    /// Declaration value.
    pub value: ExprId,
    /// Whether the declaration is a theorem.
    pub is_theorem: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
/// Results produced by compiling a module.
pub struct CompileReport {
    /// Names of constants compiled.
    pub compiled_constants: Vec<String>,
    /// Compiled declarations and their kernel expressions.
    pub compiled_decls: Vec<CompiledDecl>,
    /// Whether any compiled declaration contains a TODO hole.
    pub has_todo_holes: bool,
}

#[derive(Clone, Debug)]
/// An error encountered while compiling a module.
pub struct CompileError {
    /// Source location, when available.
    pub span: Option<Span>,
    /// Human-readable error description.
    pub message: String,
}

impl CompileError {
    pub(crate) fn new(span: Option<Span>, message: impl Into<String>) -> Self {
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
