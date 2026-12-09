// SPDX-License-Identifier: BSD-2-Clause

//! Zero-dependency Python 3.12+ `lk` static parser, `dct8::Heap`-backed compilation
//! scope, and domain-agnostic CIC kernel lowerer.

mod expr_lower;
pub mod inductive;
pub mod lexer;
pub mod lower;
pub mod parser;
mod synth;

use std::collections::HashMap;
use std::fmt;

use dct8::Heap;

use crate::env::Environment;
use crate::expr::ExprId;
use crate::level::NameId;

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

/// Source span for diagnostics (`1`-based line and column).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Span {
    /// 1-based line number.
    pub line: u32,
    /// 1-based byte column.
    pub col: u32,
}

/// Kernel metadata and lowered CIC expression IDs of a single Python-compiled declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledDecl {
    /// Canonical Lean constant name string.
    pub export_name: String,
    /// Interned `NameId` in `env.names`.
    pub name: NameId,
    /// Universe parameter `NameId`s.
    pub level_params: Vec<NameId>,
    /// Closed CIC type `ExprId`.
    pub ty: ExprId,
    /// Closed CIC value / proof term `ExprId`.
    pub value: ExprId,
    /// `true` for `@lk.theorem`, `false` for `def` / `struct` / `inductive` / `axiom`.
    pub is_theorem: bool,
}

/// Summary of declarations compiled and verified from a Python `lk` module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CompileReport {
    /// Exported Lean constant names verified and inserted into [`Environment`].
    pub compiled_constants: Vec<String>,
    /// Detailed CIC types and proof/definition values for strict `.olean` equivalence auditing.
    pub compiled_decls: Vec<CompiledDecl>,
    /// `true` if any declaration in `CompileMode::Check` discharged a goal via `lk.todo()`.
    pub has_todo_holes: bool,
}

/// Frontend compilation error covering lexing, parsing, lowering, and kernel typechecking.
#[derive(Clone, Debug)]
pub struct CompileError {
    /// Source location if anchored to a specific token/expression.
    pub span: Option<Span>,
    /// Diagnostic message.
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

/// Parses, lowers, and kernel-typechecks a Python 3.12+ `lk` module inside a single-owner
/// `dct8::Heap` tracing GC session.
pub fn compile_module_in_session(
    env: &mut Environment,
    heap: &mut Heap,
    const_axiom_masks: &mut HashMap<NameId, u32>,
    axiom_names: &mut Vec<String>,
    source: &str,
    mode: CompileMode,
) -> Result<CompileReport, CompileError> {
    let ast_root = heap.scope(|scope| {
        let tokens = lexer::tokenize(source)?;
        let parsed = parser::parse_module(&tokens)?;
        let gc_mod = scope.alloc(parsed);
        Ok::<_, CompileError>(scope.pin(gc_mod))
    })?;
    let module_snapshot = heap.scope(|scope| (*scope.load_root(&ast_root)).clone());
    let res = lower::lower_module(
        env,
        heap,
        const_axiom_masks,
        axiom_names,
        &module_snapshot,
        mode,
    );
    heap.unpin(ast_root);
    res
}

/// Parses, lowers, and kernel-typechecks a Python 3.12+ `lk` module in `Verify` mode,
/// updating `const_axiom_masks` with each newly admitted constant's transitive mask.
pub fn compile_module_with_masks(
    env: &mut Environment,
    const_axiom_masks: &mut HashMap<NameId, u32>,
    source: &str,
) -> Result<CompileReport, CompileError> {
    let mut heap = Heap::new();
    let mut axiom_names = env.axiom_names();
    compile_module_in_session(
        env,
        &mut heap,
        const_axiom_masks,
        &mut axiom_names,
        source,
        CompileMode::Verify,
    )
}

/// Convenience wrapper compiling a Python 3.12+ `lk` module in `Verify` mode.
pub fn compile_module(env: &mut Environment, source: &str) -> Result<CompileReport, CompileError> {
    let mut masks = HashMap::new();
    compile_module_with_masks(env, &mut masks, source)
}
