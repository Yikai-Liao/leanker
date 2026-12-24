// SPDX-License-Identifier: BSD-2-Clause

//! Zero-dependency Python 3.12+ `lk` parser and CIC kernel lowerer.

mod calc;
mod comprehension;
mod decl_meta;
mod expr_lower;
mod have_usage;
pub mod inductive;
pub mod lexer;
pub mod lower;
mod motive;
mod obtain;
mod operator_lower;
mod parse_expr;
pub mod parser;
mod report;
mod synth;

use crate::syntax::NameId;
use crate::syntax::theory::Environment;
use std::collections::HashMap;

pub use report::{CompileError, CompileMode, CompileReport, CompiledDecl, Span};

/// Bit used to mark expressions containing a TODO hole.
pub const TODO_HOLE_BIT: u32 = 1u32 << 29;

/// Compiles a module using caller-owned admission state.
pub fn compile_module_in_session(
    env: &mut Environment,
    masks: &mut HashMap<NameId, u32>,
    axioms: &mut Vec<String>,
    source: &str,
    mode: CompileMode,
) -> Result<CompileReport, CompileError> {
    let tokens = lexer::tokenize(source)?;
    let parsed = parser::parse_module(&tokens)?;
    lower::lower_module(env, masks, axioms, &parsed, mode)
}

/// Compiles a module with caller-provided declaration masks.
pub fn compile_module_with_masks(
    env: &mut Environment,
    masks: &mut HashMap<NameId, u32>,
    source: &str,
) -> Result<CompileReport, CompileError> {
    let mut axioms = env.axiom_names();
    compile_module_in_session(env, masks, &mut axioms, source, CompileMode::Verify)
}

/// Compiles and verifies a module using a fresh mask table.
pub fn compile_module(env: &mut Environment, source: &str) -> Result<CompileReport, CompileError> {
    compile_module_with_masks(env, &mut HashMap::new(), source)
}
