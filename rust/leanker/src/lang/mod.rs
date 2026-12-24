// SPDX-License-Identifier: BSD-2-Clause

//! Zero-dependency Python 3.12+ `lk` parser and CIC kernel lowerer.

mod calc;
mod compile;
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

pub use compile::{
    TODO_HOLE_BIT, compile_module, compile_module_in_session, compile_module_with_masks,
};
pub use report::{CompileError, CompileMode, CompileReport, CompiledDecl, Span};
