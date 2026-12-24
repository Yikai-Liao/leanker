// SPDX-License-Identifier: BSD-2-Clause

//! Restricted Python syntax trees and module parsing.

mod ast;
mod core;
mod decl;
mod stmt;

pub(crate) use ast::*;
pub(crate) use core::{Parser, parse_module};
