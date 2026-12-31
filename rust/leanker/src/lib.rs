// SPDX-License-Identifier: BSD-2-Clause
#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

//! Rust contracts and a feature-gated kernel for checking independent proof artifacts.

mod surface;
pub use crate::surface::*;

#[cfg(feature = "engine")]
mod audit;
#[cfg(feature = "engine")]
pub mod check;
#[cfg(feature = "engine")]
mod compat;
#[cfg(feature = "engine")]
pub mod driver;
#[cfg(feature = "engine")]
pub mod expr;
#[cfg(feature = "engine")]
pub mod induct;
#[cfg(feature = "engine")]
pub mod io;
#[cfg(feature = "engine")]
pub mod nbe;
#[cfg(feature = "engine")]
pub mod perf;
#[cfg(feature = "engine")]
pub mod solve;
#[cfg(feature = "engine")]
pub mod syntax;

#[cfg(feature = "engine")]
pub use crate::compat::*;
