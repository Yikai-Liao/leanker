// SPDX-License-Identifier: BSD-2-Clause

//! Certifying Fourier-Motzkin linear arithmetic solver (`lk.linarith`).
//!
//! Combines exact Fourier-Motzkin elimination with kernel-verified Farkas certificates.

mod cert;
mod engine;
mod simplex;
#[cfg(test)]
mod tests;

pub use engine::prove_linarith;
