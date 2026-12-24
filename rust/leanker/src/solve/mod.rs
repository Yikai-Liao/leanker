// SPDX-License-Identifier: BSD-2-Clause

//! Certifying proof solvers over the kernel-scoped typechecker.

mod algebra;
pub mod decide;
pub mod linarith;
pub mod omega;
mod proof;
pub mod ring;
pub mod simp;

pub(crate) use algebra::*;
pub use decide::prove_decide;
pub(crate) use decide::{as_eq_open, lookup_const, mk_const_open, open_hyps};
pub use linarith::prove_linarith;
pub use omega::prove_omega;
pub(crate) use proof::{
    CongrSpec, mk_congr, mk_congr_arg, mk_eq_mp, mk_eq_mpr, mk_eq_refl, mk_eq_symm, mk_eq_trans,
};
pub use proof::{HypEntry, SolveError, prove_refl};
pub use ring::prove_ring;
pub use simp::prove_simp;
