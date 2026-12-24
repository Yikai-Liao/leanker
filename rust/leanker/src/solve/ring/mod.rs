// SPDX-License-Identifier: BSD-2-Clause

//! Certifying multivariate Horner polynomial normalizer (`lk.ring`).
//!
//! Normalizes polynomial expressions over concrete (`Nat`, `Int`) and abstract
//! (`[CommRing R]`, `[CommSemiring R]`) carriers into canonical recursive Horner form
//! `H ::= Const(c) | Horner(p, x, q)` (`p * x + q` with `p != 0`, `var(p) >= x`, `var(q) > x`)
//! using DAG memoization (`norm_dag: HashMap<ExprId, NormTerm>`) and `O(log |c|)` binary-digit
//! scalar arithmetic so `2^35`-scale shared-`let` DAGs certify in linear `O(D)` steps.

mod cert;
mod engine;
mod inst;
mod poly;

pub use engine::prove_ring;
