// SPDX-License-Identifier: BSD-2-Clause

//! Stratum 0 (`syntax`): closed De Bruijn syntax, universe levels, BigNat literals, and `Theory`.
//!
//! Architectural contracts enforced mechanically by `policy.toml`:
//! - Upward-blind foundation: zero imports from `nbe`, `check`, `io`, `open`, `solve`, `lang`,
//!   `driver`, or `perf`.
//! - Paradigm P3: passive value types expose only `const fn` scalar projections; all parsing,
//!   canonicalization, and algebraic operations are stateless module-scoped free functions.
//! - Deterministic TCB purity: zero `unsafe`, `thread_local!`, interior mutability, `Arc`/`Rc`,
//!   or randomized hash seeds.

pub mod nat;

pub use crate::syntax::nat::{
    NatLit, NatOp, eval_nat_binop, eval_nat_pool_bin, eval_nat_pool_shr_land, eval_nat_pool_succ,
    nat_add, nat_bitwise, nat_cmp, nat_div_rem, nat_from_u32_limbs, nat_gcd, nat_mul, nat_pow,
    nat_pred, nat_shl, nat_shr, nat_shr_u64, nat_sub, nat_succ, parse_decimal_nat,
};
