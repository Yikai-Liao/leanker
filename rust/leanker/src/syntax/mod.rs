// SPDX-License-Identifier: BSD-2-Clause

//! Stratum 0 (`syntax`): closed De Bruijn syntax, universe levels, BigNat literals, and `Theory`.
//!
//! Architectural contracts enforced mechanically by `policy.toml`:
//! - Upward-blind foundation: zero imports from `nbe`, `check`, `io`, `open`, `solve`, `lang`,
//!   `driver`, or `perf`.
//! - Paradigm P3: passive value and bank types expose only constructors and scalar projections;
//!   all parsing, canonicalization, and algebraic operations are module-scoped free functions.
//! - Deterministic TCB purity: zero `unsafe`, `thread_local!`, interior mutability, `Arc`/`Rc`,
//!   or randomized hash seeds.

pub mod name;
pub mod nat;

pub use crate::syntax::name::{
    ANON_NAME, NameBank, NameId, NameView, format_name, intern_dotted_name, intern_name_num,
    intern_name_str, lookup_dotted_name, lookup_name_num, lookup_name_str, lookup_policy_name,
    name_view, rewind_names,
};
pub use crate::syntax::nat::{
    NatLit, NatOp, eval_nat_binop, eval_nat_pool_bin, eval_nat_pool_shr_land, eval_nat_pool_succ,
    nat_add, nat_bitwise, nat_cmp, nat_div_rem, nat_from_u32_limbs, nat_gcd, nat_mul, nat_pow,
    nat_pred, nat_shl, nat_shr, nat_shr_u64, nat_sub, nat_succ, parse_decimal_nat,
};
