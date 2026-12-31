// SPDX-License-Identifier: BSD-2-Clause
//! Runtime-only contract mounting and concrete checked witnesses.

pub use leanker_macros::{ensures, partial, refines, requires};

/// Mount detached predicates from `specs/mod.rs` beside the invoking module.
/// Call at crate root. The default uses the real module only under `cfg(test)`.
/// Use `runtime` if your crate has a `runtime-contracts` feature forwarding to
/// `leanker/runtime-contracts`, `pub` for an always-mounted public module, or
/// `inline` to provide the empty module in a crate using only inline predicates.
#[macro_export]
macro_rules! specs {
    () => {
        #[cfg(test)]
        pub(crate) mod specs;
        #[cfg(not(test))]
        $crate::specs!(inline);
    };
    (inline) => {
        #[doc(hidden)]
        pub(crate) mod specs {}
    };
    (pub) => {
        pub mod specs;
    };
    (runtime) => {
        #[cfg(any(test, feature = "runtime-contracts"))]
        pub mod specs;
        #[cfg(not(any(test, feature = "runtime-contracts")))]
        #[doc(hidden)]
        pub mod specs {}
    };
}

/// Mount a crate's detached proof tests from `proofs/mod.rs` in test builds.
#[macro_export]
macro_rules! proofs {
    () => {
        #[cfg(test)]
        mod proofs;
    };
}

/// A privately constructed witness carrying concrete operands checked at runtime.
/// The type parameter identifies the predicate's shape, not its operands. This
/// is not evidence of kernel admission or static verification of Rust code.
#[derive(Debug)]
#[must_use = "a proof cut must feed the conclusion"]
pub struct Proof<P>(P);

/// An ordered pair of operands of a non-strict inequality.
#[derive(Debug, PartialEq, Eq)]
pub struct Le<T>(pub T, pub T);

/// The operands of an equality.
#[derive(Debug, PartialEq, Eq)]
pub struct Equal<T>(pub T, pub T);

/// Names an intermediate witness without changing its operands.
pub fn have<P>(step: Proof<P>) -> Proof<P> {
    step
}

/// Opens a witness to inspect the actual operands that were checked.
pub fn obtain<P>(fact: Proof<P>) -> P {
    fact.0
}

/// Checks a concrete unsigned inequality, panicking if it does not hold.
pub fn by_omega(left: u128, right: u128) -> Proof<Le<u128>> {
    assert!(left <= right, "inequality does not hold");
    Proof(Le(left, right))
}

/// Checks concrete bit-vector equality, panicking if the vectors differ.
pub fn by_bv<const N: usize>(left: [u64; N], right: [u64; N]) -> Proof<Equal<[u64; N]>> {
    assert_eq!(left, right);
    Proof(Equal(left, right))
}

/// Composes two checked inequalities. Panics if their middle operands differ.
pub fn calc(first: Proof<Le<u128>>, second: Proof<Le<u128>>) -> Proof<Le<u128>> {
    let Le(a, b) = first.0;
    let Le(c, d) = second.0;
    assert_eq!(b, c, "disconnected inequality chain");
    Proof(Le(a, d))
}
