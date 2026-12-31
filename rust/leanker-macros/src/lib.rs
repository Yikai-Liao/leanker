// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! Implementation of the `leanker` facade's checked-at-runtime Rust attributes.
//! Consumers import these through `leanker`, conventionally as `lk`.

use proc_macro::{Delimiter, Ident, Span, TokenStream, TokenTree};

mod expand;
mod parse;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Requires,
    Ensures,
    Refines,
    Partial,
}

impl Kind {
    fn named(name: &str) -> Option<Self> {
        match name {
            "requires" => Some(Self::Requires),
            "ensures" => Some(Self::Ensures),
            "refines" => Some(Self::Refines),
            "partial" => Some(Self::Partial),
            _ => None,
        }
    }
}

fn entry(kind: Kind, args: TokenStream, item: TokenStream) -> TokenStream {
    expand::expand(kind, args, item).unwrap_or_else(|msg| {
        expand::template(
            "compile_error! { __lk_tpl_message }",
            &[(
                "__lk_tpl_message",
                TokenTree::Literal(proc_macro::Literal::string(&msg)).into(),
            )],
        )
    })
}

/// Assert a boolean precondition before taking snapshots or executing the body.
/// Stack the canonical `lk::` attributes contiguously on a synchronous `fn`.
/// Activation follows the crate-root `lk::specs!` mode: default detached specs
/// (`lk::specs!()`) and `lk::specs!(inline, test)` run in test builds of the
/// defining crate; `lk::specs!(runtime)` runs in test builds and when the
/// defining crate's local `runtime-contracts` feature is enabled; and
/// `lk::specs!(inline)` runs in test builds and when `leanker/runtime-contracts`
/// is enabled.
///
/// ```compile_fail
/// # #[macro_export]
/// # macro_rules! __lk_if_active { ($a:block, $b:block) => { $a }; }
/// # pub(crate) mod specs {}
/// use leanker_macros as lk;
/// #[lk::requires(true)]
/// async fn unsupported() {}
/// # fn main() {}
/// ```
/// ```
/// # #[macro_export]
/// # macro_rules! __lk_if_active { ($a:block, $b:block) => { $a }; }
/// # pub(crate) mod specs {}
/// use leanker_macros::{self as lk, partial as rewriter};
/// #[rewriter]
/// #[lk::requires(true)]
/// #[lk::ensures(|r| *r)]
/// fn rewriter_before_group() -> bool { true }
/// fn main() {
///     assert!(rewriter_before_group());
/// }
/// ```
/// ```compile_fail
/// # #[macro_export]
/// # macro_rules! __lk_if_active { ($a:block, $b:block) => { $a }; }
/// # pub(crate) mod specs {}
/// use leanker_macros::{self as lk, partial as rewriter};
/// #[lk::requires(true)]
/// #[rewriter]
/// #[lk::ensures(|r| *r)]
/// fn split_group() -> bool { true }
/// # fn main() {}
/// ```
#[proc_macro_attribute]
pub fn requires(args: TokenStream, item: TokenStream) -> TokenStream {
    entry(Kind::Requires, args, item)
}

/// Assert a postcondition `|res| predicate` where `res` borrows the return value.
/// Use `old(expr)` or `lk::old(expr)` to evaluate an owned snapshot before the
/// body. Do not hide snapshots inside macros or nested binders. Postconditions
/// run on both `return` and `?` exits, but not on unwinding.
///
/// ```compile_fail
/// # #[macro_export]
/// # macro_rules! __lk_if_active { ($a:block, $b:block) => { $a }; }
/// # pub(crate) mod specs {}
/// use leanker_macros as lk;
/// #[lk::ensures(|r| *r == old(*r))]
/// fn result_is_not_pre_state(x: u8) -> u8 { x }
/// # fn main() {}
/// ```
/// ```compile_fail
/// # #[macro_export]
/// # macro_rules! __lk_if_active { ($a:block, $b:block) => { $a }; }
/// # pub(crate) mod specs {}
/// use leanker_macros as lk;
/// #[lk::ensures(|r| *r == old(old(x)))]
/// fn nested_old(x: u8) -> u8 { x }
/// # fn main() {}
/// ```
#[proc_macro_attribute]
pub fn ensures(args: TokenStream, item: TokenStream) -> TokenStream {
    entry(Kind::Ensures, args, item)
}

/// Compare the return value with a reference function, evaluated once before
/// executing the body. Pass a function path; existing shared references and
/// primitive scalar values pass unchanged, other values by shared borrow.
/// Mutable references are not supported. The result must implement `PartialEq`.
///
/// ```
/// # #[macro_export]
/// # macro_rules! __lk_if_active { ($a:block, $b:block) => { $a }; }
/// # pub(crate) mod specs {}
/// use leanker_macros as lk;
/// fn reference(x: &u8) -> u8 { *x }
/// #[lk::refines(reference)]
/// fn can_refine_shared(x: &u8) -> u8 { *x }
/// fn main() {
///     assert_eq!(can_refine_shared(&7), 7);
/// }
/// ```
/// ```compile_fail
/// # #[macro_export]
/// # macro_rules! __lk_if_active { ($a:block, $b:block) => { $a }; }
/// # pub(crate) mod specs {}
/// use leanker_macros as lk;
/// fn reference(x: &u8) -> u8 { *x }
/// #[lk::refines(reference)]
/// fn cannot_refine_mutable(x: &mut u8) -> u8 { *x }
/// # fn main() {}
/// ```
#[proc_macro_attribute]
pub fn refines(args: TokenStream, item: TokenStream) -> TokenStream {
    entry(Kind::Refines, args, item)
}

/// Marks a function as intentionally partial. This neither proves termination
/// nor disables other contracts in the same contiguous `lk::` group.
#[proc_macro_attribute]
pub fn partial(args: TokenStream, item: TokenStream) -> TokenStream {
    entry(Kind::Partial, args, item)
}

fn ident(token: Option<&TokenTree>, name: &str) -> bool {
    matches!(token, Some(TokenTree::Ident(id)) if id.to_string() == name)
}

fn punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

fn group(token: Option<&TokenTree>, delimiter: Delimiter) -> Option<&proc_macro::Group> {
    match token {
        Some(TokenTree::Group(g)) if g.delimiter() == delimiter => Some(g),
        _ => None,
    }
}

fn fresh(name: &str) -> TokenStream {
    TokenTree::Ident(Ident::new(name, Span::mixed_site())).into()
}
