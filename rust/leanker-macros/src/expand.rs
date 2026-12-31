// SPDX-License-Identifier: BSD-2-Clause

use proc_macro::{Delimiter, Group, TokenStream, TokenTree};

use crate::parse::{self, contains_ident};
use crate::{Kind, fresh, group, ident, punct};

// Substitute only template identifiers; user tokens and group spans are preserved.
pub(super) fn template(src: &str, values: &[(&str, TokenStream)]) -> TokenStream {
    for (name, _) in values {
        assert!(name.starts_with("__lk_tpl_"), "unprefixed template slot");
    }
    fn replace(tokens: TokenStream, values: &[(&str, TokenStream)]) -> TokenStream {
        let mut output = TokenStream::new();
        for token in tokens {
            match token {
                TokenTree::Group(g) => {
                    let mut new = Group::new(g.delimiter(), replace(g.stream(), values));
                    new.set_span(g.span());
                    output.extend([TokenTree::Group(new)]);
                }
                TokenTree::Ident(id) => {
                    if let Some((_, value)) =
                        values.iter().find(|(name, _)| id.to_string() == *name)
                    {
                        output.extend(value.clone());
                    } else {
                        output.extend([TokenTree::Ident(id)]);
                    }
                }
                token => output.extend([token]),
            }
        }
        output
    }
    replace(
        src.parse().expect("valid contract expansion template"),
        values,
    )
}

// Keep this import inside predicate/expectation scopes, never around the user body.
const SPEC_SCOPE: &str = "#[allow(unused_imports, reason = \"contract predicates may use detached specs\")] use crate::{specs, specs::*};";

pub(super) fn expand(
    kind: Kind,
    args: TokenStream,
    input: TokenStream,
) -> Result<TokenStream, String> {
    let occupied = input.clone();
    let parse::Item {
        contracts,
        mut signature,
        args,
        ret,
        body,
    } = parse::item(kind, args, input)?;
    let run = (0..)
        .map(|suffix| {
            if suffix == 0 {
                "__lk_run".to_owned()
            } else {
                format!("__lk_run_{suffix}")
            }
        })
        .find(|name| {
            !contains_ident(occupied.clone(), name)
                && contracts
                    .iter()
                    .all(|(_, args)| !contains_ident(args.clone(), name))
        })
        .unwrap();
    let run = fresh(&run);
    let mut pre = TokenStream::new();
    let mut snapshots = TokenStream::new();
    let mut post = TokenStream::new();
    let mut next_old = 0;
    let mut refinement = false;
    let mut partial = false;
    let out = fresh("__lk_out");
    for (kind, predicate) in contracts {
        if kind != Kind::Partial && predicate.is_empty() {
            return Err("empty lk contract".into());
        }
        match kind {
            Kind::Requires => {
                let value = rewrite(predicate, None, &run, &mut snapshots, &mut next_old)?;
                pre.extend(template(
                    "{ __lk_tpl_import ::core::assert!(__lk_tpl_run(|| -> bool { __lk_tpl_value }), \"lk::requires failed\"); }",
                    &[("__lk_tpl_import", SPEC_SCOPE.parse().unwrap()), ("__lk_tpl_value", value), ("__lk_tpl_run", run.clone())],
                ));
            }
            Kind::Ensures => {
                let tokens: Vec<_> = predicate.into_iter().collect();
                let [left, bind @ TokenTree::Ident(id), right, expr @ ..] = tokens.as_slice()
                else {
                    return Err("lk::ensures expects |result| predicate".into());
                };
                if !punct(Some(left), '|') || !punct(Some(right), '|') || expr.is_empty() {
                    return Err("lk::ensures expects |result| predicate".into());
                }
                let rewritten = rewrite(
                    expr.iter().cloned().collect(),
                    Some(&id.to_string()),
                    &run,
                    &mut snapshots,
                    &mut next_old,
                )?;
                post.extend(template(
                    "{ __lk_tpl_import let __lk_tpl_check = |__lk_tpl_bind: &__lk_tpl_ret| -> bool { __lk_tpl_value }; ::core::assert!(__lk_tpl_check(&__lk_tpl_out), \"lk::ensures failed\"); }",
                    &[("__lk_tpl_import", SPEC_SCOPE.parse().unwrap()), ("__lk_tpl_check", fresh("__lk_check")),
                        ("__lk_tpl_bind", bind.clone().into()), ("__lk_tpl_ret", ret.clone()), ("__lk_tpl_value", rewritten), ("__lk_tpl_out", out.clone())],
                ));
            }
            Kind::Refines => {
                if refinement || !parse::path(&predicate) {
                    return Err("lk::refines expects one reference function path; duplicate refinements are not supported".into());
                }
                refinement = true;
                let expected = fresh("__lk_expected");
                snapshots.extend(template(
                    "let __lk_tpl_expected = { __lk_tpl_import __lk_tpl_reference(__lk_tpl_args) };",
                    &[
                        ("__lk_tpl_import", SPEC_SCOPE.parse().unwrap()),
                        ("__lk_tpl_reference", predicate),
                        ("__lk_tpl_args", parse::ref_args(&args)?),
                        ("__lk_tpl_expected", expected.clone()),
                    ],
                ));
                post.extend(template(
                    "::core::assert!(__lk_tpl_out == __lk_tpl_expected, \"lk::refines failed\");",
                    &[
                        ("__lk_tpl_out", out.clone()),
                        ("__lk_tpl_expected", expected),
                    ],
                ));
            }
            Kind::Partial => {
                if partial || !predicate.is_empty() {
                    return Err("lk::partial takes no arguments and may appear only once".into());
                }
                partial = true;
            }
        }
    }
    if pre.is_empty() && snapshots.is_empty() && post.is_empty() {
        signature.extend([TokenTree::Group(body)]);
        return Ok(signature);
    }
    let original: TokenStream = TokenTree::Group(body).into();
    let instrumented = template(
        "{ #[inline(always)] fn __lk_tpl_run<__LkR>(f: impl ::core::ops::FnOnce() -> __LkR) -> __LkR { f() }
           __lk_tpl_pre __lk_tpl_snapshots let __lk_tpl_out: __lk_tpl_ret = __lk_tpl_run(|| -> __lk_tpl_ret __lk_tpl_original); __lk_tpl_post __lk_tpl_out }",
        &[
            ("__lk_tpl_run", run),
            ("__lk_tpl_pre", pre),
            ("__lk_tpl_snapshots", snapshots),
            ("__lk_tpl_out", out),
            ("__lk_tpl_ret", ret),
            ("__lk_tpl_original", original.clone()),
            ("__lk_tpl_post", post),
        ],
    );
    signature.extend(if cfg!(feature = "runtime-contracts") {
        instrumented
    } else {
        template(
            "{ #[cfg(test)] __lk_tpl_active #[cfg(not(test))] __lk_tpl_original }",
            &[
                ("__lk_tpl_active", instrumented),
                ("__lk_tpl_original", original),
            ],
        )
    });
    Ok(signature)
}

fn rewrite(
    stream: TokenStream,
    binder: Option<&str>,
    run: &TokenStream,
    snapshots: &mut TokenStream,
    next: &mut usize,
) -> Result<TokenStream, String> {
    let tokens: Vec<_> = stream.into_iter().collect();
    let mut output = TokenStream::new();
    let mut i = 0;
    while i < tokens.len() {
        let token = &tokens[i];
        if ["return", "break", "continue", "yield"]
            .iter()
            .any(|name| ident(Some(token), name))
            || punct(Some(token), '?')
        {
            return Err("contract predicates cannot use control-flow exits".into());
        }
        // Preserve binary disjunction without mistaking it for a closure binder.
        if i > 0
            && matches!(token, TokenTree::Punct(p) if p.as_char() == '|' && p.spacing() == proc_macro::Spacing::Joint)
            && punct(tokens.get(i + 1), '|')
        {
            output.extend(tokens[i..i + 2].iter().cloned());
            i += 2;
            continue;
        }
        if binder.is_some()
            && (punct(Some(token), '|') || ident(Some(token), "let") || ident(Some(token), "match"))
        {
            return Err("binders in postconditions are unsupported; move the predicate into a spec function".into());
        }
        let qualified = i > 0 && (punct(tokens.get(i - 1), '.') || punct(tokens.get(i - 1), ':'));
        let old_args = if qualified {
            None
        } else if ident(Some(token), "old") {
            Some(i + 1)
        } else if ident(Some(token), "lk")
            && punct(tokens.get(i + 1), ':')
            && punct(tokens.get(i + 2), ':')
            && ident(tokens.get(i + 3), "old")
        {
            Some(i + 4)
        } else {
            None
        };
        if let Some((j, args)) =
            old_args.and_then(|j| group(tokens.get(j), Delimiter::Parenthesis).map(|g| (j, g)))
        {
            let binder = binder.ok_or("old(...) is only available in the outer postcondition, not inside another snapshot")?;
            let values = args.stream();
            if values.is_empty() || contains_ident(values.clone(), binder) {
                return Err(
                    "old(...) requires an expression independent of the result binder".into(),
                );
            }
            let expr = rewrite(values, None, run, snapshots, next)?;
            let local = fresh(&format!("__lk_old_{next}"));
            *next += 1;
            snapshots.extend(template(
                "let __lk_tpl_local = { __lk_tpl_import __lk_tpl_run(|| { __lk_tpl_expr }) };",
                &[
                    ("__lk_tpl_local", local.clone()),
                    ("__lk_tpl_import", SPEC_SCOPE.parse().unwrap()),
                    ("__lk_tpl_run", run.clone()),
                    ("__lk_tpl_expr", expr),
                ],
            ));
            output.extend(local);
            i = j + 1;
            continue;
        }
        if let TokenTree::Group(g) = token {
            if i > 0
                && punct(tokens.get(i - 1), '!')
                && i > 1
                && matches!(tokens[i - 2], TokenTree::Ident(_))
            {
                // Macro input is not reliably a Rust expression. Never rewrite it.
                output.extend([token.clone()]);
            } else {
                let mut rewritten = Group::new(
                    g.delimiter(),
                    rewrite(g.stream(), binder, run, snapshots, next)?,
                );
                rewritten.set_span(g.span());
                output.extend([TokenTree::Group(rewritten)]);
            }
        } else {
            output.extend([token.clone()]);
        }
        i += 1;
    }
    Ok(output)
}
