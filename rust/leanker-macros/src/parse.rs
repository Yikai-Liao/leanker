// SPDX-License-Identifier: BSD-2-Clause

use proc_macro::{Delimiter, Group, TokenStream, TokenTree};

use crate::{Kind, group, ident, punct};

pub(super) struct Item {
    pub(super) contracts: Vec<(Kind, TokenStream)>,
    pub(super) signature: TokenStream,
    pub(super) args: Group,
    pub(super) ret: TokenStream,
    pub(super) body: Group,
}

pub(super) fn item(kind: Kind, args: TokenStream, input: TokenStream) -> Result<Item, String> {
    let mut contracts = vec![(kind, args)];
    let mut tokens: Vec<_> = input.into_iter().collect();
    let mut signature = TokenStream::new();
    let mut offset = 0;
    while punct(tokens.get(offset), '#') {
        let attr = group(tokens.get(offset + 1), Delimiter::Bracket)
            .ok_or("expected an outer attribute")?;
        let inner: Vec<_> = attr.stream().into_iter().collect();
        if ident(inner.first(), "lk") && punct(inner.get(1), ':') && punct(inner.get(2), ':') {
            let name = inner.get(3).ok_or("missing lk contract name")?.to_string();
            let kind = Kind::named(&name).ok_or_else(|| format!("unknown lk attribute {name}"))?;
            let args = match &inner[4..] {
                [] if kind == Kind::Partial => TokenStream::new(),
                [TokenTree::Group(g)] if g.delimiter() == Delimiter::Parenthesis => g.stream(),
                _ => return Err(format!("invalid arguments for lk::{name}")),
            };
            contracts.push((kind, args));
        } else {
            const INERT: &[&str] = &[
                "doc",
                "allow",
                "warn",
                "deny",
                "forbid",
                "expect",
                "inline",
                "cold",
                "must_use",
                "deprecated",
                "track_caller",
                "cfg",
            ];
            if !inner
                .first()
                .is_some_and(|name| INERT.contains(&name.to_string().as_str()))
            {
                return Err(
                    "rewriting or unknown attributes must precede the lk contract group".into(),
                );
            }
            signature.extend(tokens[offset..offset + 2].iter().cloned());
        }
        offset += 2;
    }
    let Some(TokenTree::Group(body)) = tokens.pop() else {
        return Err("lk contracts require a function body".into());
    };
    if body.delimiter() != Delimiter::Brace {
        return Err("lk contracts require a function body".into());
    }
    let decl = tokens
        .get(offset..)
        .ok_or("expected a function declaration")?;
    let mut start = 0;
    if ident(decl.get(start), "pub") {
        start += 1;
        if group(decl.get(start), Delimiter::Parenthesis).is_some() {
            start += 1;
        }
    }
    if ident(decl.get(start), "unsafe") {
        start += 1;
    }
    if !ident(decl.get(start), "fn") {
        return Err(
            "lk contracts require synchronous Rust fn (not async, const, or extern fn)".into(),
        );
    }
    if !matches!(decl.get(start + 1), Some(TokenTree::Ident(_))) {
        return Err("expected a named function".into());
    }
    let mut pos = start + 2;
    if punct(decl.get(pos), '<') {
        let end = angle_end(&decl[pos..]).ok_or("unclosed function generics")?;
        pos += end;
    }
    let args = group(decl.get(pos), Delimiter::Parenthesis)
        .ok_or("unsupported function parameter list")?
        .clone();
    let rest = &decl[pos + 1..];
    let end = rest
        .iter()
        .position(|t| ident(Some(t), "where"))
        .unwrap_or(rest.len());
    let ret = match &rest[..end] {
        [] => "()".parse().unwrap(),
        [dash, arrow, ty @ ..]
            if punct(Some(dash), '-') && punct(Some(arrow), '>') && !ty.is_empty() =>
        {
            if contains_ident(ty.iter().cloned().collect(), "impl")
                || ty.iter().any(|t| punct(Some(t), '!'))
            {
                return Err("lk contracts do not support impl Trait or never return types".into());
            }
            ty.iter().cloned().collect()
        }
        _ => return Err("unsupported function return signature".into()),
    };
    signature.extend(decl.iter().cloned());
    Ok(Item {
        contracts,
        signature,
        args,
        ret,
        body,
    })
}

fn angle_end(tokens: &[TokenTree]) -> Option<usize> {
    let mut depth = 0u32;
    for (i, t) in tokens.iter().enumerate() {
        if punct(Some(t), '<') {
            depth += 1;
        } else if punct(Some(t), '>') && !(i > 0 && punct(tokens.get(i - 1), '-')) {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(i + 1);
            }
        }
    }
    None
}

pub(super) fn contains_ident(tokens: TokenStream, name: &str) -> bool {
    tokens.into_iter().any(|t| {
        ident(Some(&t), name)
            || matches!(t, TokenTree::Group(g) if contains_ident(g.stream(), name))
    })
}

pub(super) fn ref_args(args: &Group) -> Result<TokenStream, String> {
    let tokens: Vec<_> = args.stream().into_iter().collect();
    let mut result = TokenStream::new();
    let mut i = 0;
    while i < tokens.len() {
        let from = i;
        while i < tokens.len() && !punct(tokens.get(i), ',') {
            if punct(tokens.get(i), '<') {
                i += angle_end(&tokens[i..]).ok_or("unclosed parameter type")?;
            } else {
                i += 1;
            }
        }
        let param = &tokens[from..i];
        i += 1;
        let is_mut = |slice: &[TokenTree]| slice.iter().any(|t| ident(Some(t), "mut"));
        let (name, borrow) = if let [TokenTree::Ident(name), sep, ty @ ..] = param
            && punct(Some(sep), ':')
            && !ty.is_empty()
        {
            if punct(ty.first(), '&') && is_mut(ty) {
                return Err("lk::refines does not support mutable references".into());
            }
            let scalar = ty.len() == 1
                && [
                    "bool", "char", "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32",
                    "u64", "u128", "usize", "f32", "f64",
                ]
                .contains(&ty[0].to_string().as_str());
            (name.clone(), !scalar && !punct(ty.first(), '&'))
        } else if let [TokenTree::Punct(reference), TokenTree::Ident(name)] = param
            && reference.as_char() == '&'
            && name.to_string() == "self"
        {
            (name.clone(), false)
        } else if let [TokenTree::Ident(name)] = param
            && name.to_string() == "self"
        {
            (name.clone(), true)
        } else {
            return Err("lk::refines expects named parameters or a shared receiver, not mutable receivers or patterns".into());
        };
        if borrow {
            result.extend("&".parse::<TokenStream>().unwrap());
        }
        result.extend([TokenTree::Ident(name)]);
        result.extend(",".parse::<TokenStream>().unwrap());
    }
    Ok(result)
}

pub(super) fn path(stream: &TokenStream) -> bool {
    let tokens: Vec<_> = stream.clone().into_iter().collect();
    let mut pos = usize::from(punct(tokens.first(), ':') && punct(tokens.get(1), ':')) * 2;
    loop {
        if !matches!(tokens.get(pos), Some(TokenTree::Ident(_))) {
            return false;
        }
        pos += 1;
        if pos == tokens.len() {
            return true;
        }
        if !punct(tokens.get(pos), ':') || !punct(tokens.get(pos + 1), ':') {
            return false;
        }
        pos += 2;
    }
}
