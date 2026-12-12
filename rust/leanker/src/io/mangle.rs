// SPDX-License-Identifier: BSD-2-Clause

//! Bijective, lossless `NameId <-> ASCII Python 3.12+ Identifier` codec.

use std::fmt::Write;

use crate::syntax::{NameBank, NameId, NameView, intern_name_num, intern_name_str, name_view};

const RESERVED_WORDS: &[&str] = &[
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "case", "class",
    "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if",
    "import", "in", "is", "lambda", "lk", "match", "nonlocal", "not", "or", "pass", "raise",
    "return", "try", "type", "while", "with", "yield",
];

const MATH_SYMBOLS: &[(char, &str)] = &[
    ('ℕ', "Nat"),
    ('ℤ', "Int"),
    ('ℚ', "Rat"),
    ('ℝ', "Real"),
    ('ℂ', "Cplx"),
    ('α', "alpha"),
    ('β', "beta"),
    ('γ', "gamma"),
    ('δ', "delta"),
    ('ε', "eps"),
    ('ζ', "zeta"),
    ('η', "eta"),
    ('θ', "theta"),
    ('ι', "iota"),
    ('κ', "kappa"),
    ('λ', "lambda"),
    ('μ', "mu"),
    ('ν', "nu"),
    ('ξ', "xi"),
    ('π', "pi"),
    ('ρ', "rho"),
    ('σ', "sigma"),
    ('τ', "tau"),
    ('υ', "upsilon"),
    ('φ', "phi"),
    ('χ', "chi"),
    ('ψ', "psi"),
    ('ω', "omega"),
    ('Γ', "Gamma"),
    ('Δ', "Delta"),
    ('Θ', "Theta"),
    ('Λ', "Lambda"),
    ('Ξ', "Xi"),
    ('Π', "Pi"),
    ('Σ', "Sigma"),
    ('Φ', "Phi"),
    ('Ψ', "Psi"),
    ('Ω', "Omega"),
];

#[derive(Clone, Debug, PartialEq, Eq)]
enum Segment {
    Str(String),
    Num(u64),
}

#[inline]
fn is_reserved_word(s: &str) -> bool {
    RESERVED_WORDS.binary_search(&s).is_ok()
}

#[inline]
fn math_char_to_tag(c: char) -> Option<&'static str> {
    MATH_SYMBOLS
        .iter()
        .find(|&&(ch, _)| ch == c)
        .map(|&(_, t)| t)
}

#[inline]
fn math_tag_to_char(tag: &str) -> Option<char> {
    MATH_SYMBOLS
        .iter()
        .find(|&&(_, t)| t == tag)
        .map(|&(ch, _)| ch)
}

/// Encodes a [`NameId`] from [`NameBank`] into a canonical ASCII Python identifier.
pub fn encode_name(names: &NameBank, id: NameId) -> String {
    let mut segs = Vec::new();
    let mut cur = id;
    loop {
        match name_view(names, cur) {
            NameView::Anon => break,
            NameView::Str(pre, s) => {
                segs.push(Segment::Str(s.to_owned()));
                cur = pre;
            }
            NameView::Num(pre, n) => {
                segs.push(Segment::Num(n));
                cur = pre;
            }
        }
    }
    segs.reverse();
    encode_segments(&segs)
}

fn encode_segments(segs: &[Segment]) -> String {
    if segs.is_empty() {
        return "__anon__".to_owned();
    }
    if segs.len() == 1
        && let Segment::Str(s) = &segs[0]
        && is_reserved_word(s)
    {
        return format!("__kw{s}__");
    }

    let mut out = String::new();
    for (seg_idx, seg) in segs.iter().enumerate() {
        if seg_idx > 0 {
            out.push_str("__d__");
        }
        match seg {
            Segment::Num(n) => {
                let _ = write!(out, "__n{n}__");
            }
            Segment::Str(s) => {
                if s.is_empty() {
                    out.push_str("__e__");
                    continue;
                }
                let chars: Vec<char> = s.chars().collect();
                for (i, &c) in chars.iter().enumerate() {
                    let is_first = seg_idx == 0 && i == 0;
                    if c.is_ascii_alphanumeric() {
                        if is_first && c.is_ascii_digit() {
                            let _ = write!(out, "__x{:x}__", c as u32);
                        } else {
                            out.push(c);
                        }
                    } else if c == '_' {
                        let next_ok = chars
                            .get(i + 1)
                            .is_some_and(|&nc| nc.is_ascii_alphanumeric());
                        if next_ok {
                            out.push('_');
                        } else {
                            out.push_str("__u__");
                        }
                    } else if c == '\'' {
                        out.push_str("__p__");
                    } else if c == '?' {
                        out.push_str("__q__");
                    } else if c == '!' {
                        out.push_str("__b__");
                    } else if ('\u{2080}'..='\u{2089}').contains(&c) {
                        let digit = (c as u32) - 0x2080;
                        let _ = write!(out, "__s{digit}__");
                    } else if let Some(tag) = math_char_to_tag(c) {
                        let _ = write!(out, "__m{tag}__");
                    } else {
                        let _ = write!(out, "__x{:x}__", c as u32);
                    }
                }
            }
        }
    }
    out
}

/// Decodes a canonical mangled ASCII Python identifier back into a [`NameId`].
pub fn decode_name(names: &mut NameBank, ident: &str) -> Result<NameId, String> {
    if ident == "__anon__" {
        return Ok(0);
    }
    if let Some(rest) = ident
        .strip_prefix("__kw")
        .and_then(|s| s.strip_suffix("__"))
        && is_reserved_word(rest)
    {
        return Ok(intern_name_str(names, 0, rest));
    }

    let bytes = ident.as_bytes();
    let mut i = 0usize;
    let mut segs: Vec<Segment> = Vec::new();
    let mut cur_str = String::new();
    let mut cur_num: Option<u64> = None;
    let mut cur_empty = false;
    let mut had_tokens_in_seg = false;

    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'_' && bytes[i + 1] == b'_' {
            let start = i + 2;
            let mut end = start;
            while end + 1 < bytes.len() && !(bytes[end] == b'_' && bytes[end + 1] == b'_') {
                if !bytes[end].is_ascii_alphanumeric() {
                    return Err(format!("invalid escape tag body in `{ident}`"));
                }
                end += 1;
            }
            if end == start
                || end + 1 >= bytes.len()
                || bytes[end] != b'_'
                || bytes[end + 1] != b'_'
            {
                return Err(format!("unterminated escape tag in `{ident}`"));
            }
            let tag = &ident[start..end];
            i = end + 2;

            if tag == "d" {
                if !had_tokens_in_seg {
                    return Err(format!("empty segment before `__d__` in `{ident}`"));
                }
                segs.push(finish_segment(&mut cur_str, &mut cur_num, &mut cur_empty)?);
                had_tokens_in_seg = false;
                continue;
            }
            if cur_num.is_some() || cur_empty {
                return Err(format!(
                    "mixed tokens with numeric/empty segment in `{ident}`"
                ));
            }
            had_tokens_in_seg = true;
            if tag == "e" {
                if !cur_str.is_empty() {
                    return Err(format!("non-isolated `__e__` in `{ident}`"));
                }
                cur_empty = true;
            } else if let Some(num_s) = tag.strip_prefix('n') {
                if !cur_str.is_empty()
                    || num_s.is_empty()
                    || (num_s.len() > 1 && num_s.starts_with('0'))
                {
                    return Err(format!(
                        "non-canonical numeric tag `__{tag}__` in `{ident}`"
                    ));
                }
                let n = num_s
                    .parse::<u64>()
                    .map_err(|_| format!("overflow in `__{tag}__`"))?;
                cur_num = Some(n);
            } else if tag == "u" {
                cur_str.push('_');
            } else if tag == "p" {
                cur_str.push('\'');
            } else if tag == "q" {
                cur_str.push('?');
            } else if tag == "b" {
                cur_str.push('!');
            } else if let Some(d_s) = tag.strip_prefix('s') {
                if d_s.len() != 1 || !d_s.as_bytes()[0].is_ascii_digit() {
                    return Err(format!("invalid subscript tag `__{tag}__`"));
                }
                let d = (d_s.as_bytes()[0] - b'0') as u32;
                cur_str.push(char::from_u32(0x2080 + d).ok_or("bad subscript char")?);
            } else if let Some(m_s) = tag.strip_prefix('m') {
                let ch = math_tag_to_char(m_s)
                    .ok_or_else(|| format!("unknown math symbol tag `__{tag}__`"))?;
                cur_str.push(ch);
            } else if let Some(x_s) = tag.strip_prefix('x') {
                if x_s.is_empty() || (x_s.len() > 1 && x_s.starts_with('0')) {
                    return Err(format!("non-canonical hex tag `__{tag}__`"));
                }
                let cp = u32::from_str_radix(x_s, 16)
                    .map_err(|_| format!("invalid hex tag `__{tag}__`"))?;
                let ch = char::from_u32(cp).ok_or_else(|| format!("invalid scalar `__{tag}__`"))?;
                cur_str.push(ch);
            } else {
                return Err(format!("unknown escape tag `__{tag}__` in `{ident}`"));
            }
        } else {
            let b = bytes[i];
            if !(b.is_ascii_alphanumeric() || b == b'_') {
                return Err(format!("non-ASCII or invalid char in `{ident}`"));
            }
            if cur_num.is_some() || cur_empty {
                return Err(format!(
                    "trailing chars after numeric/empty tag in `{ident}`"
                ));
            }
            had_tokens_in_seg = true;
            cur_str.push(b as char);
            i += 1;
        }
    }

    if !had_tokens_in_seg {
        return Err(format!("trailing `__d__` or empty identifier `{ident}`"));
    }
    segs.push(finish_segment(&mut cur_str, &mut cur_num, &mut cur_empty)?);

    if encode_segments(&segs) != ident {
        return Err(format!("non-canonical mangled identifier `{ident}`"));
    }

    let mut cur_id: NameId = 0;
    for seg in segs {
        cur_id = match seg {
            Segment::Str(s) => intern_name_str(names, cur_id, &s),
            Segment::Num(n) => intern_name_num(names, cur_id, n),
        };
    }
    Ok(cur_id)
}

fn finish_segment(
    cur_str: &mut String,
    cur_num: &mut Option<u64>,
    cur_empty: &mut bool,
) -> Result<Segment, String> {
    if let Some(n) = cur_num.take() {
        Ok(Segment::Num(n))
    } else if *cur_empty {
        *cur_empty = false;
        Ok(Segment::Str(String::new()))
    } else {
        Ok(Segment::Str(std::mem::take(cur_str)))
    }
}
