// SPDX-License-Identifier: BSD-2-Clause

//! Import scanner implementation.

use crate::io::import::*;

pub(crate) const SCAN_CHUNK: usize = 1024 * 1024;

#[derive(Clone, Copy)]
pub(crate) enum ScanKind {
    NameStr,
    NameNum,
    Succ,
    Max,
    IMax,
    Param,
    Bvar,
    Sort,
    Const,
    App,
    Lam,
    Pi,
    Let,
    Proj,
    Nat,
    Str,
    Decl(DeclTag),
    Fallback,
}

pub(crate) const UTF8_ACCEPT: u32 = 0;
pub(crate) const UTF8_ERR: u32 = 6;

pub(crate) const fn set_tr(row: u64, from_st: u32, to_st: u32) -> u64 {
    (row & !(0x3Fu64 << from_st)) | ((to_st as u64) << from_st)
}

pub(crate) const UTF8_NONCTRL_DFA: [u64; 256] = {
    let mut tbl = [0u64; 256];
    let mut err_row = 0u64;
    let mut s = 0u32;
    while s <= 54 {
        err_row |= (UTF8_ERR as u64) << s;
        s += 6;
    }
    let mut i = 0usize;
    while i < 256 {
        let b = i as u8;
        let mut r = err_row;
        if b >= 0x20 && b <= 0x7E {
            r = set_tr(r, 0, 0);
        } else if b >= 0x80 && b <= 0xBF {
            r = set_tr(r, 12, 0);
            r = set_tr(r, 18, 12);
            r = set_tr(r, 24, 18);
            if b >= 0xA0 {
                r = set_tr(r, 30, 12);
                r = set_tr(r, 54, 0);
            }
            if b <= 0x9F {
                r = set_tr(r, 36, 12);
            }
            if b >= 0x90 {
                r = set_tr(r, 42, 18);
            }
            if b <= 0x8F {
                r = set_tr(r, 48, 18);
            }
        } else if b == 0xC2 {
            r = set_tr(r, 0, 54);
        } else if b >= 0xC3 && b <= 0xDF {
            r = set_tr(r, 0, 12);
        } else if b == 0xE0 {
            r = set_tr(r, 0, 30);
        } else if (b >= 0xE1 && b <= 0xEC) || (b >= 0xEE && b <= 0xEF) {
            r = set_tr(r, 0, 18);
        } else if b == 0xED {
            r = set_tr(r, 0, 36);
        } else if b == 0xF0 {
            r = set_tr(r, 0, 42);
        } else if b >= 0xF1 && b <= 0xF3 {
            r = set_tr(r, 0, 24);
        } else if b == 0xF4 {
            r = set_tr(r, 0, 48);
        }
        tbl[i] = r;
        i += 1;
    }
    tbl
};

#[inline(always)]
pub(crate) fn utf8_valid_nonctrl(buf: &[u8]) -> bool {
    let (mut s, mut i) = (UTF8_ACCEPT, 0usize);
    while i < buf.len() {
        if s == UTF8_ACCEPT && i + 8 <= buf.len() {
            let ch = &buf[i..i + 8];
            let w = u64::from_le_bytes([ch[0], ch[1], ch[2], ch[3], ch[4], ch[5], ch[6], ch[7]]);
            if (w & 0x8080_8080_8080_8080) == 0 {
                i += 8;
                continue;
            }
        }
        s = ((UTF8_NONCTRL_DFA[buf[i] as usize] >> s) & 0x3F) as u32;
        if s == UTF8_ERR {
            return false;
        }
        i += 1;
    }
    s == UTF8_ACCEPT
}

#[derive(Clone, Copy)]
pub(crate) struct ScannedLine {
    pub(crate) kind: ScanKind,
    pub(crate) aux: u8,
    pub(crate) id: u32,
    pub(crate) a: u32,
    pub(crate) b: u32,
    pub(crate) c: u32,
    pub(crate) d: u32,
}

impl ScannedLine {
    #[inline(always)]
    pub(crate) const fn new(
        kind: ScanKind,
        aux: u8,
        id: u32,
        a: u32,
        b: u32,
        c: u32,
        d: u32,
    ) -> Self {
        Self {
            kind,
            aux,
            id,
            a,
            b,
            c,
            d,
        }
    }
}

pub(crate) struct ByteScanner<'a> {
    pub(crate) bytes: &'a [u8],
    pub(crate) len: usize,
    pub(crate) pos: usize,
}

impl<'a> ByteScanner<'a> {
    #[inline(always)]
    pub(crate) fn eat<const N: usize>(&mut self, expected: &[u8; N]) -> Option<()> {
        let end = self.pos + N;
        if end <= self.len && self.bytes[self.pos..end] == expected[..] {
            self.pos = end;
            Some(())
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn finish_eol(&self) -> Option<usize> {
        if self.pos == self.len {
            Some(self.pos)
        } else if self.bytes[self.pos] == b'\n' {
            Some(self.pos + 1)
        } else if self.bytes[self.pos] == b'\r'
            && self.pos + 1 < self.len
            && self.bytes[self.pos + 1] == b'\n'
        {
            Some(self.pos + 2)
        } else {
            None
        }
    }

    pub(crate) fn number(&mut self) -> Option<u64> {
        let start = self.pos;
        let mut n = 0u64;
        while self.pos < self.len {
            let b = self.bytes[self.pos];
            if !b.is_ascii_digit() {
                break;
            }
            n = n.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
            self.pos += 1;
        }
        (self.pos > start && (self.pos == start + 1 || self.bytes[start] != b'0')).then_some(n)
    }

    #[inline(always)]
    pub(crate) fn id(&mut self) -> Option<u32> {
        if let Some(ch) = self.bytes.get(self.pos..self.pos + 8) {
            let x = u64::from_le_bytes([ch[0], ch[1], ch[2], ch[3], ch[4], ch[5], ch[6], ch[7]])
                ^ 0x3030_3030_3030_3030;
            let nd = (x.wrapping_add(0x7676_7676_7676_7676) | x) & 0x8080_8080_8080_8080;
            if nd != 0 {
                let n = (nd.trailing_zeros() >> 3) as usize;
                if n > 0 && self.pos + n <= self.len && (n == 1 || (x & 0xFF) != 0) {
                    let v = x << (64 - 8 * n);
                    let y = v.wrapping_mul(10).wrapping_add(v >> 8);
                    let res = (((y & 0x0000_00ff_0000_00ff).wrapping_mul(0x000f_4240_0000_0064))
                        .wrapping_add(
                            ((y >> 16) & 0x0000_00ff_0000_00ff).wrapping_mul(0x0000_2710_0000_0001),
                        ))
                        >> 32;
                    self.pos += n;
                    return Some(res as u32);
                }
            }
        }
        self.id_slow()
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn id_slow(&mut self) -> Option<u32> {
        if self.pos >= self.len {
            return None;
        }
        let first = self.bytes[self.pos];
        if !first.is_ascii_digit() {
            return None;
        }
        if first == b'0' {
            if self.pos + 1 < self.len && self.bytes[self.pos + 1].is_ascii_digit() {
                return None;
            }
            self.pos += 1;
            return Some(0);
        }
        let (mut n, mut i, rem_len) = (u64::from(first - b'0'), 1usize, self.len - self.pos);
        while i < rem_len {
            let b = self.bytes[self.pos + i];
            if !b.is_ascii_digit() {
                break;
            }
            if i >= 10 {
                return None;
            }
            n = n * 10 + u64::from(b - b'0');
            i += 1;
        }
        self.pos += i;
        u32::try_from(n).ok()
    }

    pub(crate) fn text<S: Simd>(&mut self, simd: S) -> Option<(u32, u32)> {
        self.eat(b"\"")?;
        let start = self.pos;
        let lanes = S::u8s::LEN;
        let v_quote = S::u8s::splat(simd, b'"');
        let v_bs = S::u8s::splat(simd, b'\\');
        let v_ctrl = S::u8s::splat(simd, 0x20);
        let v_del = S::u8s::splat(simd, 0x7f);
        let mut has_hi = false;
        if self.bytes.len() >= self.len + lanes {
            while self.pos < self.len {
                let chunk = S::u8s::from_slice(simd, &self.bytes[self.pos..self.pos + lanes]);
                let q = chunk.simd_eq(v_quote);
                let stop = q | chunk.simd_eq(v_bs) | chunk.simd_lt(v_ctrl) | chunk.simd_eq(v_del);
                let hi = v_del.simd_lt(chunk).to_bitmask();
                let sm = stop.to_bitmask();
                if sm == 0 {
                    has_hi |= hi != 0;
                    self.pos += lanes;
                    continue;
                }
                let fs = sm.trailing_zeros();
                let hit = self.pos + fs as usize;
                if hit >= self.len {
                    return None;
                }
                let qm = q.to_bitmask();
                if qm == 0 || qm.trailing_zeros() != fs {
                    return None;
                }
                let pre_mask = if fs >= 64 { u64::MAX } else { (1u64 << fs) - 1 };
                has_hi |= (hi & pre_mask) != 0;
                if has_hi && !utf8_valid_nonctrl(&self.bytes[start..hit]) {
                    return None;
                }
                self.pos = hit + 1;
                return Some((start as u32, hit as u32));
            }
            return None;
        }
        while self.pos + lanes <= self.len {
            let chunk = S::u8s::from_slice(simd, &self.bytes[self.pos..self.pos + lanes]);
            let q = chunk.simd_eq(v_quote);
            let stop = q | chunk.simd_eq(v_bs) | chunk.simd_lt(v_ctrl) | chunk.simd_eq(v_del);
            let hi = v_del.simd_lt(chunk).to_bitmask();
            let sm = stop.to_bitmask();
            if sm == 0 {
                has_hi |= hi != 0;
                self.pos += lanes;
                continue;
            }
            let fs = sm.trailing_zeros();
            let qm = q.to_bitmask();
            if qm == 0 || qm.trailing_zeros() != fs {
                return None;
            }
            let hit = self.pos + fs as usize;
            let pre_mask = if fs >= 64 { u64::MAX } else { (1u64 << fs) - 1 };
            has_hi |= (hi & pre_mask) != 0;
            if has_hi && !utf8_valid_nonctrl(&self.bytes[start..hit]) {
                return None;
            }
            self.pos = hit + 1;
            return Some((start as u32, hit as u32));
        }
        while self.pos < self.len {
            match self.bytes[self.pos] {
                b'"' => {
                    let hit = self.pos;
                    if has_hi && !utf8_valid_nonctrl(&self.bytes[start..hit]) {
                        return None;
                    }
                    self.pos = hit + 1;
                    return Some((u32::try_from(start).ok()?, u32::try_from(hit).ok()?));
                }
                b'\\' | 0..=31 | 127 => return None,
                128..=255 => {
                    has_hi = true;
                    self.pos += 1;
                }
                _ => self.pos += 1,
            }
        }
        None
    }

    #[inline(always)]
    pub(crate) fn const_us(&mut self, words: &mut Vec<u32>) -> Option<(u8, u32, u32, u32)> {
        self.eat(b"[")?;
        if self.pos < self.len && self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Some((0, 0, 0, 0));
        }
        let u0 = self.id()?;
        if self.pos < self.len && self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Some((1, u0, 0, 0));
        }
        self.eat(b",")?;
        let u1 = self.id()?;
        if self.pos < self.len && self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Some((2, u0, u1, 0));
        }
        self.eat(b",")?;
        let u2 = self.id()?;
        if self.pos < self.len && self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Some((3, u0, u1, u2));
        }
        self.eat(b",")?;
        let st = words.len() as u32;
        words.extend_from_slice(&[u0, u1, u2]);
        loop {
            words.push(self.id()?);
            if self.pos < self.len && self.bytes[self.pos] == b',' {
                self.pos += 1;
            } else {
                break;
            }
        }
        self.eat(b"]")?;
        Some((255, st, words.len() as u32 - st, 0))
    }

    pub(crate) fn list(&mut self, words: &mut Vec<u32>) -> Option<(u32, u32)> {
        self.eat(b"[")?;
        let start = words.len() as u32;
        if self.pos < self.len && self.bytes[self.pos] != b']' {
            loop {
                words.push(self.id()?);
                if self.pos >= self.len || self.bytes[self.pos] != b',' {
                    break;
                }
                self.pos += 1;
            }
        }
        self.eat(b"]")?;
        Some((start, words.len() as u32 - start))
    }

    pub(crate) fn boolean(&mut self) -> Option<u32> {
        if self.eat(b"false").is_some() {
            Some(0)
        } else {
            self.eat(b"true")?;
            Some(1)
        }
    }

    #[inline(always)]
    pub(crate) fn binder_info(&mut self) -> Option<u8> {
        if self.eat(b"default\"").is_some() {
            Some(0)
        } else if self.eat(b"implicit\"").is_some() {
            Some(1)
        } else if self.eat(b"instImplicit\"").is_some() {
            Some(3)
        } else if self.eat(b"strictImplicit\"").is_some() {
            Some(2)
        } else {
            None
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn declaration(&mut self, tag: DeclTag, words: &mut Vec<u32>) -> Option<u32> {
        self.eat(b"{")?;
        let all = if tag != DeclTag::Axiom {
            self.eat(b"\"all\":")?;
            let r = self.list(words)?;
            self.eat(b",")?;
            r
        } else {
            (0, 0)
        };
        let mut red = (0, 0);
        if tag == DeclTag::Def {
            self.eat(b"\"hints\":")?;
            red = if self.eat(b"\"abbrev\"").is_some() {
                (1, 0)
            } else if self.eat(b"\"opaque\"").is_some() {
                (0, 0)
            } else {
                self.eat(b"{\"regular\":")?;
                let n = self.id()?;
                self.eat(b"}")?;
                (2, n)
            };
            self.eat(b",")?;
        }
        let mut safety = 0;
        if matches!(tag, DeclTag::Axiom | DeclTag::Opaque) {
            self.eat(b"\"isUnsafe\":")?;
            safety = self.boolean()? * 2;
            self.eat(b",")?;
        }
        self.eat(b"\"levelParams\":")?;
        let params = self.list(words)?;
        self.eat(b",\"name\":")?;
        let name = self.id()?;
        if tag == DeclTag::Def {
            self.eat(b",\"safety\":")?;
            safety = if self.eat(b"\"safe\"").is_some() {
                0
            } else if self.eat(b"\"partial\"").is_some() {
                1
            } else {
                self.eat(b"\"unsafe\"")?;
                2
            };
        }
        self.eat(b",\"type\":")?;
        let ty = self.id()?;
        let value = if tag == DeclTag::Axiom {
            0
        } else {
            self.eat(b",\"value\":")?;
            self.id()?
        };
        self.eat(b"}")?;
        let start = words.len() as u32;
        words.extend_from_slice(&[
            all.0, all.1, params.0, params.1, name, ty, value, safety, red.0, red.1,
        ]);
        Some(start)
    }
}

#[inline(always)]
#[cfg(test)]
pub(crate) fn scan_line(bytes: &[u8], base: u32, words: &mut Vec<u32>) -> Option<ScannedLine> {
    dispatch!(Level::new(), simd => scan_line_raw(simd, bytes, bytes.len(), base, words))
        .filter(|&(_, next)| next == bytes.len())
        .map(|(line, _)| line)
}

#[inline(always)]
pub(crate) fn scan_line_raw<S: Simd>(
    simd: S,
    bytes: &[u8],
    len: usize,
    base: u32,
    words: &mut Vec<u32>,
) -> Option<(ScannedLine, usize)> {
    use ScanKind::*;
    if len < 9 || bytes[0] != b'{' || bytes[1] != b'"' {
        return None;
    }
    let mut sc = ByteScanner { bytes, len, pos: 2 };
    let mut id = None;
    let mut declared_cat: u8 = b'e';
    if bytes[2] == b'i' && bytes[4] == b'"' && bytes[5] == b':' {
        let cat = bytes[3];
        if matches!(cat, b'e' | b'n' | b'l') {
            sc.pos = 6;
            if let Some(v) = sc.id()
                && sc.eat(b",\"").is_some()
            {
                declared_cat = cat;
                id = Some(v);
            } else {
                sc.pos = 2;
            }
        }
    }
    if sc.pos >= len {
        return None;
    }
    let (mut aux, mut b, mut c_v, mut d_v, mut cat) = (0u8, 0u32, 0u32, 0u32, b'e');
    let a: u32;
    let kind = match bytes[sc.pos] {
        b'a' => {
            if sc.eat(b"app\":{\"arg\":").is_some() {
                a = sc.id()?;
                sc.eat(b",\"fn\":")?;
                b = sc.id()?;
                sc.eat(b"}")?;
                App
            } else if id.is_none() && sc.eat(b"axiom\":").is_some() {
                a = sc.declaration(DeclTag::Axiom, words)?;
                sc.eat(b"}")?;
                return sc.finish_eol().map(|next| {
                    (
                        ScannedLine::new(Decl(DeclTag::Axiom), 0, 0, a, 0, 0, 0),
                        next,
                    )
                });
            } else {
                return None;
            }
        }
        b'b' => {
            sc.eat(b"bvar\":")?;
            a = sc.id()?;
            Bvar
        }
        b'c' => {
            sc.eat(b"const\":{\"name\":")?;
            a = sc.id()?;
            sc.eat(b",\"us\":")?;
            (aux, b, c_v, d_v) = sc.const_us(words)?;
            sc.eat(b"}")?;
            Const
        }
        b'd' if id.is_none() => {
            sc.eat(b"def\":")?;
            a = sc.declaration(DeclTag::Def, words)?;
            sc.eat(b"}")?;
            return sc
                .finish_eol()
                .map(|next| (ScannedLine::new(Decl(DeclTag::Def), 0, 0, a, 0, 0, 0), next));
        }
        b'f' => {
            sc.eat(b"forallE\":{\"binderInfo\":\"")?;
            aux = sc.binder_info()?;
            sc.eat(b",\"body\":")?;
            a = sc.id()?;
            sc.eat(b",\"name\":")?;
            b = sc.id()?;
            sc.eat(b",\"type\":")?;
            c_v = sc.id()?;
            sc.eat(b"}")?;
            Pi
        }
        b'i' => {
            cat = b'l';
            sc.eat(b"imax\":[")?;
            a = sc.id()?;
            sc.eat(b",")?;
            b = sc.id()?;
            sc.eat(b"]")?;
            IMax
        }
        b'l' => {
            if sc.eat(b"lam\":{\"binderInfo\":\"").is_some() {
                aux = sc.binder_info()?;
                sc.eat(b",\"body\":")?;
                a = sc.id()?;
                sc.eat(b",\"name\":")?;
                b = sc.id()?;
                sc.eat(b",\"type\":")?;
                c_v = sc.id()?;
                sc.eat(b"}")?;
                Lam
            } else {
                sc.eat(b"letE\":{\"body\":")?;
                a = sc.id()?;
                sc.eat(b",\"name\":")?;
                b = sc.id()?;
                sc.eat(b",\"nondep\":")?;
                sc.boolean()?;
                sc.eat(b",\"type\":")?;
                c_v = sc.id()?;
                sc.eat(b",\"value\":")?;
                d_v = sc.id()?;
                sc.eat(b"}")?;
                Let
            }
        }
        b'm' => {
            cat = b'l';
            sc.eat(b"max\":[")?;
            a = sc.id()?;
            sc.eat(b",")?;
            b = sc.id()?;
            sc.eat(b"]")?;
            Max
        }
        b'n' => {
            if sc.eat(b"num\":{\"i\":").is_some() {
                cat = b'n';
                let num = sc.number()?;
                sc.eat(b",\"pre\":")?;
                a = sc.id()?;
                sc.eat(b"}")?;
                b = num as u32;
                c_v = (num >> 32) as u32;
                NameNum
            } else {
                sc.eat(b"natVal\":\"")?;
                let n = sc.number()?;
                sc.eat(b"\"")?;
                a = n as u32;
                b = (n >> 32) as u32;
                Nat
            }
        }
        b'o' if id.is_none() => {
            sc.eat(b"opaque\":")?;
            a = sc.declaration(DeclTag::Opaque, words)?;
            sc.eat(b"}")?;
            return sc.finish_eol().map(|next| {
                (
                    ScannedLine::new(Decl(DeclTag::Opaque), 0, 0, a, 0, 0, 0),
                    next,
                )
            });
        }
        b'p' => {
            if sc.eat(b"proj\":{\"idx\":").is_some() {
                a = sc.id()?;
                sc.eat(b",\"struct\":")?;
                b = sc.id()?;
                sc.eat(b",\"typeName\":")?;
                c_v = sc.id()?;
                sc.eat(b"}")?;
                Proj
            } else {
                cat = b'l';
                sc.eat(b"param\":")?;
                a = sc.id()?;
                Param
            }
        }
        b's' => {
            if sc.eat(b"str\":{\"pre\":").is_some() {
                cat = b'n';
                a = sc.id()?;
                sc.eat(b",\"str\":")?;
                let (st, en) = sc.text(simd)?;
                sc.eat(b"}")?;
                b = base + st;
                c_v = base + en;
                NameStr
            } else if sc.eat(b"sort\":").is_some() {
                a = sc.id()?;
                Sort
            } else if sc.eat(b"succ\":").is_some() {
                cat = b'l';
                a = sc.id()?;
                Succ
            } else {
                sc.eat(b"strVal\":")?;
                let (st, en) = sc.text(simd)?;
                a = base + st;
                b = base + en;
                Str
            }
        }
        b't' if id.is_none() => {
            sc.eat(b"thm\":")?;
            a = sc.declaration(DeclTag::Thm, words)?;
            sc.eat(b"}")?;
            return sc
                .finish_eol()
                .map(|next| (ScannedLine::new(Decl(DeclTag::Thm), 0, 0, a, 0, 0, 0), next));
        }
        _ => return None,
    };
    let final_id = if let Some(existing) = id {
        if declared_cat != cat {
            return None;
        }
        existing
    } else {
        match cat {
            b'n' => sc.eat(b",\"in\":"),
            b'l' => sc.eat(b",\"il\":"),
            _ => sc.eat(b",\"ie\":"),
        }?;
        sc.id()?
    };
    sc.eat(b"}")?;
    sc.finish_eol()
        .map(|next| (ScannedLine::new(kind, aux, final_id, a, b, c_v, d_v), next))
}

#[inline(always)]
pub(crate) fn find_nl_simd<S: Simd>(simd: S, s: &[u8]) -> Option<usize> {
    let lanes = S::u8s::LEN;
    let vn = S::u8s::splat(simd, b'\n');
    let mut off = 0usize;
    while off + lanes <= s.len() {
        let m = S::u8s::from_slice(simd, &s[off..off + lanes])
            .simd_eq(vn)
            .to_bitmask();
        if m != 0 {
            return Some(off + m.trailing_zeros() as usize);
        }
        off += lanes;
    }
    s[off..].iter().position(|&b| b == b'\n').map(|p| off + p)
}

#[inline(always)]
pub(crate) fn find_nl(s: &[u8]) -> Option<usize> {
    if s.len() < 16 {
        return s.iter().position(|&b| b == b'\n');
    }
    dispatch!(Level::new(), simd => find_nl_simd(simd, s))
}
