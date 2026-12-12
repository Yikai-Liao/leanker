// SPDX-License-Identifier: BSD-2-Clause

//! Zero-staging `flexser` NDJSON & binary `.leanker` columnar importer and
//! parallel multi-worker declaration verifier.

use fearless_simd::prelude::*;
use fearless_simd::{Level, Simd, dispatch};
use rayon::prelude::*;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use flexser::{
    ColumnFrameReader, ColumnFrameWriter, Error as SerError, ErrorCode, JsonCursor,
    for_each_ndjson_line, split_ndjson_chunks,
};
use stria::FlatMap;

use crate::env::{
    ConstantInfo, DeclKind, Environment, KernelError, RecRule, Reducibility, Safety, WfCache,
};
use crate::expr::{BinderInfo, ExprId};
use crate::induct::{
    DeferredInductive, RawCtor, RawIndType, RawRec, check_and_add_quot, has_dup_names,
    try_admit_inductive_deferred, verify_inductive_deferred,
};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::NatLit;
use crate::perf::{
    ArenaStats, DeclHotspot, NamespaceHotspot, PerfReport, StageTimings, TcCounters,
};
use crate::tc::WorkerTcSession;

/// Binary magic header for `.leanker` columnar environment frames.
pub const LEANKER_MAGIC: [u8; 4] = *b"LNKR";
const LEANKER_VERSION: u32 = 1;
const SEC_PAYLOAD: u32 = 1;

/// Configuration for [`check_ndjson`] and [`check_leanker_frame`].
#[derive(Clone, Debug, Default)]
pub struct CheckOptions {
    /// Number of parallel worker threads (`0` = auto-detect available CPU cores).
    pub jobs: usize,
    /// Optional whitelist of allowed axioms (when `Some`, using any unlisted axiom rejects).
    pub allowed_axioms: Option<Vec<String>>,
    /// Constants that must be proved/defined as `Safe` non-axiom declarations.
    pub required_constants: Vec<String>,
    /// Collect end-to-end stage timings, arena footprint, and worker reduction counters.
    pub profile: bool,
    /// Number of slowest declarations to record when `profile` is enabled (`0` = default 15).
    pub profile_top: usize,
    /// Internal CLI hint allowing single-shot `leanker check` to skip process-exit arena drop.
    #[doc(hidden)]
    pub exit_after_check: bool,
}

/// Summary returned upon successful environment verification.
#[derive(Clone, Debug)]
pub struct CheckReport {
    /// Total admitted constants (including generated constructors & recursors).
    pub constants: usize,
    /// Total top-level declarations checked.
    pub declarations: usize,
    /// Sorted list of axiom names present in the environment.
    pub axioms: Vec<String>,
    /// Structured performance breakdown when `CheckOptions::profile` is enabled.
    pub profile: Option<PerfReport>,
}

/// Carries a kernel-checked environment to the independent claim check.
pub(crate) struct VerifiedExport {
    pub(crate) env: Environment,
    pub(crate) report: CheckReport,
}

impl CheckOptions {
    pub(crate) fn validate_policy(&self, env: &Environment) -> Result<(), KernelError> {
        if let Some(allowed) = &self.allowed_axioms {
            for id in env.axiom_ids() {
                if !allowed
                    .iter()
                    .any(|name| env.names.lookup_policy_name(name) == Some(id))
                {
                    return Err(KernelError::new(
                        Some(env.names.display(id)),
                        "unauthorized axiom used outside manifest whitelist",
                    ));
                }
            }
        }
        for req in &self.required_constants {
            let info = env
                .names
                .lookup_policy_name(req)
                .and_then(|id| env.get(id))
                .ok_or_else(|| {
                    KernelError::new(
                        Some(req.clone()),
                        "required constant missing from verified environment",
                    )
                })?;
            if info.safety != Safety::Safe || matches!(info.kind, DeclKind::Axiom) {
                return Err(KernelError::new(
                    Some(req.clone()),
                    "required constant must be a Safe non-axiom definition or theorem",
                ));
            }
        }
        Ok(())
    }
}

macro_rules! read_field {
    ($s:expr, $c:expr, $err:expr, opt_name) => {
        Some(resolved($c, $err, |raw| $s.resolve_name(raw))?)
    };
    ($s:expr, $c:expr, $err:expr, opt_expr) => {
        Some(resolved($c, $err, |raw| $s.resolve_expr(raw))?)
    };
    ($s:expr, $c:expr, $err:expr, opt_u32) => {
        Some($c.read_u32()?)
    };
    ($s:expr, $c:expr, $err:expr, names) => {
        $s.read_name_array($c, $err)?
    };
    ($s:expr, $c:expr, $err:expr, u32) => {
        $c.read_u32()?
    };
    ($s:expr, $c:expr, $err:expr, bool) => {
        $c.read_bool()?
    };
    ($s:expr, $c:expr, $err:expr, binder) => {
        match $c.read_str()?.as_str() {
            "default" => BinderInfo::Default,
            "implicit" => BinderInfo::Implicit,
            "strictImplicit" => BinderInfo::StrictImplicit,
            "instImplicit" => BinderInfo::InstImplicit,
            _ => return Err(SerError::new(ErrorCode::InvalidSyntax, $c.position())),
        }
    };
    ($s:expr, $c:expr, $err:expr, rules) => {{
        let mut rules = Vec::new();
        $c.read_array(|c| match $s.parse_rec_rule(c) {
            Ok(r) => {
                rules.push(r);
                Ok(())
            }
            Err(e) => fail_ser(c, $err, e),
        })?;
        rules
    }};
}

macro_rules! read_object {
    ($s:expr, $c:expr, $( $key:literal => $target:ident : $reader:ident ),* $(,)?) => {{
        let mut err = None;
        $c.read_object(|key, c| {
            match key {
                $($key => $target = read_field!($s, c, &mut err, $reader),)*
                _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
            }
            Ok(())
        }).map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))
    }};
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclTag {
    Axiom,
    Opaque,
    Thm,
    Def,
}
impl DeclTag {
    fn label(self) -> &'static str {
        match self {
            Self::Axiom => "axiom",
            Self::Opaque => "opaque",
            Self::Thm => "thm",
            Self::Def => "def",
        }
    }
}
struct Declaration {
    tag: DeclTag,
    name: Option<NameId>,
    ty: Option<ExprId>,
    value: Option<ExprId>,
    params: Vec<NameId>,
    all: Vec<NameId>,
    safety: Safety,
    red: Reducibility,
}
impl Declaration {
    fn new(tag: DeclTag, mut params: Vec<NameId>, mut all: Vec<NameId>) -> Self {
        params.clear();
        all.clear();
        Self {
            tag,
            name: None,
            ty: None,
            value: None,
            params,
            all,
            safety: Safety::Safe,
            red: Reducibility::Opaque,
        }
    }
}

const SCAN_CHUNK: usize = 1024 * 1024;

#[derive(Clone, Copy)]
enum ScanKind {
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

const UTF8_ACCEPT: u32 = 0;
const UTF8_ERR: u32 = 6;

const fn set_tr(row: u64, from_st: u32, to_st: u32) -> u64 {
    (row & !(0x3Fu64 << from_st)) | ((to_st as u64) << from_st)
}

const UTF8_NONCTRL_DFA: [u64; 256] = {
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
fn utf8_valid_nonctrl(buf: &[u8]) -> bool {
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
struct ScannedLine {
    kind: ScanKind,
    aux: u8,
    id: u32,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

impl ScannedLine {
    #[inline(always)]
    const fn new(kind: ScanKind, aux: u8, id: u32, a: u32, b: u32, c: u32, d: u32) -> Self {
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

struct ByteScanner<'a> {
    bytes: &'a [u8],
    len: usize,
    pos: usize,
}

impl<'a> ByteScanner<'a> {
    #[inline(always)]
    fn eat<const N: usize>(&mut self, expected: &[u8; N]) -> Option<()> {
        let end = self.pos + N;
        if end <= self.len && self.bytes[self.pos..end] == expected[..] {
            self.pos = end;
            Some(())
        } else {
            None
        }
    }

    #[inline(always)]
    fn finish_eol(&self) -> Option<usize> {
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

    fn number(&mut self) -> Option<u64> {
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
    fn id(&mut self) -> Option<u32> {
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
    fn id_slow(&mut self) -> Option<u32> {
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

    fn text<S: Simd>(&mut self, simd: S) -> Option<(u32, u32)> {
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
    fn const_us(&mut self, words: &mut Vec<u32>) -> Option<(u8, u32, u32, u32)> {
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

    fn list(&mut self, words: &mut Vec<u32>) -> Option<(u32, u32)> {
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

    fn boolean(&mut self) -> Option<u32> {
        if self.eat(b"false").is_some() {
            Some(0)
        } else {
            self.eat(b"true")?;
            Some(1)
        }
    }

    #[inline(always)]
    fn binder_info(&mut self) -> Option<u8> {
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
    fn declaration(&mut self, tag: DeclTag, words: &mut Vec<u32>) -> Option<u32> {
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
fn scan_line(bytes: &[u8], base: u32, words: &mut Vec<u32>) -> Option<ScannedLine> {
    dispatch!(Level::new(), simd => scan_line_raw(simd, bytes, bytes.len(), base, words))
        .filter(|&(_, next)| next == bytes.len())
        .map(|(line, _)| line)
}

#[inline(always)]
fn scan_line_raw<S: Simd>(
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
fn find_nl_simd<S: Simd>(simd: S, s: &[u8]) -> Option<usize> {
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
fn find_nl(s: &[u8]) -> Option<usize> {
    if s.len() < 16 {
        return s.iter().position(|&b| b == b'\n');
    }
    dispatch!(Level::new(), simd => find_nl_simd(simd, s))
}

struct ScannedChunk {
    bytes: Vec<u8>,
    lines: Vec<ScannedLine>,
    words: Vec<u32>,
}
impl ScannedChunk {
    fn with_byte_cap(cap: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(cap + 65_600),
            lines: Vec::with_capacity(cap / 32 + 2),
            words: Vec::with_capacity(cap / 24 + 16),
        }
    }

    #[cfg(test)]
    fn scan(bytes: Vec<u8>) -> Self {
        let mut chunk = Self {
            lines: Vec::with_capacity(bytes.len() / 32 + 2),
            words: Vec::with_capacity(bytes.len() / 24 + 16),
            bytes,
        };
        chunk.scan_in();
        chunk
    }

    fn scan_in(&mut self) {
        self.scan_in_range(0, self.bytes.len());
    }

    fn scan_in_range_simd<S: Simd>(&mut self, simd: S, start: usize, limit: usize) {
        let mut pos = start;
        while pos < limit {
            while pos + 40 <= limit && &self.bytes[pos..pos + 14] == b"{\"app\":{\"arg\":" {
                let mut sc = ByteScanner {
                    bytes: &self.bytes[pos..],
                    len: limit - pos,
                    pos: 14,
                };
                let Some(arg) = sc.id() else { break };
                if sc.eat(b",\"fn\":").is_none() {
                    break;
                }
                let Some(func) = sc.id() else { break };
                if sc.eat(b"},\"ie\":").is_none() {
                    break;
                }
                let Some(ie) = sc.id() else { break };
                if sc.eat(b"}\n").is_none() {
                    break;
                }
                self.lines
                    .push(ScannedLine::new(ScanKind::App, 0, ie, arg, func, 0, 0));
                pos += sc.pos;
            }
            if pos >= limit {
                break;
            }
            let saved = self.words.len();
            if let Some((line, adv)) = scan_line_raw(
                simd,
                &self.bytes[pos..],
                limit - pos,
                pos as u32,
                &mut self.words,
            ) {
                self.lines.push(line);
                pos += adv;
                continue;
            }
            self.words.truncate(saved);
            let end = match find_nl_simd(simd, &self.bytes[pos..limit]) {
                Some(rel) => pos + rel,
                None => limit,
            };
            if let Some(last) = self
                .lines
                .last_mut()
                .filter(|l| matches!(l.kind, ScanKind::Fallback))
            {
                last.b = end as u32;
            } else {
                self.lines.push(ScannedLine::new(
                    ScanKind::Fallback,
                    0,
                    0,
                    pos as u32,
                    end as u32,
                    0,
                    0,
                ));
            }
            pos = (end + 1).min(limit);
        }
    }

    fn scan_in_range(&mut self, start: usize, limit: usize) {
        self.lines.clear();
        self.words.clear();
        if start >= limit {
            return;
        }
        let orig_len = self.bytes.len();
        if orig_len < limit + 64 {
            self.bytes.resize(limit + 64, 0);
        }
        dispatch!(Level::new(), simd => self.scan_in_range_simd(simd, start, limit));
        self.bytes.truncate(orig_len);
    }

    #[cfg(unix)]
    fn read_and_scan_at(
        &mut self,
        file: &std::fs::File,
        file_len: usize,
        chunk_idx: usize,
    ) -> Result<(), KernelError> {
        use std::os::unix::fs::FileExt;
        let s = chunk_idx * SCAN_CHUNK;
        let e = ((chunk_idx + 1) * SCAN_CHUNK).min(file_len);
        if s >= e {
            self.lines.clear();
            self.words.clear();
            return Ok(());
        }
        let read_base = if chunk_idx == 0 { 0 } else { s - 1 };
        let init_end = (e + 65_536).min(file_len);
        let init_len = init_end - read_base;
        self.bytes.resize(init_len, 0);
        let mut got = 0usize;
        while got < init_len {
            match file.read_at(&mut self.bytes[got..init_len], (read_base + got) as u64) {
                Ok(0) => break,
                Ok(n) => got += n,
                Err(er) if er.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(er) => {
                    return Err(KernelError::new(
                        None,
                        format!("failed reading NDJSON: {er}"),
                    ));
                }
            }
        }
        self.bytes.truncate(got);
        let first_rel = if chunk_idx == 0 {
            0
        } else {
            let win = (e - s).min(self.bytes.len());
            let Some(p) = find_nl(&self.bytes[..win]) else {
                self.lines.clear();
                self.words.clear();
                return Ok(());
            };
            p + 1
        };
        let tail_from = (e - 1 - read_base).min(self.bytes.len());
        loop {
            if let Some(p) = find_nl(&self.bytes[tail_from..]) {
                let limit_rel = tail_from + p + 1;
                self.scan_in_range(first_rel, limit_rel);
                return Ok(());
            }
            let cur_end = read_base + self.bytes.len();
            if cur_end >= file_len {
                let len = self.bytes.len();
                self.scan_in_range(first_rel, len);
                return Ok(());
            }
            let more_end = (cur_end + 262_144).min(file_len);
            let old_len = self.bytes.len();
            self.bytes.resize(old_len + (more_end - cur_end), 0);
            let mut g2 = old_len;
            while g2 < self.bytes.len() {
                match file.read_at(&mut self.bytes[g2..], (read_base + g2) as u64) {
                    Ok(0) => break,
                    Ok(n) => g2 += n,
                    Err(er) if er.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(er) => {
                        return Err(KernelError::new(
                            None,
                            format!("failed reading NDJSON: {er}"),
                        ));
                    }
                }
            }
            self.bytes.truncate(g2);
            if g2 == old_len {
                self.scan_in_range(first_rel, g2);
                return Ok(());
            }
        }
    }
}

enum DeferredTask {
    Body {
        ty: ExprId,
        value: ExprId,
        require_prop_ty: bool,
    },
    Axiom {
        ty: ExprId,
    },
    Inductive(Box<DeferredInductive>),
    Done,
}

struct DeferredBody {
    decl_index: usize,
    order_ceiling: u32,
    name: NameId,
    task: DeferredTask,
}

#[derive(Clone, Default)]
struct ExportIdTable {
    identity_len: u32,
    contig_len: u32,
    dense: Vec<u32>,
    sparse: FlatMap<u64, u32>,
}

impl ExportIdTable {
    const DENSE_LIMIT: u64 = 128_000_000;
    const EMPTY: u32 = u32::MAX;

    fn with_dense_capacity(cap: usize) -> Self {
        Self {
            identity_len: 0,
            contig_len: 0,
            dense: Vec::with_capacity(cap),
            sparse: FlatMap::new(),
        }
    }

    #[inline(always)]
    fn insert(&mut self, key: u64, val: u32) -> bool {
        debug_assert_ne!(val, Self::EMPTY);
        if self.dense.is_empty() && self.dense.capacity() == 0 {
            if key == self.identity_len as u64 && val == self.identity_len {
                self.identity_len += 1;
                return true;
            }
            if key < self.identity_len as u64 {
                return false;
            }
            if key < Self::DENSE_LIMIT && self.identity_len > 0 {
                self.dense.extend(0..self.identity_len);
                self.contig_len = self.identity_len;
                self.identity_len = 0;
            }
        }
        if key < Self::DENSE_LIMIT {
            let idx = key as usize;
            if idx == self.dense.len() {
                self.dense.push(val);
                if self.contig_len as usize == idx {
                    self.contig_len = (idx + 1) as u32;
                }
                return true;
            }
            if idx > self.dense.len() {
                self.dense.resize(idx + 1, Self::EMPTY);
            }
            if self.dense[idx] != Self::EMPTY {
                return false;
            }
            self.dense[idx] = val;
            while (self.contig_len as usize) < self.dense.len()
                && self.dense[self.contig_len as usize] != Self::EMPTY
            {
                self.contig_len += 1;
            }
            true
        } else {
            if self.sparse.contains_key(&key) {
                return false;
            }
            self.sparse.insert(key, val);
            true
        }
    }

    #[inline(always)]
    fn next_seq_id(&self) -> Option<u32> {
        if !self.sparse.is_empty() {
            None
        } else if self.dense.is_empty() {
            Some(self.identity_len)
        } else if self.contig_len as usize == self.dense.len() {
            Some(self.contig_len)
        } else {
            None
        }
    }

    #[inline(always)]
    fn map_seq(&self, raw: u32) -> u32 {
        if self.dense.is_empty() {
            raw
        } else {
            self.dense[raw as usize]
        }
    }

    #[inline(always)]
    fn has_u32(&self, key: u32) -> bool {
        key < self.contig_len || key < self.identity_len || self.get(u64::from(key)).is_some()
    }

    #[inline(always)]
    fn get_u32(&self, key: u32) -> Option<u32> {
        if key < self.contig_len {
            Some(self.dense[key as usize])
        } else if key < self.identity_len {
            Some(key)
        } else {
            self.get(u64::from(key))
        }
    }

    #[inline(always)]
    fn get(&self, key: u64) -> Option<u32> {
        if key < self.contig_len as u64 {
            return Some(self.dense[key as usize]);
        }
        if key < self.identity_len as u64 {
            return Some(key as u32);
        }
        if key < Self::DENSE_LIMIT {
            self.dense
                .get(key as usize)
                .copied()
                .filter(|x| *x != Self::EMPTY)
        } else {
            self.sparse.get(&key).copied()
        }
    }
}

const DEP_MANY: u32 = 1 << 31;

struct DepRecorder {
    expr_start: u32,
    pin_unit: u32,
    unit_of_const: Vec<u32>,
    unit_spans: Vec<(u32, u32)>,
    pending: Vec<(u32, NameId)>,
    stamp: Vec<u32>,
    edges: Vec<u32>,
    edge_ends: Vec<u32>,
    broken: bool,
}

impl Default for DepRecorder {
    fn default() -> Self {
        Self::new(0)
    }
}

impl DepRecorder {
    fn new(decl_cap: usize) -> Self {
        Self {
            expr_start: 0,
            pin_unit: 0,
            unit_of_const: Vec::with_capacity(decl_cap),
            unit_spans: Vec::with_capacity(decl_cap),
            pending: Vec::new(),
            stamp: vec![0],
            edges: Vec::with_capacity(decl_cap * 8),
            edge_ends: {
                let mut v = Vec::with_capacity(decl_cap + 1);
                v.push(0);
                v
            },
            broken: false,
        }
    }

    #[inline(always)]
    fn mark(&mut self, u: u32, here: u32) {
        if u > here {
            self.broken = true;
            return;
        }
        if u == here {
            return;
        }
        if let Some(st) = self.stamp.get_mut(u as usize)
            && *st != here + 1
        {
            *st = here + 1;
            self.edges.push(u);
        }
    }

    #[inline(always)]
    fn on_const(&mut self, env: &Environment, cname: NameId, here: u32) -> u32 {
        if let Some(info) = env.get(cname) {
            let u = self
                .unit_of_const
                .get(info.order_id as usize)
                .copied()
                .unwrap_or(u32::MAX);
            if u != u32::MAX {
                self.mark(u, here);
                return u + 1;
            }
            0
        } else {
            self.pending.push((here, cname));
            here + 1
        }
    }

    #[inline(always)]
    fn join_child(&mut self, acc: &mut u32, c: ExprId, s: u32, here: u32) {
        if s != 0 {
            if c < self.expr_start {
                let u = if (s & DEP_MANY) != 0 {
                    s & !DEP_MANY
                } else {
                    s - 1
                };
                self.mark(u, here);
            }
            if *acc == 0 {
                *acc = s;
            } else if *acc != s {
                *acc = DEP_MANY | here;
            }
        }
    }

    #[inline(always)]
    fn on_one_sum(&mut self, a: ExprId, sa: u32, here: u32) -> u32 {
        let mut acc = 0;
        self.join_child(&mut acc, a, sa, here);
        if (acc & DEP_MANY) != 0 {
            DEP_MANY | here
        } else {
            acc
        }
    }

    #[inline(always)]
    fn on_pair_sum(&mut self, a: ExprId, sa: u32, b: ExprId, sb: u32, here: u32) -> u32 {
        let mut acc = 0;
        self.join_child(&mut acc, a, sa, here);
        self.join_child(&mut acc, b, sb, here);
        if (acc & DEP_MANY) != 0 {
            DEP_MANY | here
        } else {
            acc
        }
    }

    #[inline(always)]
    fn on_triple_sum(
        &mut self,
        (a, sa): (ExprId, u32),
        (b, sb): (ExprId, u32),
        (c, sc): (ExprId, u32),
        here: u32,
    ) -> u32 {
        let mut acc = 0;
        self.join_child(&mut acc, a, sa, here);
        self.join_child(&mut acc, b, sb, here);
        self.join_child(&mut acc, c, sc, here);
        if (acc & DEP_MANY) != 0 {
            DEP_MANY | here
        } else {
            acc
        }
    }

    #[inline(always)]
    fn on_one(&mut self, wf: &WfCache, a: ExprId, here: u32) -> u32 {
        self.on_one_sum(a, wf.dep_sum(a), here)
    }

    #[inline(always)]
    fn on_pair(&mut self, wf: &WfCache, a: ExprId, b: ExprId, here: u32) -> u32 {
        self.on_pair_sum(a, wf.dep_sum(a), b, wf.dep_sum(b), here)
    }

    #[inline(always)]
    fn on_triple(&mut self, wf: &WfCache, a: ExprId, b: ExprId, c: ExprId, here: u32) -> u32 {
        self.on_triple_sum(
            (a, wf.dep_sum(a)),
            (b, wf.dep_sum(b)),
            (c, wf.dep_sum(c)),
            here,
        )
    }

    fn on_str(&mut self, env: &Environment, here: u32) -> u32 {
        let w = &env.wk;
        let mut acc = 0u32;
        for nm in [
            w.string_ty,
            w.string_mk,
            w.string_of_list,
            w.char_ty,
            w.char_of_nat,
            w.list_ty,
            w.list_nil,
            w.list_cons,
        ] {
            let s = self.on_const(env, nm, here);
            if s != 0 {
                if acc == 0 {
                    acc = s;
                } else if acc != s {
                    acc = DEP_MANY | here;
                }
            }
        }
        if (acc & DEP_MANY) != 0 {
            DEP_MANY | here
        } else {
            acc
        }
    }

    #[inline(always)]
    fn on_root(&mut self, wf: &WfCache, e: ExprId, here: u32) {
        if e < self.expr_start {
            let s = wf.dep_sum(e);
            if s != 0 {
                let u = if (s & DEP_MANY) != 0 {
                    s & !DEP_MANY
                } else {
                    s - 1
                };
                self.mark(u, here);
            }
        }
    }

    fn set_span(&mut self, lo: usize, hi: usize, val: u32) {
        if hi > self.unit_of_const.len() {
            self.unit_of_const.resize(hi, u32::MAX);
        }
        self.unit_of_const[lo..hi].fill(val);
    }

    fn finish_deferred(&mut self, lo: usize, hi: usize, expr_len: u32, here: u32) {
        if lo >= hi {
            self.broken = true;
            return;
        }
        self.set_span(lo, hi, here);
        self.unit_spans.push((lo as u32, hi as u32));
        self.edge_ends.push(self.edges.len() as u32);
        if self.stamp.len() <= (here as usize) + 1 {
            self.stamp.resize((here as usize) + 2, 0);
        }
        self.expr_start = expr_len;
    }

    fn finish_non_deferred(&mut self, lo: usize, hi: usize, expr_len: u32, here: u32) {
        self.set_span(lo, hi, u32::MAX);
        if let Some(&last) = self.edge_ends.last() {
            self.edges.truncate(last as usize);
        }
        while self.pending.last().is_some_and(|p| p.0 == here) {
            self.pending.pop();
        }
        self.pin_unit = here;
        self.expr_start = expr_len;
    }
}

/// Incremental importer state holding export ID tables across streaming sessions (`--serve`).
pub struct ImporterSession {
    /// Verified kernel environment.
    pub env: Environment,
    name_map: ExportIdTable,
    level_map: ExportIdTable,
    expr_map: ExportIdTable,
    scratch_lparams: Vec<NameId>,
    scratch_names: Vec<NameId>,
    scratch_levels: Vec<LevelId>,
    wf_cache: WfCache,
    dep_rec: DepRecorder,
    decl_count: usize,
    track_profile: bool,
    wf_ns: u64,
    ind_serial_ns: u64,
}

impl Default for ImporterSession {
    fn default() -> Self {
        Self::new()
    }
}

impl ImporterSession {
    /// Creates a fresh [`ImporterSession`] seeded with `in:0 = Anon` and `il:0 = Zero`.
    #[inline]
    pub fn new() -> Self {
        Self::with_capacities(4096, 4096)
    }

    /// Creates a fresh [`ImporterSession`] pre-sized for `unique_cap` unique AST nodes
    /// and `export_id_cap` raw export expression IDs.
    pub fn with_capacities(unique_cap: usize, export_id_cap: usize) -> Self {
        Self::start(None, unique_cap, export_id_cap)
    }

    /// Starts an [`ImporterSession`] pre-loaded with a verified NDJSON or `.leanker` base.
    pub fn from_base(bytes: &[u8], opts: &CheckOptions) -> Result<Self, KernelError> {
        let records = export_records(bytes)?;
        let est = (records.len() / 56).clamp(64, 64_000_000);
        let mut session = Self::with_capacities(est, est * 2);
        session.ingest_ndjson(records, opts)?;
        Ok(session)
    }

    fn start(syntax: Option<&Environment>, unique_cap: usize, export_id_cap: usize) -> Self {
        let env = Environment::for_import(syntax, unique_cap);
        let mut name_map = if export_id_cap > 65_536 {
            ExportIdTable::with_dense_capacity((unique_cap / 8).max(4096))
        } else {
            ExportIdTable::default()
        };
        let _ = name_map.insert(0, 0);
        let mut level_map = ExportIdTable::default();
        let _ = level_map.insert(0, LevelArena::ZERO);
        let expr_map = ExportIdTable::default();
        let mut wf_cache = WfCache::new();
        let decl_cap = if export_id_cap > 65_536 {
            let capped_uniq = unique_cap.min(ExportIdTable::DENSE_LIMIT as usize);
            wf_cache.reserve_exact_nodes(capped_uniq);
            (unique_cap / 64).max(1024)
        } else {
            0
        };
        let mut dep_rec = DepRecorder::new(decl_cap);
        env.sync_wf_cache(&mut wf_cache);
        dep_rec.expr_start = env.exprs.len() as u32;
        Self {
            env,
            name_map,
            level_map,
            expr_map,
            scratch_lparams: Vec::new(),
            scratch_names: Vec::new(),
            scratch_levels: Vec::new(),
            wf_cache,
            dep_rec,
            decl_count: 0,
            track_profile: false,
            wf_ns: 0,
            ind_serial_ns: 0,
        }
    }

    #[inline]
    fn check_wf_profiled(
        &mut self,
        e: ExprId,
        lparams: &[NameId],
        safety: Safety,
        ceiling: u32,
        allowed_self: &[NameId],
    ) -> Result<(), KernelError> {
        if self.track_profile {
            let t0 = Instant::now();
            let r = self.env.check_expr_wf_monotonic(
                e,
                lparams,
                safety,
                ceiling,
                allowed_self,
                &mut self.wf_cache,
            );
            self.wf_ns += t0.elapsed().as_nanos() as u64;
            r
        } else {
            self.env.check_expr_wf_monotonic(
                e,
                lparams,
                safety,
                ceiling,
                allowed_self,
                &mut self.wf_cache,
            )
        }
    }

    #[inline(always)]
    fn resolve_name(&self, raw: u64) -> Result<NameId, KernelError> {
        self.name_map
            .get(raw)
            .ok_or_else(|| KernelError::new(None, format!("unknown export name id {raw}")))
    }

    #[inline(always)]
    fn resolve_level(&self, raw: u64) -> Result<LevelId, KernelError> {
        self.level_map
            .get(raw)
            .ok_or_else(|| KernelError::new(None, format!("unknown export level id {raw}")))
    }

    #[inline(always)]
    fn resolve_expr(&self, raw: u64) -> Result<ExprId, KernelError> {
        self.expr_map
            .get(raw)
            .ok_or_else(|| KernelError::new(None, format!("unknown export expr id {raw}")))
    }

    /// Releases export ID lookup tables and well-formedness cache memory after ingestion.
    pub fn clear_tables(&mut self) {
        self.name_map = ExportIdTable::default();
        self.level_map = ExportIdTable::default();
        self.expr_map = ExportIdTable::default();
        self.scratch_lparams = Vec::new();
        self.scratch_names = Vec::new();
        self.scratch_levels = Vec::new();
        self.wf_cache = WfCache::new();
        self.dep_rec = DepRecorder::default();
    }

    fn prepare_and_clear(&mut self, deferred: &mut Vec<DeferredBody>, opts: &CheckOptions) {
        if resolve_worker_count(opts.jobs) > 1 && deferred.len() >= 512 {
            reorder_deferred(&mut self.env, deferred, &self.dep_rec);
        }
        if !opts.required_constants.is_empty() && deferred.len() > opts.required_constants.len() {
            prune_deferred_cone(&self.env, deferred, &opts.required_constants);
        }
        if !opts.exit_after_check {
            self.clear_tables();
        }
    }

    fn finish_checks_timed(
        &mut self,
        deferred: &[DeferredBody],
        opts: &CheckOptions,
        io_ns: u64,
        parse_ns: u64,
        t_total: Instant,
    ) -> Result<CheckReport, KernelError> {
        let t_seal = Instant::now();
        self.env.seal_shared();
        let seal_ms = t_seal.elapsed().as_secs_f64() * 1000.0;

        let workers = resolve_worker_count(opts.jobs);
        let top_k = if opts.profile {
            if opts.profile_top == 0 {
                15
            } else {
                opts.profile_top
            }
        } else {
            0
        };
        let t_par = Instant::now();
        let par_stats = if workers <= 1 || deferred.len() < 128 {
            run_deferred_serial(&self.env, deferred, opts.profile, top_k)?
        } else {
            run_deferred_checks_opts(
                &self.env,
                deferred,
                workers,
                opts.profile,
                top_k,
                opts.exit_after_check,
            )?
        };
        let parallel_wall_ms = t_par.elapsed().as_secs_f64() * 1000.0;
        opts.validate_policy(&self.env)?;
        let axioms = self.env.axiom_names();

        let profile = if opts.profile {
            let total_wall_ms = t_total.elapsed().as_secs_f64() * 1000.0;
            Some(PerfReport {
                stages: StageTimings {
                    io_read_ms: io_ns as f64 / 1_000_000.0,
                    parse_intern_ms: parse_ns as f64 / 1_000_000.0,
                    wf_check_ms: self.wf_ns as f64 / 1_000_000.0,
                    inductive_serial_ms: self.ind_serial_ns as f64 / 1_000_000.0,
                    seal_ms,
                    parallel_wall_ms,
                    parallel_cpu_ms: par_stats.cpu_ms,
                    worker_min_ms: par_stats.worker_min_ms,
                    worker_max_ms: par_stats.worker_max_ms,
                    workers_used: par_stats.workers_used,
                    total_wall_ms,
                },
                arena: ArenaStats {
                    unique_names: self.env.names.len(),
                    unique_levels: self.env.levels.len(),
                    base_expr_nodes: self.env.exprs.len(),
                    constants: self.env.len(),
                    deferred_decls: deferred.len(),
                },
                counters: par_stats.counters,
                hotspots: par_stats.hotspots,
                namespaces: par_stats.namespaces,
            })
        } else {
            None
        };

        Ok(CheckReport {
            constants: self.env.len(),
            declarations: self.decl_count,
            axioms,
            profile,
        })
    }

    /// Streams and verifies an NDJSON buffer into `self.env` using `opts`.
    pub fn ingest_ndjson(
        &mut self,
        ndjson: &[u8],
        opts: &CheckOptions,
    ) -> Result<CheckReport, KernelError> {
        let mark = self.env.checkpoint();
        let prev_decls = self.decl_count;
        let saved_maps = (
            self.name_map.clone(),
            self.level_map.clone(),
            self.expr_map.clone(),
        );
        match self.ingest_ndjson_mode(ndjson, opts, false) {
            Ok(rep) => {
                self.env.commit_checkpoint();
                Ok(rep)
            }
            Err(e) => {
                self.env.rollback(&mark);
                self.env.commit_checkpoint();
                self.decl_count = prev_decls;
                (self.name_map, self.level_map, self.expr_map) = saved_maps;
                self.wf_cache = WfCache::new();
                self.env.sync_wf_cache(&mut self.wf_cache);
                Err(e)
            }
        }
    }

    fn ingest_ndjson_mode(
        &mut self,
        ndjson: &[u8],
        opts: &CheckOptions,
        oneshot: bool,
    ) -> Result<CheckReport, KernelError> {
        let t_total = Instant::now();
        self.track_profile = opts.profile;
        self.wf_ns = 0;
        self.ind_serial_ns = 0;
        self.env.sync_wf_cache(&mut self.wf_cache);
        if !oneshot {
            self.dep_rec = DepRecorder::default();
            self.dep_rec.expr_start = self.env.exprs.len() as u32;
        }
        if ndjson.len() >= 65_536 {
            self.env.exprs.set_bulk_import(true);
        }
        let mut deferred = Vec::new();
        if ndjson.len() < SCAN_CHUNK || resolve_worker_count(opts.jobs) == 1 {
            self.apply_bytes(ndjson, &mut deferred, &mut Vec::with_capacity(256))?;
        } else {
            self.ingest_stream(
                std::io::Cursor::new(ndjson),
                ndjson.len() as u64,
                opts,
                &mut deferred,
            )?;
        }

        let ingest_total_ns = t_total.elapsed().as_nanos() as u64;
        if oneshot {
            self.prepare_and_clear(&mut deferred, opts);
        } else if resolve_worker_count(opts.jobs) > 1 && deferred.len() >= 512 {
            reorder_deferred(&mut self.env, &mut deferred, &self.dep_rec);
        }
        let sub_ns = self.wf_ns.saturating_add(self.ind_serial_ns);
        let parse_ns = ingest_total_ns.saturating_sub(sub_ns);
        self.finish_checks_timed(&deferred, opts, 0, parse_ns, t_total)
    }
    fn apply_chunk(
        &mut self,
        chunk: &ScannedChunk,
        deferred: &mut Vec<DeferredBody>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), KernelError> {
        use ScanKind::*;
        for &line in &chunk.lines {
            let here = deferred.len() as u32;
            if self.env.exprs.is_pure_bulk()
                && let Some(exp_id) = self.expr_map.next_seq_id()
                && line.id == exp_id
            {
                let seq_entry: Option<(ExprId, (u32, u32), u32)> = match line.kind {
                    App if line.a < exp_id && line.b < exp_id => {
                        let (arg, func) =
                            (self.expr_map.map_seq(line.a), self.expr_map.map_seq(line.b));
                        let (fo, fp, fd) = self.wf_cache.get_raw(func);
                        let (ao, ap, ad) = self.wf_cache.get_raw(arg);
                        let ds = self.dep_rec.on_pair_sum(func, fd, arg, ad, here);
                        Some((
                            self.env.exprs.bulk_app(func, arg),
                            (fo.max(ao), fp | ap),
                            ds,
                        ))
                    }
                    Lam | Pi if line.a < exp_id && line.c < exp_id => {
                        if self.name_map.has_u32(line.b) {
                            let (body, ty) =
                                (self.expr_map.map_seq(line.a), self.expr_map.map_seq(line.c));
                            let (to, tp, td) = self.wf_cache.get_raw(ty);
                            let (bo, bp, bd) = self.wf_cache.get_raw(body);
                            let ds = self.dep_rec.on_pair_sum(ty, td, body, bd, here);
                            let tag = if matches!(line.kind, Lam) {
                                crate::expr::TAG_LAM
                            } else {
                                crate::expr::TAG_PI
                            };
                            Some((
                                self.env.exprs.bulk_binder(tag, ty, body),
                                (to.max(bo), tp | bp),
                                ds,
                            ))
                        } else {
                            None
                        }
                    }
                    Const if line.aux <= 3 => {
                        if let Some(n) = self.name_map.get_u32(line.a) {
                            if line.aux == 0 {
                                let wf = self.env.const_wf(n, &[]);
                                let ds = self.dep_rec.on_const(&self.env, n, here);
                                Some((self.env.exprs.bulk_const(false, n, &[]), wf, ds))
                            } else {
                                let raw3 = [line.b, line.c, line.d];
                                let cnt = line.aux as usize;
                                let (mut us, mut hp, mut ok) = ([0u32; 3], false, true);
                                for k in 0..cnt {
                                    if let Some(u) = self.level_map.get_u32(raw3[k]) {
                                        hp |= self.env.levels.has_param(u);
                                        us[k] = u;
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                }
                                if ok {
                                    let wf = self.env.const_wf(n, &us[..cnt]);
                                    let ds = self.dep_rec.on_const(&self.env, n, here);
                                    Some((self.env.exprs.bulk_const(hp, n, &us[..cnt]), wf, ds))
                                } else {
                                    None
                                }
                            }
                        } else {
                            None
                        }
                    }
                    Bvar => Some((self.env.exprs.bulk_bvar(line.a), (0, 0), 0)),
                    Sort => self.level_map.get_u32(line.a).map(|u| {
                        let wf = self.env.sort_wf(u);
                        (
                            self.env.exprs.bulk_sort(self.env.levels.has_param(u), u),
                            wf,
                            0,
                        )
                    }),
                    Proj if line.b < exp_id => self.name_map.get_u32(line.c).map(|n| {
                        let st = self.expr_map.map_seq(line.b);
                        let (so, sp, sd) = self.wf_cache.get_raw(st);
                        let ds = self.dep_rec.on_one_sum(st, sd, here);
                        (self.env.exprs.bulk_proj(n, line.a, st), (so, sp), ds)
                    }),
                    Let if line.a < exp_id && line.c < exp_id && line.d < exp_id => {
                        self.name_map.has_u32(line.b).then(|| {
                            let (body, ty, val) = (
                                self.expr_map.map_seq(line.a),
                                self.expr_map.map_seq(line.c),
                                self.expr_map.map_seq(line.d),
                            );
                            let (to, tp, td) = self.wf_cache.get_raw(ty);
                            let (vo, vp, vd) = self.wf_cache.get_raw(val);
                            let (bo, bp, bd) = self.wf_cache.get_raw(body);
                            let ds =
                                self.dep_rec
                                    .on_triple_sum((ty, td), (val, vd), (body, bd), here);
                            (
                                self.env.exprs.bulk_let(ty, val, body),
                                (to.max(vo).max(bo), tp | vp | bp),
                                ds,
                            )
                        })
                    }
                    _ => None,
                };
                if let Some((eid, wf, ds)) = seq_entry {
                    self.wf_cache.put_dep(eid, wf, ds);
                    let ok = self.expr_map.insert(u64::from(exp_id), eid);
                    debug_assert!(ok);
                    continue;
                }
            }
            self.apply_scanned(line, &chunk.bytes, &chunk.words, deferred, scratch)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn apply_scanned(
        &mut self,
        line: ScannedLine,
        bytes: &[u8],
        words: &[u32],
        deferred: &mut Vec<DeferredBody>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), KernelError> {
        use ScanKind::*;
        let ScannedLine {
            kind,
            aux,
            id,
            a,
            b,
            c,
            d,
        } = line;
        let name = |s: &Self, raw| s.resolve_name(u64::from(raw));
        let level = |s: &Self, raw| s.resolve_level(u64::from(raw));
        let expr = |s: &Self, raw| s.resolve_expr(u64::from(raw));
        let text = |start, end| std::str::from_utf8(&bytes[start as usize..end as usize]).unwrap();
        let pure_bulk = self.env.exprs.is_pure_bulk();
        let (eid, wf) = match kind {
            Fallback => {
                let mut inner = None;
                let result =
                    for_each_ndjson_line(&bytes[a as usize..b as usize], scratch, |_, cur| {
                        self.ingest_record(cur, deferred).map_err(|e| {
                            inner = Some(e);
                            SerError::new(ErrorCode::InvalidSyntax, cur.position())
                        })
                    });
                return result.map(|_| ()).map_err(|e| {
                    inner.unwrap_or_else(|| {
                        KernelError::new(None, format!("malformed NDJSON export: {e}"))
                    })
                });
            }
            NameStr | NameNum => {
                if id == 0 {
                    return Err(KernelError::new(
                        None,
                        "cannot redefine anonymous name id 0",
                    ));
                }
                let pre = name(self, a)?;
                let nid = if matches!(kind, NameStr) {
                    self.env.names.mk_str(pre, text(b, c))
                } else {
                    self.env
                        .names
                        .mk_num(pre, u64::from(b) | (u64::from(c) << 32))
                };
                return if self.name_map.insert(u64::from(id), nid) {
                    Ok(())
                } else {
                    Err(KernelError::new(
                        None,
                        format!("duplicate export name id {id}"),
                    ))
                };
            }
            Succ | Max | IMax | Param => {
                if id == 0 {
                    return Err(KernelError::new(None, "cannot redefine zero level id 0"));
                }
                let lid = match kind {
                    Succ => {
                        let u = level(self, a)?;
                        self.env.levels.mk_succ(u)
                    }
                    Param => {
                        let n = name(self, a)?;
                        if n == 0 {
                            return Err(KernelError::new(None, "anonymous universe parameter"));
                        }
                        self.env.levels.mk_param(n)
                    }
                    _ => {
                        let (x, y) = (level(self, a)?, level(self, b)?);
                        if matches!(kind, Max) {
                            self.env.levels.mk_max(x, y)
                        } else {
                            self.env.levels.mk_imax(x, y)
                        }
                    }
                };
                return if self.level_map.insert(u64::from(id), lid) {
                    Ok(())
                } else {
                    Err(KernelError::new(
                        None,
                        format!("duplicate export level id {id}"),
                    ))
                };
            }
            Bvar => (
                if pure_bulk {
                    self.env.exprs.bulk_bvar(a)
                } else {
                    self.env.exprs.mk_bvar(a)
                },
                (0, 0),
            ),
            Sort => {
                let u = level(self, a)?;
                let wf = self.env.sort_wf(u);
                let e = if pure_bulk {
                    self.env.exprs.bulk_sort(self.env.levels.has_param(u), u)
                } else {
                    self.env.exprs.mk_sort(&self.env.levels, u)
                };
                (e, wf)
            }
            App => {
                let (arg, func) = (expr(self, a)?, expr(self, b)?);
                let wf = self.wf_cache.node_pair(func, arg);
                let e = if pure_bulk {
                    self.env.exprs.bulk_app(func, arg)
                } else {
                    self.env.exprs.mk_app(func, arg)
                };
                (e, wf)
            }
            Const => {
                let n = name(self, a)?;
                match aux {
                    0 => {
                        let wf = self.env.const_wf(n, &[]);
                        let e = if pure_bulk {
                            self.env.exprs.bulk_const(false, n, &[])
                        } else {
                            self.env.exprs.mk_const(&self.env.levels, n, &[])
                        };
                        (e, wf)
                    }
                    1..=3 => {
                        let raw3 = [b, c, d];
                        let mut us = [0u32; 3];
                        let (cnt, mut hp) = (aux as usize, false);
                        for k in 0..cnt {
                            let u = level(self, raw3[k])?;
                            hp |= self.env.levels.has_param(u);
                            us[k] = u;
                        }
                        let wf = self.env.const_wf(n, &us[..cnt]);
                        let e = if pure_bulk {
                            self.env.exprs.bulk_const(hp, n, &us[..cnt])
                        } else {
                            self.env.exprs.mk_const(&self.env.levels, n, &us[..cnt])
                        };
                        (e, wf)
                    }
                    _ => {
                        let (st, len) = (b as usize, c as usize);
                        let mut us = std::mem::take(&mut self.scratch_levels);
                        us.clear();
                        let mut hp = false;
                        for &raw in &words[st..st + len] {
                            let u = level(self, raw)?;
                            hp |= self.env.levels.has_param(u);
                            us.push(u);
                        }
                        let wf = self.env.const_wf(n, &us);
                        let e = if pure_bulk {
                            self.env.exprs.bulk_const(hp, n, &us)
                        } else {
                            self.env.exprs.mk_const(&self.env.levels, n, &us)
                        };
                        self.scratch_levels = us;
                        (e, wf)
                    }
                }
            }
            Lam | Pi => {
                let (body, n, ty) = (expr(self, a)?, name(self, b)?, expr(self, c)?);
                let wf = self.wf_cache.node_pair(ty, body);
                let e = if pure_bulk {
                    let tag = if matches!(kind, Lam) {
                        crate::expr::TAG_LAM
                    } else {
                        crate::expr::TAG_PI
                    };
                    self.env.exprs.bulk_binder(tag, ty, body)
                } else {
                    let bi = match aux {
                        0 => BinderInfo::Default,
                        1 => BinderInfo::Implicit,
                        2 => BinderInfo::StrictImplicit,
                        _ => BinderInfo::InstImplicit,
                    };
                    if matches!(kind, Lam) {
                        self.env.exprs.mk_lam(n, bi, ty, body)
                    } else {
                        self.env.exprs.mk_pi(n, bi, ty, body)
                    }
                };
                (e, wf)
            }
            Let => {
                let (body, n, ty, val) = (
                    expr(self, a)?,
                    name(self, b)?,
                    expr(self, c)?,
                    expr(self, d)?,
                );
                let wf = self.wf_cache.node_triple(ty, val, body);
                let e = if pure_bulk {
                    self.env.exprs.bulk_let(ty, val, body)
                } else {
                    self.env.exprs.mk_let(n, ty, val, body)
                };
                (e, wf)
            }
            Proj => {
                let (st, n) = (expr(self, b)?, name(self, c)?);
                let wf = self.wf_cache.node_one(st);
                let e = if pure_bulk {
                    self.env.exprs.bulk_proj(n, a, st)
                } else {
                    self.env.exprs.mk_proj(n, a, st)
                };
                (e, wf)
            }
            Nat => (
                self.env
                    .exprs
                    .intern_nat(NatLit::Small(u64::from(a) | (u64::from(b) << 32))),
                self.env.nat_wf(),
            ),
            Str => (self.env.exprs.intern_str(text(a, b)), self.env.str_wf()),
            Decl(tag) => {
                let tail = &words[(a as usize).min(words.len())..];
                let mut decl = Declaration::new(
                    tag,
                    std::mem::take(&mut self.scratch_lparams),
                    std::mem::take(&mut self.scratch_names),
                );
                for &raw in &words[tail[0] as usize..(tail[0] + tail[1]) as usize] {
                    decl.all.push(name(self, raw)?);
                }
                for &raw in &words[tail[2] as usize..(tail[2] + tail[3]) as usize] {
                    decl.params.push(name(self, raw)?);
                }
                decl.name = Some(name(self, tail[4])?);
                decl.ty = Some(expr(self, tail[5])?);
                if tag != DeclTag::Axiom {
                    decl.value = Some(expr(self, tail[6])?);
                }
                decl.safety = match tail[7] {
                    0 => Safety::Safe,
                    1 => Safety::Partial,
                    _ => Safety::Unsafe,
                };
                decl.red = match tail[8] {
                    1 => Reducibility::Abbrev,
                    2 => Reducibility::Regular(tail[9]),
                    _ => Reducibility::Opaque,
                };
                self.admit_decl(decl, deferred)?;
                self.decl_count += 1;
                return Ok(());
            }
        };
        let here = deferred.len() as u32;
        if eid >= self.dep_rec.expr_start {
            let ds = self.compute_expr_dep(eid, here);
            self.wf_cache.put_dep(eid, wf, ds);
        } else {
            if (eid as usize) >= self.wf_cache.len() {
                self.wf_cache.put(eid, wf);
            }
            self.dep_rec.on_root(&self.wf_cache, eid, here);
        }
        if !self.expr_map.insert(u64::from(id), eid) {
            return Err(KernelError::new(
                None,
                format!("duplicate export expr id {id}"),
            ));
        }
        Ok(())
    }

    fn apply_bytes(
        &mut self,
        bytes: &[u8],
        deferred: &mut Vec<DeferredBody>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), KernelError> {
        let mut chunk = ScannedChunk {
            bytes: bytes.to_vec(),
            lines: Vec::with_capacity(bytes.len() / 32),
            words: Vec::with_capacity(64),
        };
        chunk.scan_in();
        self.apply_chunk(&chunk, deferred, scratch)
    }

    fn ingest_stream(
        &mut self,
        mut reader: impl std::io::BufRead,
        bytes_hint: u64,
        opts: &CheckOptions,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(u64, u64), KernelError> {
        use std::io::Read;
        use std::sync::mpsc::{Receiver, SyncSender, sync_channel};
        if bytes_hint >= 65_536 || bytes_hint == 0 {
            self.env.exprs.set_bulk_import(true);
        }
        let workers = if bytes_hint >= SCAN_CHUNK as u64 {
            resolve_worker_count(opts.jobs).min(6)
        } else {
            1
        };
        let chunk_cap = if bytes_hint == 0 {
            256 * 1024
        } else {
            (bytes_hint as usize).min(SCAN_CHUNK)
        };
        let mut scratch = Vec::with_capacity(256);
        let mut io_ns = 0;
        let mut parse_ns = 0;
        type Task = (ScannedChunk, SyncSender<ScannedChunk>);
        let max_inflight = (workers + 2).max(4);
        let (send, receive) = sync_channel::<Task>(max_inflight);
        let (free_tx, free_rx) = sync_channel::<ScannedChunk>(max_inflight + 2);
        let receive = Mutex::new(receive);
        std::thread::scope(|scope| {
            let receive = &receive;
            if workers > 1 {
                for _ in 0..workers {
                    scope.spawn(move || {
                        while let Ok((mut chunk, result)) = receive.lock().unwrap().recv() {
                            chunk.scan_in();
                            let _ = result.send(chunk);
                        }
                    });
                }
            }
            let mut pending: std::collections::VecDeque<Receiver<ScannedChunk>> =
                std::collections::VecDeque::with_capacity(max_inflight);
            let mut eof = false;
            let result = (|| {
                while !eof || !pending.is_empty() {
                    while !eof && pending.len() < max_inflight {
                        let t = Instant::now();
                        let mut chunk = free_rx
                            .try_recv()
                            .unwrap_or_else(|_| ScannedChunk::with_byte_cap(chunk_cap));
                        chunk.bytes.clear();
                        reader
                            .by_ref()
                            .take(SCAN_CHUNK as u64)
                            .read_to_end(&mut chunk.bytes)
                            .and_then(|_| {
                                if chunk.bytes.last().is_some_and(|b| *b != b'\n') {
                                    reader.read_until(b'\n', &mut chunk.bytes)
                                } else {
                                    Ok(0)
                                }
                            })
                            .map_err(|e| {
                                KernelError::new(None, format!("failed reading NDJSON stream: {e}"))
                            })?;
                        io_ns += t.elapsed().as_nanos() as u64;

                        eof = chunk.bytes.is_empty();
                        if !eof {
                            if workers > 1 {
                                let (done, ready) = sync_channel(1);
                                send.send((chunk, done)).unwrap();
                                pending.push_back(ready);
                                continue;
                            }
                            let t = Instant::now();
                            self.apply_bytes(&chunk.bytes, deferred, &mut scratch)?;
                            parse_ns += t.elapsed().as_nanos() as u64;
                            let _ = free_tx.try_send(chunk);
                        }
                    }
                    if let Some(ready) = pending.pop_front() {
                        let t = Instant::now();
                        let chunk = ready.recv().unwrap();
                        self.apply_chunk(&chunk, deferred, &mut scratch)?;
                        parse_ns += t.elapsed().as_nanos() as u64;
                        let _ = free_tx.try_send(chunk);
                    }
                }
                Ok((io_ns, parse_ns))
            })();
            drop(send);
            drop(pending);
            result
        })
    }

    fn ingest_record(
        &mut self,
        cur: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut rec_in: Option<u64> = None;
        let mut name_built: Option<NameId> = None;
        let mut name_num: Option<(u64, u64)> = None;
        let mut rec_il: Option<u64> = None;
        let mut lvl_succ: Option<u64> = None;
        let mut lvl_param: Option<u64> = None;
        let mut lvl_max: Option<(u64, u64)> = None;
        let mut lvl_imax: Option<(u64, u64)> = None;
        let mut rec_ie: Option<u64> = None;
        let mut expr_built: Option<ExprId> = None;
        let mut inner_err: Option<KernelError> = None;

        let ser_res = cur.read_object(|key, c| match key {
            "meta" => c.skip_value(),
            "in" => {
                rec_in = Some(c.read_u64()?);
                Ok(())
            }
            "str" => {
                let mut pre: Option<u64> = None;
                let mut deferred_s: Option<String> = None;
                let mut built: Option<NameId> = None;
                c.read_object(|k2, c2| match k2 {
                    "pre" => {
                        let p_raw = c2.read_u64()?;
                        pre = Some(p_raw);
                        if let Some(ref ds) = deferred_s {
                            match self.resolve_name(p_raw) {
                                Ok(p_id) => built = Some(self.env.names.mk_str(p_id, ds)),
                                Err(ke) => return fail_ser(c2, &mut inner_err, ke),
                            }
                        }
                        Ok(())
                    }
                    "str" => {
                        let js = c2.read_str()?;
                        if let Some(p_raw) = pre {
                            match self.resolve_name(p_raw) {
                                Ok(p_id) => built = Some(self.env.names.mk_str(p_id, js.as_str())),
                                Err(ke) => return fail_ser(c2, &mut inner_err, ke),
                            }
                        } else {
                            deferred_s = Some(js.as_str().to_owned());
                        }
                        Ok(())
                    }
                    _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                })?;
                name_built = Some(
                    built.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                );
                Ok(())
            }
            "num" => {
                let mut pre = None;
                let mut num = None;
                c.read_object(|k2, c2| match k2 {
                    "pre" => {
                        pre = Some(c2.read_u64()?);
                        Ok(())
                    }
                    "i" => {
                        num = Some(c2.read_u64()?);
                        Ok(())
                    }
                    _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                })?;
                name_num = Some((
                    pre.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                    num.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                ));
                Ok(())
            }
            "il" => {
                rec_il = Some(c.read_u64()?);
                Ok(())
            }
            "succ" => {
                lvl_succ = Some(c.read_u64()?);
                Ok(())
            }
            "param" => {
                lvl_param = Some(c.read_u64()?);
                Ok(())
            }
            "max" => {
                lvl_max = Some(read_u64_pair(c)?);
                Ok(())
            }
            "imax" => {
                lvl_imax = Some(read_u64_pair(c)?);
                Ok(())
            }
            "ie" => {
                rec_ie = Some(c.read_u64()?);
                Ok(())
            }
            "bvar" => {
                expr_built = Some(self.env.exprs.mk_bvar(c.read_u32()?));
                Ok(())
            }
            "sort" => {
                let raw_u = c.read_u64()?;
                match self.resolve_level(raw_u) {
                    Ok(u) => {
                        expr_built = Some(self.env.exprs.mk_sort(&self.env.levels, u));
                        Ok(())
                    }
                    Err(ke) => fail_ser(c, &mut inner_err, ke),
                }
            }
            "natVal" => {
                let s = c.read_str()?;
                match NatLit::from_decimal_str(s.as_str()) {
                    Some(nl) => {
                        expr_built = Some(self.env.exprs.intern_nat(nl));
                        Ok(())
                    }
                    None => fail_ser(
                        c,
                        &mut inner_err,
                        KernelError::new(None, "invalid natVal decimal string"),
                    ),
                }
            }
            "strVal" => {
                let s = c.read_str()?;
                expr_built = Some(self.env.exprs.intern_str(s.as_str()));
                Ok(())
            }
            "const" => match self.parse_expr_const(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "app" => match self.parse_expr_app(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "lam" => match self.parse_expr_binder(c, false) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "forallE" => match self.parse_expr_binder(c, true) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "letE" => match self.parse_expr_let(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "proj" => match self.parse_expr_proj(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "axiom" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| {
                s.ingest_decl(c2, DeclTag::Axiom, deferred)
            }),
            "opaque" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| {
                s.ingest_decl(c2, DeclTag::Opaque, deferred)
            }),
            "thm" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| {
                s.ingest_decl(c2, DeclTag::Thm, deferred)
            }),
            "def" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| {
                s.ingest_decl(c2, DeclTag::Def, deferred)
            }),
            "quot" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_quot(c2)),
            "inductive" => {
                self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_inductive(c2, deferred))
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
        });

        if let Some(ke) = inner_err {
            return Err(ke);
        }
        if let Err(se) = ser_res {
            return Err(KernelError::new(None, format!("JSON syntax error: {se}")));
        }

        if let Some(id) = rec_in {
            if id == 0 {
                return Err(KernelError::new(
                    None,
                    "cannot redefine anonymous name id 0",
                ));
            }
            let nid = if let Some(built) = name_built {
                built
            } else if let Some((pre_raw, num)) = name_num {
                let pre = self.resolve_name(pre_raw)?;
                self.env.names.mk_num(pre, num)
            } else {
                return Err(KernelError::new(None, "incomplete `in` record"));
            };
            if !self.name_map.insert(id, nid) {
                return Err(KernelError::new(
                    None,
                    format!("duplicate export name id {id}"),
                ));
            }
        } else if let Some(id) = rec_il {
            if id == 0 {
                return Err(KernelError::new(None, "cannot redefine zero level id 0"));
            }
            let lid = if let Some(u_raw) = lvl_succ {
                let u = self.resolve_level(u_raw)?;
                self.env.levels.mk_succ(u)
            } else if let Some(p_raw) = lvl_param {
                let p = self.resolve_name(p_raw)?;
                if p == 0 {
                    return Err(KernelError::new(None, "anonymous universe parameter"));
                }
                self.env.levels.mk_param(p)
            } else if let Some((a_raw, b_raw)) = lvl_max {
                let a = self.resolve_level(a_raw)?;
                let b = self.resolve_level(b_raw)?;
                self.env.levels.mk_max(a, b)
            } else if let Some((a_raw, b_raw)) = lvl_imax {
                let a = self.resolve_level(a_raw)?;
                let b = self.resolve_level(b_raw)?;
                self.env.levels.mk_imax(a, b)
            } else {
                return Err(KernelError::new(None, "incomplete `il` record"));
            };
            if !self.level_map.insert(id, lid) {
                return Err(KernelError::new(
                    None,
                    format!("duplicate export level id {id}"),
                ));
            }
        } else if let Some(id) = rec_ie {
            let eid = expr_built.ok_or_else(|| KernelError::new(None, "incomplete `ie` record"))?;
            self.env.record_expr_wf(&mut self.wf_cache, eid);
            let here = deferred.len() as u32;
            if eid >= self.dep_rec.expr_start {
                let ds = self.compute_expr_dep(eid, here);
                let wf = self.wf_cache.node_one(eid);
                self.wf_cache.put_dep(eid, wf, ds);
            } else {
                self.dep_rec.on_root(&self.wf_cache, eid, here);
            }
            if !self.expr_map.insert(id, eid) {
                return Err(KernelError::new(
                    None,
                    format!("duplicate export expr id {id}"),
                ));
            }
        }
        Ok(())
    }

    fn wrap_decl_parse<'de, 's>(
        &mut self,
        c: &mut JsonCursor<'de, 's>,
        inner_err: &mut Option<KernelError>,
        f: impl FnOnce(&mut Self, &mut JsonCursor<'de, 's>) -> Result<(), KernelError>,
    ) -> flexser::Result<()> {
        match f(self, c) {
            Ok(()) => {
                self.decl_count += 1;
                Ok(())
            }
            Err(ke) => fail_ser(c, inner_err, ke),
        }
    }
    fn parse_expr_const(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut us = std::mem::take(&mut self.scratch_levels);
        us.clear();
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => {
                name = Some(resolved(c2, &mut err, |raw| self.resolve_name(raw))?);
                Ok(())
            }
            "us" => c2.read_array(|c3| match self.resolve_level(c3.read_u64()?) {
                Ok(u) => {
                    us.push(u);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
        let n = name.ok_or_else(|| KernelError::new(None, "missing const.name"))?;
        let e = self.env.exprs.mk_const(&self.env.levels, n, &us);
        self.scratch_levels = us;
        Ok(e)
    }

    fn parse_expr_app(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<ExprId, KernelError> {
        let mut func = None;
        let mut arg = None;
        read_object!(self, c,
            "fn" => func: opt_expr,
            "arg" => arg: opt_expr,
        )?;
        Ok(self.env.exprs.mk_app(
            func.ok_or_else(|| KernelError::new(None, "missing app.fn"))?,
            arg.ok_or_else(|| KernelError::new(None, "missing app.arg"))?,
        ))
    }

    fn parse_expr_binder(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        is_pi: bool,
    ) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut ty = None;
        let mut body = None;
        let mut bi = BinderInfo::Default;
        read_object!(self, c,
            "name" => name: opt_name,
            "type" => ty: opt_expr,
            "body" => body: opt_expr,
            "binderInfo" => bi: binder,
        )?;
        let n = name.unwrap_or(0);
        let t = ty.ok_or_else(|| KernelError::new(None, "missing binder.type"))?;
        let b = body.ok_or_else(|| KernelError::new(None, "missing binder.body"))?;
        Ok(if is_pi {
            self.env.exprs.mk_pi(n, bi, t, b)
        } else {
            self.env.exprs.mk_lam(n, bi, t, b)
        })
    }

    fn parse_expr_let(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut ty = None;
        let mut val = None;
        let mut body = None;
        let mut nondep = false;
        read_object!(self, c,
            "name" => name: opt_name,
            "type" => ty: opt_expr,
            "value" => val: opt_expr,
            "body" => body: opt_expr,
            "nondep" => nondep: bool,
        )?;
        let _ = nondep;
        Ok(self.env.exprs.mk_let(
            name.unwrap_or(0),
            ty.ok_or_else(|| KernelError::new(None, "missing letE.type"))?,
            val.ok_or_else(|| KernelError::new(None, "missing letE.value"))?,
            body.ok_or_else(|| KernelError::new(None, "missing letE.body"))?,
        ))
    }

    fn parse_expr_proj(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<ExprId, KernelError> {
        let mut sname = None;
        let mut idx = None;
        let mut s = None;
        read_object!(self, c,
            "typeName" => sname: opt_name,
            "idx" => idx: opt_u32,
            "struct" => s: opt_expr,
        )?;
        Ok(self.env.exprs.mk_proj(
            sname.ok_or_else(|| KernelError::new(None, "missing proj.typeName"))?,
            idx.ok_or_else(|| KernelError::new(None, "missing proj.idx"))?,
            s.ok_or_else(|| KernelError::new(None, "missing proj.struct"))?,
        ))
    }

    fn read_name_array(
        &self,
        c: &mut JsonCursor<'_, '_>,
        err: &mut Option<KernelError>,
    ) -> flexser::Result<Vec<NameId>> {
        let mut out = Vec::new();
        self.read_name_array_into(c, err, &mut out)?;
        Ok(out)
    }

    fn read_name_array_into(
        &self,
        c: &mut JsonCursor<'_, '_>,
        err: &mut Option<KernelError>,
        out: &mut Vec<NameId>,
    ) -> flexser::Result<()> {
        out.clear();
        c.read_array(|c2| match self.resolve_name(c2.read_u64()?) {
            Ok(n) => {
                out.push(n);
                Ok(())
            }
            Err(ke) => fail_ser(c2, err, ke),
        })
    }

    fn validate_decl_header(&self, name: NameId, lparams: &[NameId]) -> Result<(), KernelError> {
        if name == 0 {
            return Err(KernelError::new(None, "anonymous declaration name"));
        }
        if lparams.contains(&0) || has_dup_names(lparams) {
            return Err(KernelError::new(
                Some(self.env.names.display(name)),
                "invalid or duplicate universe parameters",
            ));
        }
        Ok(())
    }

    fn ingest_decl(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        tag: DeclTag,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut d = Declaration::new(
            tag,
            std::mem::take(&mut self.scratch_lparams),
            std::mem::take(&mut self.scratch_names),
        );
        let mut err = None;
        c.read_object(|k, c| {
            match k {
                "name" => d.name = Some(resolved(c, &mut err, |raw| self.resolve_name(raw))?),
                "type" => d.ty = Some(resolved(c, &mut err, |raw| self.resolve_expr(raw))?),
                "value" if tag != DeclTag::Axiom => {
                    d.value = Some(resolved(c, &mut err, |raw| self.resolve_expr(raw))?)
                }
                "levelParams" => self.read_name_array_into(c, &mut err, &mut d.params)?,
                "all" if tag != DeclTag::Axiom => {
                    self.read_name_array_into(c, &mut err, &mut d.all)?
                }
                "isUnsafe" if matches!(tag, DeclTag::Axiom | DeclTag::Opaque) => {
                    d.safety = if c.read_bool()? {
                        Safety::Unsafe
                    } else {
                        Safety::Safe
                    }
                }
                "safety" if tag == DeclTag::Def => {
                    d.safety = match c.read_str()?.as_str() {
                        "safe" => Safety::Safe,
                        "partial" => Safety::Partial,
                        "unsafe" => Safety::Unsafe,
                        _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
                    }
                }
                "hints" if tag == DeclTag::Def => {
                    d.red = if c.peek_ws()? == b'"' {
                        match c.read_str()?.as_str() {
                            "abbrev" => Reducibility::Abbrev,
                            "opaque" => Reducibility::Opaque,
                            _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
                        }
                    } else {
                        let mut h = None;
                        c.read_object(|k, c| match k {
                            "regular" => {
                                h = Some(c.read_u32()?);
                                Ok(())
                            }
                            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
                        })?;
                        Reducibility::Regular(
                            h.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                        )
                    };
                }
                _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
            }
            Ok(())
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
        self.admit_decl(d, deferred)
    }

    fn compute_expr_dep(&mut self, eid: ExprId, here: u32) -> u32 {
        let ent = self.env.exprs.entry(eid);
        match ent.w0 & 0xF {
            3 => self.dep_rec.on_const(&self.env, ent.w1, here),
            4..=6 => self.dep_rec.on_pair(&self.wf_cache, ent.w1, ent.w2, here),
            7 => self
                .dep_rec
                .on_triple(&self.wf_cache, ent.w1, ent.w2, ent.w3, here),
            9 => self.dep_rec.on_str(&self.env, here),
            10 => self.dep_rec.on_one(&self.wf_cache, ent.w3, here),
            _ => 0,
        }
    }

    fn admit_decl(
        &mut self,
        d: Declaration,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let missing = |field| KernelError::new(None, format!("missing {}.{field}", d.tag.label()));
        let n = d.name.ok_or_else(|| missing("name"))?;
        let t = d.ty.ok_or_else(|| missing("type"))?;
        let v = if d.tag == DeclTag::Axiom {
            0
        } else {
            d.value.ok_or_else(|| missing("value"))?
        };
        self.validate_decl_header(n, &d.params)?;
        let pre_ceiling = self.env.len() as u32;
        let ty_ceiling = if d.tag == DeclTag::Axiom {
            pre_ceiling
        } else {
            u32::MAX
        };
        self.check_wf_profiled(t, &d.params, d.safety, ty_ceiling, &[])
            .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
        let kind = match d.tag {
            DeclTag::Axiom => DeclKind::Axiom,
            DeclTag::Opaque => DeclKind::Opaque,
            DeclTag::Thm => DeclKind::Theorem,
            DeclTag::Def => DeclKind::Def {
                value: (d.safety == Safety::Safe).then_some(v),
                reducibility: if d.safety == Safety::Safe {
                    d.red
                } else {
                    Reducibility::Opaque
                },
            },
        };
        self.env.insert(ConstantInfo {
            name: n,
            level_params: d.params.clone(),
            ty: t,
            safety: d.safety,
            order_id: 0,
            kind,
        })?;
        let order_ceiling = if d.safety != Safety::Safe && d.tag != DeclTag::Axiom {
            self.env.len() as u32
        } else {
            pre_ceiling
        };
        let task = if d.tag == DeclTag::Axiom {
            DeferredTask::Axiom { ty: t }
        } else {
            let allowed_self = if d.safety != Safety::Safe {
                if d.all.is_empty() {
                    std::slice::from_ref(&n)
                } else {
                    &d.all
                }
            } else {
                &[]
            };
            self.check_wf_profiled(v, &d.params, d.safety, pre_ceiling, allowed_self)
                .map_err(|e| KernelError::new(Some(self.env.names.display(n)), e.message))?;
            DeferredTask::Body {
                ty: t,
                value: v,
                require_prop_ty: d.tag == DeclTag::Thm,
            }
        };
        let here = deferred.len() as u32;
        self.dep_rec.on_root(&self.wf_cache, t, here);
        if d.tag != DeclTag::Axiom {
            self.dep_rec.on_root(&self.wf_cache, v, here);
        }
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling,
            name: n,
            task,
        });
        self.dep_rec.finish_deferred(
            pre_ceiling as usize,
            self.env.len(),
            self.env.exprs.len() as u32,
            here,
        );
        self.scratch_lparams = d.params;
        self.scratch_names = d.all;
        Ok(())
    }

    fn ingest_quot(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<(), KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut kind_str = None;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => {
                name = Some(resolved(c2, &mut err, |raw| self.resolve_name(raw))?);
                Ok(())
            }
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => {
                ty = Some(resolved(c2, &mut err, |raw| self.resolve_expr(raw))?);
                Ok(())
            }
            "kind" => {
                kind_str = Some(c2.read_str()?.as_str().to_owned());
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing quot.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing quot.type"))?;
        let ks = kind_str.ok_or_else(|| KernelError::new(None, "missing quot.kind"))?;
        self.validate_decl_header(n, &lparams)?;
        let prev_c = self.env.len();
        check_and_add_quot(&mut self.env, n, lparams, t, &ks)?;
        self.env.sync_wf_cache(&mut self.wf_cache);
        let cur_u = self.dep_rec.unit_spans.len() as u32;
        self.dep_rec.finish_non_deferred(
            prev_c,
            self.env.len(),
            self.env.exprs.len() as u32,
            cur_u,
        );
        Ok(())
    }

    fn ingest_inductive(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut types = Vec::new();
        let mut ctors = Vec::new();
        let mut recs = Vec::new();
        let mut err = None;

        c.read_object(|k, c2| match k {
            "types" => c2.read_array(|c3| match self.parse_raw_ind_type(c3) {
                Ok(t) => {
                    types.push(t);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            "ctors" => c2.read_array(|c3| match self.parse_raw_ctor(c3) {
                Ok(ct) => {
                    ctors.push(ct);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            "recs" => c2.read_array(|c3| match self.parse_raw_rec(c3) {
                Ok(rc) => {
                    recs.push(rc);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

        let t0 = if self.track_profile {
            Some(Instant::now())
        } else {
            None
        };
        let here = deferred.len() as u32;
        for it in &types {
            self.dep_rec.on_root(&self.wf_cache, it.ty, here);
        }
        for ct in &ctors {
            self.dep_rec.on_root(&self.wf_cache, ct.ty, here);
        }
        for rc in &recs {
            self.dep_rec.on_root(&self.wf_cache, rc.ty, here);
            for rl in &rc.rules {
                self.dep_rec.on_root(&self.wf_cache, rl.rhs, here);
            }
        }
        let first_name = types.first().map_or(0, |t| t.name);
        let prev_c = self.env.len();
        let maybe_def =
            try_admit_inductive_deferred(&mut self.env, types, ctors, recs, &mut self.wf_cache)?;
        if let Some(st) = t0 {
            self.ind_serial_ns += st.elapsed().as_nanos() as u64;
        }
        if let Some(d_ind) = maybe_def {
            deferred.push(DeferredBody {
                decl_index: self.decl_count,
                order_ceiling: d_ind.order_ceiling,
                name: first_name,
                task: DeferredTask::Inductive(Box::new(d_ind)),
            });
            self.dep_rec
                .finish_deferred(prev_c, self.env.len(), self.env.exprs.len() as u32, here);
        } else if prev_c < self.env.len() {
            deferred.push(DeferredBody {
                decl_index: self.decl_count,
                order_ceiling: prev_c as u32,
                name: first_name,
                task: DeferredTask::Done,
            });
            self.dep_rec
                .finish_deferred(prev_c, self.env.len(), self.env.exprs.len() as u32, here);
        } else {
            self.dep_rec.finish_non_deferred(
                prev_c,
                self.env.len(),
                self.env.exprs.len() as u32,
                here,
            );
        }
        Ok(())
    }

    fn parse_raw_ind_type(&self, c: &mut JsonCursor<'_, '_>) -> Result<RawIndType, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut num_params = 0u32;
        let mut num_indices = 0u32;
        let mut all = Vec::new();
        let mut ctors = Vec::new();
        let mut num_nested = 0u32;
        let mut is_rec = false;
        let mut is_reflexive = false;
        let mut unsafe_decl = false;
        read_object!(self, c,
            "name" => name: opt_name,
            "levelParams" => lparams: names,
            "type" => ty: opt_expr,
            "numParams" => num_params: u32,
            "numIndices" => num_indices: u32,
            "all" => all: names,
            "ctors" => ctors: names,
            "numNested" => num_nested: u32,
            "isRec" => is_rec: bool,
            "isReflexive" => is_reflexive: bool,
            "isUnsafe" => unsafe_decl: bool,
        )?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing indType.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing indType.type"))?;
        self.validate_decl_header(n, &lparams)?;
        Ok(RawIndType {
            name: n,
            level_params: lparams,
            ty: t,
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_reflexive,
            unsafe_decl,
        })
    }

    fn parse_raw_ctor(&self, c: &mut JsonCursor<'_, '_>) -> Result<RawCtor, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut induct = None;
        let mut cidx = 0u32;
        let mut num_params = 0u32;
        let mut num_fields = 0u32;
        let mut unsafe_decl = false;
        read_object!(self, c,
            "name" => name: opt_name,
            "levelParams" => lparams: names,
            "type" => ty: opt_expr,
            "induct" => induct: opt_name,
            "cidx" => cidx: u32,
            "numParams" => num_params: u32,
            "numFields" => num_fields: u32,
            "isUnsafe" => unsafe_decl: bool,
        )?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing ctor.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing ctor.type"))?;
        let ind = induct.ok_or_else(|| KernelError::new(None, "missing ctor.induct"))?;
        self.validate_decl_header(n, &lparams)?;
        Ok(RawCtor {
            name: n,
            level_params: lparams,
            ty: t,
            induct: ind,
            cidx,
            num_params,
            num_fields,
            unsafe_decl,
        })
    }

    fn parse_raw_rec(&self, c: &mut JsonCursor<'_, '_>) -> Result<RawRec, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut all = Vec::new();
        let mut num_params = 0u32;
        let mut num_indices = 0u32;
        let mut num_motives = 0u32;
        let mut num_minors = 0u32;
        let mut rules = Vec::new();
        let mut k_flag = false;
        let mut unsafe_decl = false;
        read_object!(self, c,
            "name" => name: opt_name,
            "levelParams" => lparams: names,
            "type" => ty: opt_expr,
            "all" => all: names,
            "numParams" => num_params: u32,
            "numIndices" => num_indices: u32,
            "numMotives" => num_motives: u32,
            "numMinors" => num_minors: u32,
            "rules" => rules: rules,
            "k" => k_flag: bool,
            "isUnsafe" => unsafe_decl: bool,
        )?;

        let n = name.ok_or_else(|| KernelError::new(None, "missing rec.name"))?;
        let t = ty.ok_or_else(|| KernelError::new(None, "missing rec.type"))?;
        self.validate_decl_header(n, &lparams)?;
        Ok(RawRec {
            name: n,
            level_params: lparams,
            ty: t,
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k: k_flag,
            unsafe_decl,
        })
    }

    fn parse_rec_rule(&self, c: &mut JsonCursor<'_, '_>) -> Result<RecRule, KernelError> {
        let mut ctor = None;
        let mut nfields = 0u32;
        let mut rhs = None;
        read_object!(self, c,
            "ctor" => ctor: opt_name,
            "nfields" => nfields: u32,
            "rhs" => rhs: opt_expr,
        )?;
        Ok(RecRule {
            ctor: ctor.ok_or_else(|| KernelError::new(None, "missing rule.ctor"))?,
            nfields,
            rhs: rhs.ok_or_else(|| KernelError::new(None, "missing rule.rhs"))?,
        })
    }
}

fn decl_namespace(env: &Environment, name: NameId) -> NameId {
    match env.names.get(name) {
        crate::env::NameData::Anon => 0,
        crate::env::NameData::Str(p, _) | crate::env::NameData::Num(p, _) => p,
    }
}

fn decl_kind_tag(env: &Environment, d: &DeferredBody) -> &'static str {
    match d.task {
        DeferredTask::Axiom { .. } => "axm",
        DeferredTask::Inductive(_) | DeferredTask::Done => "ind",
        DeferredTask::Body {
            require_prop_ty: true,
            ..
        } => "thm",
        DeferredTask::Body {
            require_prop_ty: false,
            ..
        } => match env.get(d.name).map(|c| &c.kind) {
            Some(DeclKind::Opaque) => "opaq",
            _ => "def",
        },
    }
}

fn verify_one_deferred(
    worker: &mut WorkerTcSession,
    env: &Environment,
    d: &DeferredBody,
) -> Result<(), KernelError> {
    match &d.task {
        DeferredTask::Body {
            ty,
            value,
            require_prop_ty,
        } => worker
            .with_tc(env, d.order_ceiling, None, true, |tc| {
                tc.check_decl_body(*ty, *value, *require_prop_ty)
            })
            .map_err(|e| KernelError::new(Some(env.names.display(d.name)), e.message)),
        DeferredTask::Axiom { ty } => worker
            .with_tc(env, d.order_ceiling, None, true, |tc| {
                tc.ensure_type_sort(*ty).map(|_| ())
            })
            .map_err(|e| KernelError::new(Some(env.names.display(d.name)), e.message)),
        DeferredTask::Inductive(d_ind) => verify_inductive_deferred(env, worker, d_ind),
        DeferredTask::Done => Ok(()),
    }
}

fn resolve_worker_count(jobs: usize) -> usize {
    if jobs == 0 {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    } else {
        jobs
    }
}

#[derive(Default)]
struct ParallelRunStats {
    cpu_ms: f64,
    worker_min_ms: f64,
    worker_max_ms: f64,
    workers_used: usize,
    counters: TcCounters,
    hotspots: Vec<DeclHotspot>,
    namespaces: Vec<NamespaceHotspot>,
}

struct RawDeclTiming {
    decl_idx: usize,
    ns_id: NameId,
    elapsed_us: u64,
    steps: u64,
    def_eqs: u64,
    substs: u64,
}

fn finalize_profile_timings(
    env: &Environment,
    deferred: &[DeferredBody],
    mut raw: Vec<RawDeclTiming>,
    top_k: usize,
) -> (Vec<DeclHotspot>, Vec<NamespaceHotspot>) {
    let mut ns_acc: FlatMap<NameId, (u64, usize)> = FlatMap::with_capacity(256);
    for item in &raw {
        let entry = ns_acc.get_mut(&item.ns_id);
        if let Some(slot) = entry {
            slot.0 += item.elapsed_us;
            slot.1 += 1;
        } else {
            ns_acc.insert(item.ns_id, (item.elapsed_us, 1));
        }
    }
    tessera_order::sort_by_key(&mut raw, |r| core::cmp::Reverse(r.elapsed_us));
    let hotspots: Vec<DeclHotspot> = raw
        .into_iter()
        .take(top_k)
        .map(|r| {
            let d = &deferred[r.decl_idx];
            let ns_str = if r.ns_id == 0 {
                "<root>".to_owned()
            } else {
                env.names.display(r.ns_id)
            };
            DeclHotspot {
                name: env.names.display(d.name),
                namespace: ns_str,
                kind: decl_kind_tag(env, d),
                elapsed_us: r.elapsed_us,
                reduction_steps: r.steps,
                def_eq_calls: r.def_eqs,
                subst_materialized: r.substs,
            }
        })
        .collect();

    let mut ns_vec: Vec<(NameId, u64, usize)> =
        ns_acc.iter().map(|(&k, &(us, c))| (k, us, c)).collect();
    tessera_order::sort_by_key(&mut ns_vec, |x| core::cmp::Reverse(x.1));
    let namespaces: Vec<NamespaceHotspot> = ns_vec
        .into_iter()
        .take(10)
        .map(|(nid, us, cnt)| NamespaceHotspot {
            namespace: if nid == 0 {
                "<root>".to_owned()
            } else {
                env.names.display(nid)
            },
            total_ms: us as f64 / 1000.0,
            decl_count: cnt,
        })
        .collect();
    (hotspots, namespaces)
}

fn run_deferred_serial_body(
    env: &Environment,
    deferred: &[DeferredBody],
    profile: bool,
    top_k: usize,
    ext_stack: bool,
) -> Result<ParallelRunStats, KernelError> {
    let t_w = Instant::now();
    let mut worker = WorkerTcSession::new(env);
    if ext_stack {
        worker.set_extended_stack();
    }
    let mut timings = if profile {
        Vec::with_capacity(deferred.len())
    } else {
        Vec::new()
    };
    for (idx, d) in deferred.iter().enumerate() {
        if profile {
            let (c0, t0) = (worker.counters(), Instant::now());
            verify_one_deferred(&mut worker, env, d)?;
            let (us, dc) = (
                t0.elapsed().as_micros() as u64,
                worker.counters().delta_from(&c0),
            );
            timings.push(RawDeclTiming {
                decl_idx: idx,
                ns_id: decl_namespace(env, d.name),
                elapsed_us: us,
                steps: dc.total_reduction_steps(),
                def_eqs: dc.def_eq_calls,
                substs: dc.subst_materialized,
            });
        } else {
            verify_one_deferred(&mut worker, env, d)?;
        }
    }
    let ms = t_w.elapsed().as_secs_f64() * 1000.0;
    let (hotspots, namespaces) = if profile {
        finalize_profile_timings(env, deferred, timings, top_k)
    } else {
        (Vec::new(), Vec::new())
    };
    Ok(ParallelRunStats {
        cpu_ms: ms,
        worker_min_ms: ms,
        worker_max_ms: ms,
        workers_used: 1,
        counters: worker.counters(),
        hotspots,
        namespaces,
    })
}

fn run_deferred_serial(
    env: &Environment,
    deferred: &[DeferredBody],
    profile: bool,
    top_k: usize,
) -> Result<ParallelRunStats, KernelError> {
    if deferred.len() < 32 {
        return run_deferred_serial_body(env, deferred, profile, top_k, false);
    }
    std::thread::scope(|sc| {
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(sc, || {
                run_deferred_serial_body(env, deferred, profile, top_k, true)
            })
            .map_err(|e| KernelError::new(None, format!("worker spawn failed: {e}")))?
            .join()
            .unwrap_or_else(|_| Err(KernelError::new(None, "worker panic")))
    })
}

fn prune_deferred_cone(env: &Environment, deferred: &mut Vec<DeferredBody>, required: &[String]) {
    let mut seeds = Vec::with_capacity(required.len());
    for req in required {
        let Some(nid) = env.names.lookup_dotted(req) else {
            return;
        };
        if env.get(nid).is_none() {
            return;
        }
        seeds.push(nid);
    }
    let n_names = env.names.len();
    let mut owner_decl = vec![u32::MAX; n_names];
    let mut keep_decl = vec![false; deferred.len()];
    let mut ind_names = Vec::new();
    let mut ind_exprs = Vec::new();
    for (idx, d) in deferred.iter().enumerate() {
        match &d.task {
            DeferredTask::Inductive(ind) => {
                ind_names.clear();
                ind_exprs.clear();
                ind.collect_cone_members(&mut ind_names, &mut ind_exprs);
                for &nm in &ind_names {
                    if (nm as usize) < n_names {
                        owner_decl[nm as usize] = idx as u32;
                    }
                }
            }
            DeferredTask::Axiom { .. } => {
                if (d.name as usize) < n_names {
                    owner_decl[d.name as usize] = idx as u32;
                }
                seeds.push(d.name);
            }
            DeferredTask::Body { .. } => {
                if (d.name as usize) < n_names {
                    owner_decl[d.name as usize] = idx as u32;
                }
            }
            DeferredTask::Done => {}
        }
    }

    let mut seen_const = vec![0u64; (n_names + 63) >> 6];
    let mut seen_expr = vec![0u64; (env.exprs.len() + 63) >> 6];
    let mut cstack = Vec::with_capacity(1024);
    let mut estack = Vec::with_capacity(4096);
    let push_c = |nm: NameId, sc: &mut [u64], cs: &mut Vec<NameId>| {
        let i = nm as usize;
        if (i >> 6) < sc.len() {
            let bit = 1u64 << (i & 63);
            if (sc[i >> 6] & bit) == 0 {
                sc[i >> 6] |= bit;
                cs.push(nm);
            }
        }
    };
    let push_e = |eid: ExprId, se: &mut [u64], es: &mut Vec<ExprId>| {
        let i = eid as usize;
        if (i >> 6) < se.len() {
            let bit = 1u64 << (i & 63);
            if (se[i >> 6] & bit) == 0 {
                se[i >> 6] |= bit;
                es.push(eid);
            }
        }
    };

    for nm in seeds {
        push_c(nm, &mut seen_const, &mut cstack);
    }

    while !cstack.is_empty() || !estack.is_empty() {
        while let Some(cname) = cstack.pop() {
            if let Some(&u) = owner_decl.get(cname as usize)
                && u != u32::MAX
                && !keep_decl[u as usize]
            {
                keep_decl[u as usize] = true;
                match &deferred[u as usize].task {
                    DeferredTask::Body { ty, value, .. } => {
                        push_e(*ty, &mut seen_expr, &mut estack);
                        push_e(*value, &mut seen_expr, &mut estack);
                    }
                    DeferredTask::Axiom { ty } => {
                        push_e(*ty, &mut seen_expr, &mut estack);
                    }
                    DeferredTask::Inductive(ind) => {
                        ind_names.clear();
                        ind_exprs.clear();
                        ind.collect_cone_members(&mut ind_names, &mut ind_exprs);
                        for &nm in &ind_names {
                            push_c(nm, &mut seen_const, &mut cstack);
                        }
                        for &ex in &ind_exprs {
                            push_e(ex, &mut seen_expr, &mut estack);
                        }
                    }
                    DeferredTask::Done => {}
                }
            }
            if let Some(info) = env.get(cname) {
                push_e(info.ty, &mut seen_expr, &mut estack);
                match &info.kind {
                    DeclKind::Def { value: Some(v), .. } => {
                        push_e(*v, &mut seen_expr, &mut estack);
                    }
                    DeclKind::Inductive { ctors, all, .. } => {
                        for &t in all {
                            push_c(t, &mut seen_const, &mut cstack);
                            if let Some(rn) = env.names.lookup_str(t, "rec") {
                                push_c(rn, &mut seen_const, &mut cstack);
                            }
                        }
                        for &c in ctors {
                            push_c(c, &mut seen_const, &mut cstack);
                        }
                    }
                    DeclKind::Constructor { induct, .. } => {
                        push_c(*induct, &mut seen_const, &mut cstack);
                    }
                    DeclKind::Recursor { all, rules, .. } => {
                        for &t in all {
                            push_c(t, &mut seen_const, &mut cstack);
                        }
                        for rl in rules {
                            push_c(rl.ctor, &mut seen_const, &mut cstack);
                            push_e(rl.rhs, &mut seen_expr, &mut estack);
                        }
                    }
                    DeclKind::Quot(_) => {
                        for qn in [
                            env.wk.quot,
                            env.wk.quot_mk,
                            env.wk.quot_lift,
                            env.wk.quot_ind,
                        ] {
                            push_c(qn, &mut seen_const, &mut cstack);
                        }
                        if let Some(eq_id) = env.names.lookup_str(0, "Eq") {
                            push_c(eq_id, &mut seen_const, &mut cstack);
                        }
                    }
                    _ => {}
                }
            }
        }
        while let Some(eid) = estack.pop() {
            let ent = env.exprs.entry(eid);
            match (ent.w0 & 0xF) as u8 {
                crate::expr::TAG_CONST => push_c(ent.w1, &mut seen_const, &mut cstack),
                crate::expr::TAG_APP | crate::expr::TAG_LAM | crate::expr::TAG_PI => {
                    push_e(ent.w1, &mut seen_expr, &mut estack);
                    push_e(ent.w2, &mut seen_expr, &mut estack);
                }
                crate::expr::TAG_LET => {
                    push_e(ent.w1, &mut seen_expr, &mut estack);
                    push_e(ent.w2, &mut seen_expr, &mut estack);
                    push_e(ent.w3, &mut seen_expr, &mut estack);
                }
                crate::expr::TAG_PROJ => {
                    push_c(ent.w1, &mut seen_const, &mut cstack);
                    push_e(ent.w3, &mut seen_expr, &mut estack);
                }
                crate::expr::TAG_NAT => push_c(env.wk.nat, &mut seen_const, &mut cstack),
                crate::expr::TAG_STR => {
                    let w = &env.wk;
                    for nm in [
                        w.nat,
                        w.string_ty,
                        w.string_mk,
                        w.string_of_list,
                        w.char_ty,
                        w.char_of_nat,
                        w.list_ty,
                        w.list_nil,
                        w.list_cons,
                    ] {
                        push_c(nm, &mut seen_const, &mut cstack);
                    }
                }
                _ => {}
            }
        }
    }

    let mut idx = 0usize;
    deferred.retain(|_| {
        let keep = keep_decl[idx];
        idx += 1;
        keep
    });
}

fn reorder_deferred(env: &mut Environment, deferred: &mut Vec<DeferredBody>, rec: &DepRecorder) {
    let m = deferred.len();
    if rec.broken || m < 2 || rec.unit_spans.len() != m || rec.edge_ends.len() != m + 1 {
        return;
    }
    let pin_ceil = env.pin_order_ceiling();
    let mut pin = rec.pin_unit as usize;
    for (u, &(_, hi)) in rec.unit_spans.iter().enumerate() {
        if hi <= pin_ceil {
            pin = pin.max(u + 1);
        }
    }
    if pin + 1 >= m {
        return;
    }
    for &(u, cname) in &rec.pending {
        let Some(info) = env.get(cname) else {
            return;
        };
        let owner = rec
            .unit_of_const
            .get(info.order_id as usize)
            .copied()
            .unwrap_or(u32::MAX);
        if owner != u && (u as usize) >= pin {
            return;
        }
    }
    let mut indeg = vec![0u32; m];
    let mut ustart = vec![0u32; m + 1];
    for (u, deg) in indeg.iter_mut().enumerate().take(m).skip(pin) {
        let (s, e) = (rec.edge_ends[u] as usize, rec.edge_ends[u + 1] as usize);
        for &d in &rec.edges[s..e] {
            let du = d as usize;
            if du >= u {
                return;
            }
            if du >= pin {
                *deg += 1;
                ustart[du + 1] += 1;
            }
        }
    }
    for u in 0..m {
        ustart[u + 1] += ustart[u];
    }
    let mut fill = ustart.clone();
    let mut users = vec![0u32; ustart[m] as usize];
    for u in pin..m {
        let (s, e) = (rec.edge_ends[u] as usize, rec.edge_ends[u + 1] as usize);
        for &d in &rec.edges[s..e] {
            let du = d as usize;
            if du >= pin {
                users[fill[du] as usize] = u as u32;
                fill[du] += 1;
            }
        }
    }
    let mut order: Vec<u32> = (0..pin as u32).collect();
    order.reserve(m - pin);
    let mut ready: Vec<u32> = (pin as u32..m as u32)
        .rev()
        .filter(|&u| indeg[u as usize] == 0)
        .collect();
    while let Some(u) = ready.pop() {
        order.push(u);
        let (s, e) = (ustart[u as usize] as usize, ustart[u as usize + 1] as usize);
        for &w in users[s..e].iter().rev() {
            indeg[w as usize] -= 1;
            if indeg[w as usize] == 0 {
                ready.push(w);
            }
        }
    }
    if order.len() != m {
        return;
    }
    let n_consts = env.len();
    let mut old_to_new = Vec::with_capacity(n_consts);
    old_to_new.extend(0..n_consts as u32);
    let base_const = rec.unit_spans[pin].0;
    if rec.unit_spans[pin..].windows(2).any(|w| w[0].1 != w[1].0)
        || rec.unit_spans[m - 1].1 as usize != n_consts
    {
        return;
    }
    let mut cur_oid = base_const;
    let mut old_defs: Vec<Option<DeferredBody>> = deferred.drain(..).map(Some).collect();
    for &u in &order {
        let ui = u as usize;
        let mut d = old_defs[ui].take().expect("unique unit");
        if ui >= pin {
            let (old_lo, old_hi) = rec.unit_spans[ui];
            let cnt = old_hi - old_lo;
            let new_lo = cur_oid;
            let new_hi = new_lo + cnt;
            for k in 0..cnt {
                old_to_new[(old_lo + k) as usize] = new_lo + k;
            }
            let self_inc = matches!(d.task, DeferredTask::Body { .. }) && d.order_ceiling > old_lo;
            d.order_ceiling = if self_inc { new_hi } else { new_lo };
            if let DeferredTask::Inductive(ind) = &mut d.task {
                ind.order_ceiling = new_lo;
            }
            cur_oid = new_hi;
        }
        deferred.push(d);
    }
    env.permute_constants(&old_to_new);
}

#[cfg(test)]
fn run_deferred_checks_from(
    env: &Environment,
    deferred: &[DeferredBody],
    workers: usize,
    profile: bool,
    top_k: usize,
) -> Result<ParallelRunStats, KernelError> {
    run_deferred_checks_opts(env, deferred, workers, profile, top_k, false)
}

fn run_deferred_checks_opts(
    env: &Environment,
    deferred: &[DeferredBody],
    workers: usize,
    profile: bool,
    top_k: usize,
    leak_workers: bool,
) -> Result<ParallelRunStats, KernelError> {
    if deferred.is_empty() {
        return Ok(ParallelRunStats {
            workers_used: workers,
            ..ParallelRunStats::default()
        });
    }
    let total_decls = deferred.len();
    let next_idx = AtomicUsize::new(0);
    let earliest_err_idx = AtomicUsize::new(usize::MAX);
    let first_err: Mutex<Option<(usize, KernelError)>> = Mutex::new(None);
    let per_worker_out: Mutex<Vec<(f64, TcCounters, Vec<RawDeclTiming>)>> = Mutex::new(Vec::new());

    std::thread::scope(|sc| -> Result<(), KernelError> {
        for _ in 0..workers.max(1) {
            let (ni, ei, fe, pw) = (&next_idx, &earliest_err_idx, &first_err, &per_worker_out);
            std::thread::Builder::new()
                .stack_size(16 * 1024 * 1024)
                .spawn_scoped(sc, move || {
                    let t_worker = Instant::now();
                    let mut worker = WorkerTcSession::new(env);
                    worker.set_extended_stack();
                    let mut ind_worker: Option<WorkerTcSession> = None;
                    let mut local_timings = Vec::new();
                    let record_err = |didx: usize, ke: KernelError| {
                        let mut guard = fe.lock().expect("error mutex poisoned");
                        match &*guard {
                            Some((prev_idx, _)) if *prev_idx <= didx => {}
                            _ => {
                                *guard = Some((didx, ke));
                                ei.store(didx, Ordering::Relaxed);
                            }
                        }
                    };
                    loop {
                        let cur = ni.load(Ordering::Relaxed);
                        if cur >= total_decls {
                            break;
                        }
                        let chunk = ((total_decls - cur) / (4 * workers)).max(1);
                        let start = ni.fetch_add(chunk, Ordering::Relaxed);
                        if start >= total_decls {
                            break;
                        }
                        let end = (start + chunk).min(total_decls);
                        if !profile {
                            let mut pos = start;
                            let mut failed = false;
                            while pos < end {
                                if matches!(deferred[pos].task, DeferredTask::Inductive(_)) {
                                    let d = &deferred[pos];
                                    let iw = ind_worker.get_or_insert_with(|| {
                                        let mut w = WorkerTcSession::new(env);
                                        w.set_extended_stack();
                                        w
                                    });
                                    if d.decl_index < ei.load(Ordering::Relaxed)
                                        && let Err(ke) = verify_one_deferred(iw, env, d)
                                    {
                                        record_err(d.decl_index, ke);
                                        failed = true;
                                        break;
                                    }
                                    pos += 1;
                                    continue;
                                }
                                let run_end = deferred[pos..end]
                                    .iter()
                                    .position(|d| matches!(d.task, DeferredTask::Inductive(_)))
                                    .map_or(end, |rel| pos + rel);
                                let c0 = deferred[pos].order_ceiling;
                                let blk = worker.with_tc(env, c0, None, true, |tc| {
                                    for (off, d) in deferred[pos..run_end].iter().enumerate() {
                                        if d.decl_index >= ei.load(Ordering::Relaxed) {
                                            continue;
                                        }
                                        if off > 0 {
                                            tc.prepare_for_decl(d.order_ceiling);
                                        }
                                        let r = match &d.task {
                                            DeferredTask::Body {
                                                ty,
                                                value,
                                                require_prop_ty,
                                            } => tc.check_decl_body(*ty, *value, *require_prop_ty),
                                            DeferredTask::Axiom { ty } => {
                                                tc.ensure_type_sort(*ty).map(|_| ())
                                            }
                                            DeferredTask::Done => Ok(()),
                                            DeferredTask::Inductive(_) => unreachable!(),
                                        };
                                        if let Err(e) = r {
                                            return Err((
                                                d.decl_index,
                                                KernelError::new(
                                                    Some(env.names.display(d.name)),
                                                    e.message,
                                                ),
                                            ));
                                        }
                                    }
                                    Ok(())
                                });
                                if let Err((didx, ke)) = blk {
                                    record_err(didx, ke);
                                    failed = true;
                                    break;
                                }
                                pos = run_end;
                            }
                            if failed {
                                break;
                            }
                            continue;
                        }
                        for (decl_idx, d) in deferred.iter().enumerate().take(end).skip(start) {
                            if d.decl_index >= ei.load(Ordering::Relaxed) {
                                continue;
                            }
                            let (c0, t0) = (worker.counters(), Instant::now());
                            let res = verify_one_deferred(&mut worker, env, d);
                            let (us, dc) = (
                                t0.elapsed().as_micros() as u64,
                                worker.counters().delta_from(&c0),
                            );
                            local_timings.push(RawDeclTiming {
                                decl_idx,
                                ns_id: decl_namespace(env, d.name),
                                elapsed_us: us,
                                steps: dc.total_reduction_steps(),
                                def_eqs: dc.def_eq_calls,
                                substs: dc.subst_materialized,
                            });
                            if let Err(ke) = res {
                                record_err(d.decl_index, ke);
                                break;
                            }
                        }
                    }
                    let elapsed_ms = t_worker.elapsed().as_secs_f64() * 1000.0;
                    let mut ctrs = worker.counters();
                    if let Some(ref iw) = ind_worker {
                        ctrs.merge(&iw.counters());
                    }
                    if leak_workers {
                        std::mem::forget((worker, ind_worker));
                    }
                    pw.lock().expect("stats mutex poisoned").push((
                        elapsed_ms,
                        ctrs,
                        local_timings,
                    ));
                })
                .map_err(|e| KernelError::new(None, format!("worker spawn failed: {e}")))?;
        }
        Ok(())
    })?;

    if let Some((_, ke)) = first_err.into_inner().expect("error mutex poisoned") {
        return Err(ke);
    }

    let collected = per_worker_out.into_inner().expect("stats mutex poisoned");
    let mut stats = ParallelRunStats {
        workers_used: workers.max(1),
        worker_min_ms: f64::MAX,
        worker_max_ms: 0.0,
        ..ParallelRunStats::default()
    };
    let mut all_timings = Vec::new();
    for (ms, ctrs, mut tms) in collected {
        stats.cpu_ms += ms;
        stats.worker_min_ms = stats.worker_min_ms.min(ms);
        stats.worker_max_ms = stats.worker_max_ms.max(ms);
        stats.counters.merge(&ctrs);
        if profile {
            all_timings.append(&mut tms);
        }
    }
    if stats.worker_min_ms == f64::MAX {
        stats.worker_min_ms = 0.0;
    }
    if profile {
        let (hs, ns) = finalize_profile_timings(env, deferred, all_timings, top_k);
        stats.hotspots = hs;
        stats.namespaces = ns;
    }
    Ok(stats)
}

fn resolved(
    c: &mut JsonCursor<'_, '_>,
    err: &mut Option<KernelError>,
    f: impl FnOnce(u64) -> Result<u32, KernelError>,
) -> flexser::Result<u32> {
    match f(c.read_u64()?) {
        Ok(v) => Ok(v),
        Err(e) => {
            *err = Some(e);
            Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
        }
    }
}

fn fail_ser<'de, 's>(
    c: &JsonCursor<'de, 's>,
    slot: &mut Option<KernelError>,
    err: KernelError,
) -> flexser::Result<()> {
    if slot.is_none() {
        *slot = Some(err);
    }
    Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
}

fn read_u64_pair(c: &mut JsonCursor<'_, '_>) -> flexser::Result<(u64, u64)> {
    let mut vals = Vec::with_capacity(2);
    c.read_array(|c2| {
        vals.push(c2.read_u64()?);
        Ok(())
    })?;
    if vals.len() != 2 {
        return Err(SerError::new(ErrorCode::InvalidSyntax, c.position()));
    }
    Ok((vals[0], vals[1]))
}

const SEC_RECORD_OFFSETS: u32 = 2;

/// Packs a verified `lean4export` NDJSON stream into an 8-byte aligned `.leanker`
/// columnar binary frame (`LNKR` v1) via `flexser::ColumnFrameWriter`.
pub fn pack_ndjson_to_leanker(ndjson: &[u8], opts: &CheckOptions) -> Result<Vec<u8>, KernelError> {
    let mut session = ImporterSession::new();
    let _ = session.ingest_ndjson(ndjson, opts)?;
    let workers = resolve_worker_count(opts.jobs);
    let chunks = split_ndjson_chunks(ndjson, workers * 4);

    let chunk_parts: Vec<(Vec<u8>, Vec<u32>)> = chunks
        .par_iter()
        .map(|&window| {
            let mut local_bytes = Vec::with_capacity(window.len());
            let mut local_lens = Vec::new();
            for raw_line in window.split(|&b| b == b'\n') {
                let line = raw_line.strip_suffix(b"\r").unwrap_or(raw_line);
                if line.is_empty() || line.iter().all(|b| matches!(b, b' ' | b'\t')) {
                    continue;
                }
                local_bytes.extend_from_slice(line);
                local_bytes.push(b'\n');
                local_lens.push((line.len() + 1) as u32);
            }
            (local_bytes, local_lens)
        })
        .collect();

    let total_bytes: usize = chunk_parts.iter().map(|(b, _)| b.len()).sum();
    let total_recs: usize = chunk_parts.iter().map(|(_, l)| l.len()).sum();
    let _ = u32::try_from(total_bytes)
        .map_err(|_| KernelError::new(None, "leanker frame exceeds 4 GiB section limit"))?;
    let mut payload = Vec::with_capacity(total_bytes);
    let mut offsets = Vec::with_capacity(total_recs + 1);
    for (b, lens) in chunk_parts {
        let base = payload.len() as u32;
        let mut cursor = base;
        for len in lens {
            offsets.push(cursor);
            cursor += len;
        }
        payload.extend_from_slice(&b);
    }
    offsets.push(payload.len() as u32);

    let mut writer = ColumnFrameWriter::new();
    writer.add_bytes_section(SEC_PAYLOAD, total_recs as u32, payload);
    writer.add_u32_column(SEC_RECORD_OFFSETS, &offsets);
    Ok(writer.finish(LEANKER_MAGIC, LEANKER_VERSION))
}

/// Verifies a raw `lean4export` NDJSON stream in a fresh kernel environment.
pub fn check_ndjson(ndjson: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    let est = (ndjson.len() / 56).clamp(64, 64_000_000);
    let mut session = ImporterSession::with_capacities(est, est * 2);
    session.ingest_ndjson_mode(ndjson, opts, true)
}

/// Streams and verifies a `lean4export` NDJSON [`std::io::BufRead`] line by line,
/// releasing export ID lookup tables before sealing and parallel proof verification.
#[inline]
pub fn check_ndjson_reader(
    reader: impl std::io::BufRead,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    check_ndjson_reader_sized(reader, 0, opts)
}

#[cfg(unix)]
impl ImporterSession {
    fn ingest_file_parallel(
        &mut self,
        file: &std::fs::File,
        file_len: usize,
        scanners: usize,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(u64, u64), KernelError> {
        use std::sync::Condvar;
        let t_start = Instant::now();
        self.env.exprs.set_bulk_import(true);
        let num_chunks = file_len.div_ceil(SCAN_CHUNK);
        let max_ahead = (scanners * 4).max(8);
        struct Pipe {
            slots: Vec<Option<ScannedChunk>>,
            free: Vec<ScannedChunk>,
            consumed: usize,
            closed: bool,
            err: Option<KernelError>,
        }
        let pipe = Mutex::new(Pipe {
            slots: (0..num_chunks).map(|_| None).collect(),
            free: Vec::with_capacity(max_ahead + scanners),
            consumed: 0,
            closed: false,
            err: None,
        });
        let (cv_ready, cv_space) = (Condvar::new(), Condvar::new());
        let next_idx = AtomicUsize::new(0);
        let mut scratch = Vec::with_capacity(256);

        std::thread::scope(|scope| {
            let (pipe_ref, ready_ref, space_ref, next_ref) =
                (&pipe, &cv_ready, &cv_space, &next_idx);
            for _ in 0..scanners {
                scope.spawn(move || {
                    loop {
                        let k = next_ref.fetch_add(1, Ordering::Relaxed);
                        if k >= num_chunks {
                            break;
                        }
                        let mut chunk = {
                            let mut g = pipe_ref.lock().unwrap();
                            while k >= g.consumed + max_ahead && !g.closed {
                                g = space_ref.wait(g).unwrap();
                            }
                            if g.closed {
                                break;
                            }
                            g.free
                                .pop()
                                .unwrap_or_else(|| ScannedChunk::with_byte_cap(SCAN_CHUNK))
                        };
                        match chunk.read_and_scan_at(file, file_len, k) {
                            Ok(()) => {
                                pipe_ref.lock().unwrap().slots[k] = Some(chunk);
                                ready_ref.notify_all();
                            }
                            Err(e) => {
                                let mut g = pipe_ref.lock().unwrap();
                                if g.err.is_none() {
                                    g.err = Some(e);
                                }
                                g.closed = true;
                                ready_ref.notify_all();
                                space_ref.notify_all();
                                break;
                            }
                        }
                    }
                });
            }
            let mut res = Ok(());
            for k in 0..num_chunks {
                let chunk = {
                    let mut g = pipe.lock().unwrap();
                    loop {
                        if let Some(err) = g.err.take() {
                            g.closed = true;
                            cv_space.notify_all();
                            res = Err(err);
                            break None;
                        }
                        if let Some(c) = g.slots[k].take() {
                            g.consumed = k + 1;
                            cv_space.notify_all();
                            break Some(c);
                        }
                        g = cv_ready.wait(g).unwrap();
                    }
                };
                let Some(chunk) = chunk else { break };
                if let Err(e) = self.apply_chunk(&chunk, deferred, &mut scratch) {
                    let mut g = pipe.lock().unwrap();
                    g.closed = true;
                    cv_space.notify_all();
                    res = Err(e);
                    break;
                }
                if res.is_err() {
                    break;
                }
                pipe.lock().unwrap().free.push(chunk);
            }
            res
        })?;
        Ok((0, t_start.elapsed().as_nanos() as u64))
    }
}

/// Verifies a `lean4export` NDJSON [`std::fs::File`] using parallel positioned chunk reads on Unix.
pub fn check_ndjson_file(
    file: std::fs::File,
    file_len: u64,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    #[cfg(unix)]
    if file_len >= (2 * SCAN_CHUNK) as u64 {
        let workers = resolve_worker_count(opts.jobs).min(6);
        if workers > 1 {
            let t_total = Instant::now();
            let unique_cap = ((file_len / 50) as usize).clamp(4096, 64_000_000);
            let export_id_cap = ((file_len / 40) as usize).clamp(4096, 96_000_000);
            let mut session = ImporterSession::with_capacities(unique_cap, export_id_cap);
            session.track_profile = opts.profile;
            let mut deferred = Vec::new();
            let scanners = (workers - 1).clamp(1, 3);
            let (io_ns, ingest_ns) =
                session.ingest_file_parallel(&file, file_len as usize, scanners, &mut deferred)?;
            session.prepare_and_clear(&mut deferred, opts);
            let sub_ns = session.wf_ns.saturating_add(session.ind_serial_ns);
            let res = session.finish_checks_timed(
                &deferred,
                opts,
                io_ns,
                ingest_ns.saturating_sub(sub_ns),
                t_total,
            );
            if opts.exit_after_check {
                std::mem::forget((session, deferred));
            }
            return res;
        }
    }
    let reader = std::io::BufReader::with_capacity(
        (file_len as usize + 64).clamp(8192, 4 * 1024 * 1024),
        file,
    );
    check_ndjson_reader_sized(reader, file_len, opts)
}

/// Streams and verifies a `lean4export` NDJSON stream with an optional byte-size hint
/// to pre-size expression tables in a single allocation without doubling fragmentation.
pub fn check_ndjson_reader_sized(
    mut reader: impl std::io::BufRead,
    file_bytes_hint: u64,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    let t_total = Instant::now();
    let (unique_cap, export_id_cap) = if file_bytes_hint >= 64 * 1024 * 1024 {
        (
            ((file_bytes_hint / 50) as usize).min(64_000_000),
            ((file_bytes_hint / 40) as usize).min(96_000_000),
        )
    } else {
        (4096, 4096)
    };
    let mut session = ImporterSession::with_capacities(unique_cap, export_id_cap);
    session.track_profile = opts.profile;
    let mut deferred: Vec<DeferredBody> = Vec::new();
    let (io_ns, ingest_loop_ns) =
        session.ingest_stream(&mut reader, file_bytes_hint, opts, &mut deferred)?;
    session.prepare_and_clear(&mut deferred, opts);
    let sub_ns = session.wf_ns.saturating_add(session.ind_serial_ns);
    let parse_ns = ingest_loop_ns.saturating_sub(sub_ns);
    session.finish_checks_timed(&deferred, opts, io_ns, parse_ns, t_total)
}

/// Verifies a zero-copy `.leanker` binary columnar frame (`LNKR` v1).
fn frame_payload(frame: &[u8]) -> Result<&[u8], KernelError> {
    let reader = ColumnFrameReader::open(frame, LEANKER_MAGIC)
        .map_err(|e| KernelError::new(None, format!("invalid .leanker columnar frame: {e}")))?;
    if reader.version() != LEANKER_VERSION {
        return Err(KernelError::new(
            None,
            format!("unsupported .leanker version {}", reader.version()),
        ));
    }
    let payload = reader
        .section_by_tag(SEC_PAYLOAD)
        .map_err(|e| KernelError::new(None, format!("missing .leanker payload section: {e}")))?;
    let offsets = reader
        .section_by_tag(SEC_RECORD_OFFSETS)
        .map_err(|e| KernelError::new(None, format!("missing .leanker offsets section: {e}")))?;
    let count = payload.count as usize;
    let entries = offsets.count as usize;
    if reader.section_count() != 2
        || entries.checked_mul(4) != Some(offsets.bytes.len())
        || !matches!(entries.checked_sub(count), Some(0 | 1))
        || payload.bytes.len() > u32::MAX as usize
    {
        return Err(KernelError::new(None, "invalid .leanker record directory"));
    }
    let mut lines = payload.bytes.split_inclusive(|&byte| byte == b'\n');
    let mut start = 0u32;
    for index in 0..count {
        if offsets.read_u32(index) != Ok(start) {
            return Err(KernelError::new(None, "invalid .leanker record offset"));
        }
        let line = lines
            .next()
            .ok_or_else(|| KernelError::new(None, "missing .leanker record"))?;
        start += line.len() as u32;
    }
    if start as usize != payload.bytes.len()
        || (entries > count && offsets.read_u32(count) != Ok(start))
    {
        return Err(KernelError::new(
            None,
            "incomplete .leanker record directory",
        ));
    }
    Ok(payload.bytes)
}

fn export_records(bytes: &[u8]) -> Result<&[u8], KernelError> {
    if bytes.starts_with(&LEANKER_MAGIC) {
        frame_payload(bytes)
    } else {
        Ok(bytes)
    }
}

pub(crate) fn load_bytes(
    bytes: &[u8],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    if flexser::is_olean_bytes(bytes) {
        return crate::olean::load_olean_bytes(bytes, opts, syntax);
    }
    let records = export_records(bytes)?;
    let est = (records.len() / 56).clamp(64, 64_000_000);
    let mut session = ImporterSession::start(syntax, est, est * 2);
    if syntax.is_some() {
        session.env.exprs.set_bulk_import(false);
    }
    let report = session.ingest_ndjson_mode(records, opts, syntax.is_none())?;
    session.env.ensure_expr_intern_ready();
    Ok(VerifiedExport {
        env: session.env,
        report,
    })
}

/// Verifies an 8-byte aligned `.leanker` columnar binary frame (`LNKR` v1).
pub fn check_leanker_frame(frame: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    check_ndjson(frame_payload(frame)?, opts)
}

/// Auto-detects `.leanker` binary frames (`LNKR` magic), Lean 4 `.olean` images,
/// and `lean4export` NDJSON streams.
pub fn check_bytes_auto(bytes: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    if bytes.starts_with(&LEANKER_MAGIC) {
        check_leanker_frame(bytes, opts)
    } else if flexser::is_olean_bytes(bytes) {
        crate::olean::check_olean_bytes(bytes, opts)
    } else {
        check_ndjson(bytes, opts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_scanner_matches_cursor_and_falls_back() {
        let records: &[&[u8]] = &[
            br#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
            r#"{"str":{"pre":1,"str":"名"},"in":2}"#.as_bytes(),
            br#"{"in":3,"num":{"i":18446744073709551615,"pre":2}}"#,
            br#"{"il":1,"param":1}"#,
            br#"{"succ":1,"il":2}"#,
            br#"{"il":3,"max":[1,2]}"#,
            br#"{"imax":[1,2],"il":4}"#,
            br#"{"ie":0,"sort":2}"#,
            br#"{"bvar":0,"ie":1}"#,
            br#"{"const":{"name":2,"us":[1,2]},"ie":2}"#,
            br#"{"app":{"arg":1,"fn":2},"ie":3}"#,
            br#"{"ie":4,"lam":{"binderInfo":"implicit","body":1,"name":1,"type":0}}"#,
            br#"{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0},"ie":5}"#,
            br#"{"ie":6,"letE":{"body":1,"name":1,"nondep":false,"type":0,"value":2}}"#,
            br#"{"ie":7,"proj":{"idx":0,"struct":3,"typeName":2}}"#,
            br#"{"ie":8,"natVal":"18446744073709551615"}"#,
            br#"{"strVal":"plain","ie":9}"#,
        ];
        let mut fast = ImporterSession::new();
        let mut slow = ImporterSession::new();
        let mut scratch = Vec::new();
        for &record in records {
            let mut words = Vec::new();
            let scanned = scan_line(record, 0, &mut words).unwrap();
            fast.apply_scanned(scanned, record, &words, &mut Vec::new(), &mut scratch)
                .unwrap();
            for_each_ndjson_line(record, &mut scratch, |_, c| {
                slow.ingest_record(c, &mut Vec::new()).unwrap();
                Ok(())
            })
            .unwrap();
        }
        assert_eq!(
            (fast.name_map.identity_len, &fast.name_map.dense),
            (slow.name_map.identity_len, &slow.name_map.dense)
        );
        assert_eq!(
            (fast.level_map.identity_len, &fast.level_map.dense),
            (slow.level_map.identity_len, &slow.level_map.dense)
        );
        assert_eq!(
            (fast.expr_map.identity_len, &fast.expr_map.dense),
            (slow.expr_map.identity_len, &slow.expr_map.dense)
        );
        for &record in records {
            for end in 0..record.len() {
                assert!(scan_line(&record[..end], 0, &mut Vec::new()).is_none());
            }
            let mut trailing = record.to_vec();
            trailing.push(b' ');
            assert!(scan_line(&trailing, 0, &mut Vec::new()).is_none());
        }
        for record in [
            br#"{"ie":1,"bvar":01}"#.as_slice(),
            br#"{"ie":1,"natVal":"18446744073709551616"}"#,
            br#"{"ie":1,"strVal":"a\nb"}"#,
            br#"{"in":1,"str":{"str":"u","pre":0}}"#,
            br#"{"il":1,"bvar":0}"#,
            b"{\"ie\":1,\"strVal\":\"\xff\"}",
            b"{\"ie\":1,\"strVal\":\"\x01\"}",
        ] {
            assert!(scan_line(record, 0, &mut Vec::new()).is_none());
        }
    }

    #[test]
    fn arena_corpus_scanner_and_ordered_pipeline() {
        let Ok(root) = std::env::var("LEANKER_ARENA_TESTS") else {
            return;
        };
        let mut count = 0;
        for (directory, valid) in [("good", true), ("bad", false)] {
            let mut paths: Vec<_> = std::fs::read_dir(std::path::Path::new(&root).join(directory))
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .collect();
            paths.sort();
            for path in paths {
                if !path.is_file()
                    || path.metadata().unwrap().len() >= 20_000_000
                    || matches!(
                        path.file_name().unwrap().to_str(),
                        Some("init.ndjson" | "challenge.ndjson")
                    )
                {
                    continue;
                }
                let data = std::fs::read(&path).unwrap();
                let opts = CheckOptions {
                    jobs: 2,
                    ..CheckOptions::default()
                };
                let checked = check_ndjson(&data, &opts);
                assert_eq!(checked.is_ok(), valid, "{}: {checked:?}", path.display());
                let streamed = check_ndjson_reader_sized(
                    std::io::Cursor::new(&data),
                    data.len() as u64,
                    &opts,
                );
                assert_eq!(streamed.is_ok(), valid, "{}: {streamed:?}", path.display());
                count += 1;
            }
        }
        assert!(count > 0);
        eprintln!(
            "verified {count} small/medium arena files through buffer and reader entry points"
        );
        let mut data = br#"{"ie":0,"sort":0}"#.to_vec();
        data.push(b'\n');
        while data.len() < 2 * SCAN_CHUNK {
            data.extend_from_slice(b" \n");
        }
        let opts = CheckOptions {
            jobs: 6,
            ..CheckOptions::default()
        };
        assert!(check_ndjson(&data, &opts).is_ok());
        data.extend_from_slice(br#"{"ie":0,"sort":0}"#);
        let error = check_ndjson(&data, &opts).unwrap_err();
        assert_eq!(error.message, "duplicate export expr id 0");
        let chunk = ScannedChunk::scan(vec![b'\n'; SCAN_CHUNK]);
        assert!(
            chunk.bytes.capacity()
                + chunk.lines.capacity() * std::mem::size_of::<ScannedLine>()
                + chunk.words.capacity() * 4
                < 8 * 1024 * 1024
        );
    }

    #[test]
    fn ndjson_weights_and_scratch_survive_record_boundaries() {
        let data = br#"{"in":1,"str":{"pre":0,"str":"u"}}
{"il":1,"param":1}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"in":2,"str":{"pre":0,"str":"A"}}
{"axiom":{"name":2,"levelParams":[1],"type":1}}
{"in":3,"str":{"pre":0,"str":"P"}}
{"axiom":{"name":3,"levelParams":[],"type":0}}
{"in":4,"str":{"pre":0,"str":"id"}}
{"in":5,"str":{"pre":0,"str":"x"}}
{"il":2,"succ":0}
{"ie":2,"sort":2}
{"ie":3,"bvar":0}
{"ie":4,"forallE":{"name":5,"binderInfo":"default","type":2,"body":2}}
{"ie":5,"lam":{"name":5,"binderInfo":"default","type":2,"body":3}}
{"def":{"name":4,"levelParams":[],"type":4,"value":5,"all":[4],"safety":"safe","hints":"abbrev"}}
{"ie":6,"const":{"name":2,"us":[0]}}
{"ie":7,"const":{"name":3,"us":[]}}
{"in":6,"str":{"pre":0,"str":"p"}}
{"axiom":{"name":6,"levelParams":[],"type":7}}
{"ie":8,"const":{"name":6,"us":[]}}
{"in":7,"str":{"pre":0,"str":"t"}}
{"thm":{"name":7,"levelParams":[],"type":7,"value":8,"all":[7]}}
{"in":8,"str":{"pre":0,"str":"o"}}
{"opaque":{"name":8,"levelParams":[],"type":7,"value":8,"all":[],"isUnsafe":false}}
"#;
        let mut s = ImporterSession::new();
        let mut deferred = Vec::new();
        let mut scratch = Vec::new();
        for_each_ndjson_line(data, &mut scratch, |_, c| {
            s.ingest_record(c, &mut deferred).unwrap();
            Ok(())
        })
        .unwrap();
        assert_eq!(deferred.len(), 6);
        assert!(s.scratch_levels.is_empty());
        assert!(s.scratch_levels.capacity() >= 1);
        assert!(s.scratch_lparams.is_empty());
        assert!(s.scratch_lparams.capacity() >= 1);
        assert!(s.scratch_names.is_empty());
        assert!(s.scratch_names.capacity() >= 1);
        s.env.seal_shared();
        run_deferred_serial(&s.env, &deferred, false, 0).unwrap();
    }

    #[test]
    fn parallel_errors_follow_declaration_order_across_tiers() {
        let mut env = Environment::new();
        let zero = env.exprs.mk_sort(&env.levels, LevelArena::ZERO);
        let succ = env.levels.mk_succ(LevelArena::ZERO);
        let one = env.exprs.mk_sort(&env.levels, succ);
        let ns = env.names.mk_str(0, "Errors");
        let deferred: Vec<_> = (0..420)
            .map(|i| DeferredBody {
                decl_index: i,
                order_ceiling: 0,
                name: env.names.mk_num(ns, i as u64),
                task: DeferredTask::Body {
                    ty: one,
                    value: if i == 7 || i == 419 { one } else { zero },
                    require_prop_ty: false,
                },
            })
            .collect();
        env.seal_shared();
        let serial = run_deferred_serial(&env, &deferred, false, 0)
            .err()
            .unwrap();
        assert_eq!(serial.decl.as_deref(), Some("Errors.7"));
        for workers in [2, 3] {
            for profile in [false, true] {
                let parallel = run_deferred_checks_from(&env, &deferred, workers, profile, 3)
                    .err()
                    .unwrap();
                assert_eq!(parallel.decl, serial.decl);
                assert_eq!(parallel.message, serial.message);
            }
        }
    }
}
