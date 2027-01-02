// SPDX-License-Identifier: BSD-2-Clause

//! Owns compacted-region framing and declaration layouts. Every pointer is region-local.

use super::{CheckedModule, OleanEmitOptions, kerr};
use crate::syntax::NatLit;
use crate::syntax::theory::{DeclKind, QuotKind, Reducibility, Safety};
use crate::{ConstantInfo, ExprId, KernelError, LevelId, NameId};
use stria::FlatMap;

const HEADER_LEN: usize = 96;
pub(super) const NIL: u64 = 1;
pub(super) type Result<T> = std::result::Result<T, KernelError>;

#[derive(Clone, Copy)]
pub(super) struct Node {
    pub(super) ptr: u64,
    pub(super) data: u64,
}

pub(super) struct Region<'a> {
    pub(super) module: &'a CheckedModule,
    base: u64,
    bytes: Vec<u8>,
    strings: FlatMap<&'a str, u64>,
    nats: FlatMap<&'a [u64], u64>,
    lists: FlatMap<(u64, u64), u64>,
    pub(super) name_parts: FlatMap<(u8, u64, u64), Node>,
    pub(super) names: FlatMap<NameId, Node>,
    pub(super) elimination: Option<(NameId, Node)>,
    pub(super) levels: FlatMap<LevelId, Node>,
    pub(super) exprs: FlatMap<ExprId, Node>,
}

pub(super) const fn boxed(n: u32) -> u64 {
    ((n as u64) << 1) | 1
}

pub(super) fn encode(module: &CheckedModule, opts: &OleanEmitOptions) -> Result<Vec<u8>> {
    let version = opts.lean_version.as_bytes();
    let rev = opts.githash.as_bytes();
    if version.is_empty()
        || version.len() > 33
        || !version.iter().all(u8::is_ascii_graphic)
        || rev.len() != 40
        || !rev.iter().all(u8::is_ascii_hexdigit)
        || opts.base_addr & 7 != 0
    {
        return Err(kerr("unsupported_format: invalid .olean v2 header options"));
    }
    let mut region = Region {
        module,
        base: opts.base_addr,
        bytes: vec![0; HEADER_LEN],
        strings: FlatMap::new(),
        nats: FlatMap::new(),
        lists: FlatMap::new(),
        name_parts: FlatMap::new(),
        names: FlatMap::new(),
        elimination: None,
        levels: FlatMap::new(),
        exprs: FlatMap::new(),
    };
    let root = region.module_data(opts.is_module)?;
    let bytes = &mut region.bytes;
    bytes[..7].copy_from_slice(b"olean\x02\x01");
    bytes[7..7 + version.len()].copy_from_slice(version);
    bytes[40..80].copy_from_slice(rev);
    bytes[80..88].copy_from_slice(&opts.base_addr.to_le_bytes());
    bytes[88..96].copy_from_slice(&root.to_le_bytes());
    Ok(region.bytes)
}

impl<'a> Region<'a> {
    fn object(&mut self, tag: u8, other: u8, size: usize, big: bool) -> Result<u64> {
        let off = self.bytes.len();
        let end = off
            .checked_add(size.next_multiple_of(8))
            .filter(|n| u32::try_from(*n).is_ok())
            .ok_or_else(|| kerr("unsupported_format: .olean region exceeds 32-bit offset limit"))?;
        self.base
            .checked_add(end as u64)
            .ok_or_else(|| kerr("unsupported_format: .olean region address overflow"))?;
        let cs = if big {
            1
        } else {
            u16::try_from(end - off)
                .map_err(|_| kerr("unsupported_format: oversized compacted Lean object"))?
        };
        self.bytes.resize(end, 0);
        self.bytes[off + 4..off + 6].copy_from_slice(&cs.to_le_bytes());
        self.bytes[off + 6] = other;
        self.bytes[off + 7] = tag;
        Ok(self.base + off as u64)
    }

    fn words(&mut self, start: usize, words: &[u64]) {
        for (slot, word) in self.bytes[start..start + words.len() * 8]
            .as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip(words)
        {
            slot.copy_from_slice(&word.to_le_bytes());
        }
    }

    pub(super) fn ctor(&mut self, tag: u8, fields: &[u64], scalar: &[u8]) -> Result<u64> {
        let off = self.bytes.len();
        let start = off + 8 + fields.len() * 8;
        let ptr = self.object(tag, fields.len() as u8, start - off + scalar.len(), false)?;
        self.words(off + 8, fields);
        self.bytes[start..start + scalar.len()].copy_from_slice(scalar);
        Ok(ptr)
    }

    fn array(&mut self, elts: &[u64]) -> Result<u64> {
        let off = self.bytes.len();
        let ptr = self.object(246, 0, 24 + elts.len() * 8, true)?;
        let len = elts.len() as u64;
        self.words(off + 8, &[len, len]);
        self.words(off + 24, elts);
        Ok(ptr)
    }

    pub(super) fn string(&mut self, s: &'a str) -> Result<u64> {
        if let Some(&ptr) = self.strings.get(&s) {
            return Ok(ptr);
        }
        let ptr = self.write_string(s)?;
        self.strings.insert(s, ptr);
        Ok(ptr)
    }

    pub(super) fn write_string(&mut self, s: &str) -> Result<u64> {
        let off = self.bytes.len();
        let len = s.len() + 1;
        let ptr = self.object(249, 0, 32 + len, true)?;
        self.words(off + 8, &[len as u64, len as u64, s.chars().count() as u64]);
        self.bytes[off + 32..off + 32 + s.len()].copy_from_slice(s.as_bytes());
        Ok(ptr)
    }

    pub(super) fn nat64(&mut self, n: u64) -> Result<u64> {
        if n < (1 << 63) {
            Ok((n << 1) | 1)
        } else {
            self.mpz(&[n])
        }
    }

    pub(super) fn nat(&mut self, n: &'a NatLit) -> Result<u64> {
        match n {
            NatLit::Small(n) => self.nat64(*n),
            NatLit::Big(limbs) => {
                if limbs.len() < 2 || limbs.last() == Some(&0) {
                    return Err(kerr(
                        "unsupported_format: noncanonical bignum in .olean export",
                    ));
                }
                if let Some(&ptr) = self.nats.get(&limbs.as_ref()) {
                    return Ok(ptr);
                }
                let ptr = self.mpz(limbs)?;
                self.nats.insert(limbs, ptr);
                Ok(ptr)
            }
        }
    }

    fn mpz(&mut self, limbs: &[u64]) -> Result<u64> {
        let off = self.bytes.len();
        let ptr = self.object(250, 0, 24 + limbs.len() * 8, false)?;
        let n = limbs.len() as i32;
        self.bytes[off + 8..off + 12].copy_from_slice(&n.to_le_bytes());
        self.bytes[off + 12..off + 16].copy_from_slice(&n.to_le_bytes());
        self.words(off + 16, &[ptr + 24]);
        self.words(off + 24, limbs);
        Ok(ptr)
    }

    pub(super) fn list(&mut self, elts: &[u64]) -> Result<u64> {
        let mut tail = NIL;
        for &head in elts.iter().rev() {
            tail = if let Some(&ptr) = self.lists.get(&(head, tail)) {
                ptr
            } else {
                let ptr = self.ctor(1, &[head, tail], &[])?;
                self.lists.insert((head, tail), ptr);
                ptr
            };
        }
        Ok(tail)
    }

    fn name_list(&mut self, names: &[NameId]) -> Result<u64> {
        let elts = names
            .iter()
            .map(|&id| Ok(self.name(id)?.ptr))
            .collect::<Result<Vec<_>>>()?;
        self.list(&elts)
    }

    fn module_data(&mut self, is_module: bool) -> Result<u64> {
        let mut imports = Vec::new();
        for &name in self.module.imports() {
            let pre = self.name(name)?;
            // Lean 4.35 Import: importAll=false, isExported=true, isMeta=false.
            imports.push(self.ctor(0, &[pre.ptr], &[0, 1, 0])?);
        }
        let nested = self.nested_counts()?;
        let mut names = Vec::new();
        let mut constants = Vec::new();
        for info in self.module.declarations() {
            let name = self.name(info.name)?.ptr;
            names.push(name);
            if let Some(rename) = self.elimination_name(info)? {
                // Only levels and expressions depend on this recursor's substitution.
                // Never reuse entries computed for another binder with the same ID.
                let levels = std::mem::take(&mut self.levels);
                let exprs = std::mem::take(&mut self.exprs);
                self.elimination = Some(rename);
                constants.push(self.constant(info, name, &nested)?);
                self.elimination = None;
                self.levels = levels;
                self.exprs = exprs;
            } else {
                constants.push(self.constant(info, name, &nested)?);
            }
        }
        let imports = self.array(&imports)?;
        let names = self.array(&names)?;
        let constants = self.array(&constants)?;
        let empty = self.array(&[])?;
        self.ctor(
            0,
            &[imports, names, constants, empty, empty],
            &[u8::from(is_module)],
        )
    }

    fn nested_counts(&self) -> Result<FlatMap<NameId, u32>> {
        let mut counts = FlatMap::new();
        for decl in self.module.declarations() {
            if let DeclKind::Recursor {
                all, num_motives, ..
            } = &decl.kind
            {
                // Canonical recursors have one motive per original type and per nested auxiliary.
                let leader = *all
                    .first()
                    .ok_or_else(|| kerr("unsupported_format: missing recursor family"))?;
                let nested = num_motives.checked_sub(all.len() as u32).ok_or_else(|| {
                    kerr("unsupported_format: inconsistent recursor motive count")
                })?;
                if counts
                    .insert(leader, nested)
                    .is_some_and(|prev| prev != nested)
                {
                    return Err(kerr(
                        "unsupported_format: inconsistent mutual recursor motive counts",
                    ));
                }
            }
        }
        Ok(counts)
    }

    fn constant(
        &mut self,
        info: &ConstantInfo,
        name: u64,
        nested: &FlatMap<NameId, u32>,
    ) -> Result<u64> {
        if info.safety == Safety::Partial && !matches!(info.kind, DeclKind::Def { .. }) {
            return Err(kerr(
                "unsupported_format: only Lean definitions can encode partial safety",
            ));
        }
        let params = if let Some((_, replacement)) = self.elimination {
            let mut names = vec![replacement.ptr];
            for &p in &info.level_params[1..] {
                names.push(self.name(p)?.ptr);
            }
            self.list(&names)?
        } else {
            self.name_list(&info.level_params)?
        };
        let ty = self.closed_expr(info.ty)?;
        let header = self.ctor(0, &[name, params, ty], &[])?;
        let u = u8::from(info.safety == Safety::Unsafe);
        let (tag, val) = match &info.kind {
            DeclKind::Axiom => (0, self.ctor(0, &[header], &[u])?),
            DeclKind::Def { reducibility, .. } => {
                let body = self.closed_expr(self.module.body(info)?)?;
                let hint = match reducibility {
                    Reducibility::Opaque => NIL,
                    Reducibility::Abbrev => boxed(1),
                    Reducibility::Regular(h) => self.ctor(2, &[], &h.to_le_bytes())?,
                };
                let all = self.list(&[name])?;
                let safety = match info.safety {
                    Safety::Unsafe => 0,
                    Safety::Safe => 1,
                    Safety::Partial => 2,
                };
                (1, self.ctor(0, &[header, body, hint, all], &[safety])?)
            }
            DeclKind::Theorem | DeclKind::Opaque => {
                let body = self.closed_expr(self.module.body(info)?)?;
                let all = self.list(&[name])?;
                let fields = [header, body, all];
                if matches!(info.kind, DeclKind::Theorem) {
                    (2, self.ctor(0, &fields, &[])?)
                } else {
                    (3, self.ctor(0, &fields, &[u])?)
                }
            }
            DeclKind::Quot(kind) => {
                // Quot depends on equality even when its signature omits it.
                let env = self.module.environment();
                if let Some(eq) = crate::syntax::lookup_policy_name(&env.names, "Eq") {
                    self.module.check_reference(eq)?;
                }
                let k = match kind {
                    QuotKind::Type => 0,
                    QuotKind::Mk => 1,
                    QuotKind::Lift => 2,
                    QuotKind::Ind => 3,
                };
                (4, self.ctor(0, &[header], &[k])?)
            }
            DeclKind::Inductive {
                num_params,
                num_indices,
                ctors,
                all,
                is_rec,
                is_reflexive,
            } => {
                let num_nested = all
                    .first()
                    .and_then(|id| nested.get(id))
                    .copied()
                    .unwrap_or_default();
                let all = self.name_list(all)?;
                let ctors = self.name_list(ctors)?;
                let fields = [
                    header,
                    boxed(*num_params),
                    boxed(*num_indices),
                    all,
                    ctors,
                    boxed(num_nested),
                ];
                (
                    5,
                    self.ctor(0, &fields, &[u8::from(*is_rec), u, u8::from(*is_reflexive)])?,
                )
            }
            DeclKind::Constructor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                let induct = self.name(*induct)?.ptr;
                let fields = [
                    header,
                    induct,
                    boxed(*cidx),
                    boxed(*num_params),
                    boxed(*num_fields),
                ];
                (6, self.ctor(0, &fields, &[u])?)
            }
            DeclKind::Recursor {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
            } => {
                let all = self.name_list(all)?;
                let mut encoded = Vec::with_capacity(rules.len());
                for rule in rules {
                    let ctor = self.name(rule.ctor)?.ptr;
                    let rhs = self.closed_expr(rule.rhs)?;
                    encoded.push(self.ctor(0, &[ctor, boxed(rule.nfields), rhs], &[])?);
                }
                let rules = self.list(&encoded)?;
                let fields = [
                    header,
                    all,
                    boxed(*num_params),
                    boxed(*num_indices),
                    boxed(*num_motives),
                    boxed(*num_minors),
                    rules,
                ];
                (7, self.ctor(0, &fields, &[u8::from(*k), u])?)
            }
        };
        self.ctor(tag, &[val], &[])
    }
}
