// SPDX-License-Identifier: BSD-2-Clause

//! Lean 4.35 kernel syntax layouts and computed fields. The packed fields must agree
//! with Lean's constructors: native equality and substitution use them as fast paths.

use super::emit_wire::{NIL, Node, Region, Result, boxed};
use super::kerr;
use crate::syntax::expr::ExprKind;
use crate::syntax::{ANON_NAME, LEVEL_ZERO, LevelView, NameView, level_view, name_view};
use crate::{ExprId, LevelId, NameId};

const ANON: Node = Node {
    ptr: NIL,
    data: 1723,
};
const ZERO: Node = Node {
    ptr: NIL,
    data: 2221,
};
const M: u64 = 0xc6a4_a793_5bd1_e995;

// Lean runtime/hash.h and String.hash (MurmurHash64A, seed 11).
fn mix(a: u64, b: u64) -> u64 {
    let b = b.wrapping_mul(M);
    (a ^ b ^ (b >> 47) ^ M).wrapping_mul(M)
}

fn string_hash(s: &str) -> u64 {
    let mut h = 11 ^ (s.len() as u64).wrapping_mul(M);
    let (chunks, rest) = s.as_bytes().as_chunks::<8>();
    for &chunk in chunks {
        let k = u64::from_le_bytes(chunk).wrapping_mul(M);
        h = (h ^ (k ^ (k >> 47)).wrapping_mul(M)).wrapping_mul(M);
    }
    if !rest.is_empty() {
        let mut bytes = [0; 8];
        bytes[..rest.len()].copy_from_slice(rest);
        h = (h ^ u64::from_le_bytes(bytes)).wrapping_mul(M);
    }
    h = (h ^ (h >> 47)).wrapping_mul(M);
    h ^ (h >> 47)
}

fn hash(data: u64) -> u64 {
    data & u64::from(u32::MAX)
}

const LEVEL_PARAM: u64 = 1 << 33;
const EXPR_PARAM: u64 = 1 << 43;

fn depth(data: u64) -> u64 {
    (data >> 32) & 255
}

fn expr_data(h: u64, depth: u64, child_flags: u64, range: u64) -> u64 {
    hash(h) | (depth.min(255) << 32) | (child_flags & EXPR_PARAM) | (range << 44)
}

fn range(data: u64) -> u64 {
    data >> 44
}

fn level_flags(data: u64) -> u64 {
    if data & LEVEL_PARAM != 0 {
        EXPR_PARAM
    } else {
        0
    }
}

impl<'a> Region<'a> {
    fn name_part(&mut self, tag: u8, pre: Node, part: u64, part_hash: u64) -> Result<Node> {
        let key = (tag, pre.ptr, part);
        if let Some(&node) = self.name_parts.get(&key) {
            return Ok(node);
        }
        let data = mix(pre.data, part_hash);
        let ptr = self.ctor(tag, &[pre.ptr, part], &data.to_le_bytes())?;
        let node = Node { ptr, data };
        self.name_parts.insert(key, node);
        Ok(node)
    }

    fn name_str(&mut self, pre: Node, s: &'a str) -> Result<Node> {
        let part = self.string(s)?;
        self.name_part(1, pre, part, string_hash(s))
    }

    pub(super) fn name(&mut self, id: NameId) -> Result<Node> {
        let names = &self.module.environment().names;
        if id as usize >= names.len() {
            return Err(kerr("unsupported_format: invalid .olean name handle"));
        }
        let mut todo = Vec::new();
        let mut cur = id;
        let mut node = loop {
            if cur == ANON_NAME {
                break ANON;
            }
            if let Some(&done) = self.names.get(&cur) {
                break done;
            }
            let view = name_view(names, cur);
            let pre = match view {
                NameView::Str(pre, _) | NameView::Num(pre, _) => pre,
                NameView::Anon => {
                    return Err(kerr("unsupported_format: invalid .olean name handle"));
                }
            };
            todo.push((cur, view));
            cur = pre;
        };
        while let Some((id, part)) = todo.pop() {
            node = match part {
                NameView::Str(_, s) => self.name_str(node, s)?,
                NameView::Num(_, n) => {
                    let ptr = self.nat64(n)?;
                    self.name_part(2, node, ptr, n)?
                }
                NameView::Anon => unreachable!(),
            };
            self.names.insert(id, node);
        }
        Ok(node)
    }

    // Lean 4.35 inductive.cpp chooses the first unused u, u_1, ... .
    // A Prop-only recursor may have no elimination parameter at all.
    pub(super) fn elimination_name(
        &mut self,
        info: &crate::ConstantInfo,
    ) -> Result<Option<(NameId, Node)>> {
        let crate::DeclKind::Recursor { all, .. } = &info.kind else {
            return Ok(None);
        };
        let env = self.module.environment();
        let family = all
            .first()
            .and_then(|&n| env.get(n))
            .ok_or_else(|| kerr("engine_internal: missing recursor family"))?;
        if info.level_params.len() == family.level_params.len() {
            return Ok(None);
        }
        let elim = info.level_params[0];
        if !matches!(name_view(&env.names, elim), NameView::Str(ANON_NAME, s) if s.trim_end_matches('_') == "_rec_u")
        {
            return Ok(None);
        }
        let mut fresh = "u".to_owned();
        let mut i = 0;
        while crate::syntax::lookup_name_str(&env.names, ANON_NAME, &fresh)
            .is_some_and(|id| family.level_params.contains(&id))
        {
            i += 1;
            fresh = format!("u_{i}");
        }
        let part = self.write_string(&fresh)?;
        let node = self.name_part(1, ANON, part, string_hash(&fresh))?;
        Ok(Some((elim, node)))
    }

    fn level_node(&self, id: LevelId) -> Node {
        if id == LEVEL_ZERO {
            ZERO
        } else {
            *self.levels.get(&id).expect("level child emitted")
        }
    }

    fn level(&mut self, id: LevelId) -> Result<Node> {
        let mut todo = vec![(id, false)];
        while let Some((id, ready)) = todo.pop() {
            if id == LEVEL_ZERO || self.levels.get(&id).is_some() {
                continue;
            }
            let view = level_view(&self.module.environment().levels, id);
            if !ready {
                todo.push((id, true));
                match view {
                    LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                        todo.extend([(b, false), (a, false)])
                    }
                    LevelView::Succ(a) => todo.push((a, false)),
                    LevelView::Zero | LevelView::Param(_) => {}
                }
                continue;
            }
            let mut fields = [0; 2];
            let (tag, nfields, h, d, flags) = match view {
                LevelView::Zero => {
                    return Err(kerr("unsupported_format: invalid .olean level handle"));
                }
                LevelView::Param(n) => {
                    let n = match self.elimination {
                        Some((param, replacement)) if param == n => replacement,
                        _ => self.name(n)?,
                    };
                    fields[0] = n.ptr;
                    (4, 1, mix(2239, n.data), 0, LEVEL_PARAM)
                }
                LevelView::Succ(a) => {
                    let a = self.level_node(a);
                    fields[0] = a.ptr;
                    (1, 1, mix(2243, hash(a.data)), (a.data >> 40) + 1, a.data)
                }
                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                    let (a, b) = (self.level_node(a), self.level_node(b));
                    let (tag, seed) = if matches!(view, LevelView::Max(..)) {
                        (2, 2251)
                    } else {
                        (3, 2267)
                    };
                    fields = [a.ptr, b.ptr];
                    (
                        tag,
                        2,
                        mix(seed, mix(hash(a.data), hash(b.data))),
                        ((a.data >> 40).max(b.data >> 40)) + 1,
                        a.data | b.data,
                    )
                }
            };
            if d >= 1 << 24 {
                return Err(kerr(
                    "unsupported_format: Lean universe level depth exceeds 24 bits",
                ));
            }
            let data = hash(h) | (flags & LEVEL_PARAM) | (d << 40);
            let ptr = self.ctor(tag, &fields[..nfields], &data.to_le_bytes())?;
            self.levels.insert(id, Node { ptr, data });
        }
        Ok(self.level_node(id))
    }

    fn expr_node(&self, id: ExprId) -> Node {
        *self.exprs.get(&id).expect("expression child emitted")
    }

    pub(super) fn closed_expr(&mut self, root: ExprId) -> Result<u64> {
        let arena = &self.module.environment().exprs;
        if arena.loose_bvar_range(root) != 0 || arena.has_fvar(root) {
            return Err(kerr(
                "unsupported_format: cannot emit open expression in .olean declaration",
            ));
        }
        let mut todo = vec![(root, false)];
        while let Some((id, ready)) = todo.pop() {
            if self.exprs.get(&id).is_some() {
                continue;
            }
            let kind = arena.kind(id);
            if ready {
                let node = self.encode_expr(id, kind)?;
                self.exprs.insert(id, node);
            } else {
                todo.push((id, true));
                match kind {
                    ExprKind::App(a, b) | ExprKind::Pi(_, _, a, b) | ExprKind::Lam(_, _, a, b) => {
                        todo.extend([(b, false), (a, false)])
                    }
                    ExprKind::Let(_, a, b, c) => todo.extend([(c, false), (b, false), (a, false)]),
                    ExprKind::Proj(_, _, e) => todo.push((e, false)),
                    _ => {}
                }
            }
        }
        Ok(self.expr_node(root).ptr)
    }

    fn encode_expr(&mut self, id: ExprId, kind: ExprKind) -> Result<Node> {
        let arena = &self.module.environment().exprs;
        let mut fields = [0; 4];
        let mut annotation = None;
        let (tag, count, data) = match kind {
            ExprKind::FVar(_) => {
                return Err(kerr("unsupported_format: cannot emit a free variable"));
            }
            ExprKind::BVar(i) => {
                if i >= (1 << 20) - 1 {
                    return Err(kerr(
                        "unsupported_format: Lean bound variable range exceeds 20 bits",
                    ));
                }
                fields[0] = boxed(i);
                (
                    0,
                    1,
                    expr_data(mix(7, u64::from(i)), 0, 0, u64::from(i) + 1),
                )
            }
            ExprKind::Sort(l) => {
                let l = self.level(l)?;
                fields[0] = l.ptr;
                (
                    3,
                    1,
                    expr_data(mix(11, hash(l.data)), 0, level_flags(l.data), 0),
                )
            }
            ExprKind::Const(n, ls) => {
                self.module.check_reference(n)?;
                let n = self.name(n)?;
                let ls = arena.level_slice(ls);
                let mut ptrs = Vec::with_capacity(ls.len());
                let (mut h, mut flags) = (7, 0);
                for &l in ls {
                    let l = self.level(l)?;
                    ptrs.push(l.ptr);
                    h = mix(h, hash(l.data));
                    flags |= level_flags(l.data);
                }
                fields[..2].copy_from_slice(&[n.ptr, self.list(&ptrs)?]);
                (4, 2, expr_data(mix(5, mix(n.data, h)), 0, flags, 0))
            }
            ExprKind::App(f, a) => {
                let (f, a) = (self.expr_node(f), self.expr_node(a));
                fields[..2].copy_from_slice(&[f.ptr, a.ptr]);
                (
                    5,
                    2,
                    expr_data(
                        mix(f.data, a.data),
                        depth(f.data).max(depth(a.data)) + 1,
                        f.data | a.data,
                        range(f.data).max(range(a.data)),
                    ),
                )
            }
            ExprKind::Lam(n, bi, t, b) | ExprKind::Pi(n, bi, t, b) => {
                let (n, bi) = self.module.binders.get(id).unwrap_or((n, bi));
                let (t, b) = (self.expr_node(t), self.expr_node(b));
                fields[..3].copy_from_slice(&[self.name(n)?.ptr, t.ptr, b.ptr]);
                annotation = Some(bi as u8);
                let d = depth(t.data).max(depth(b.data)) + 1;
                let data = expr_data(
                    mix(d, mix(hash(t.data), hash(b.data))),
                    d,
                    t.data | b.data,
                    range(t.data).max(range(b.data).saturating_sub(1)),
                );
                (
                    if matches!(kind, ExprKind::Lam(..)) {
                        6
                    } else {
                        7
                    },
                    3,
                    data,
                )
            }
            ExprKind::Let(n, t, v, b) => {
                let (t, v, b) = (self.expr_node(t), self.expr_node(v), self.expr_node(b));
                fields = [self.name(n)?.ptr, t.ptr, v.ptr, b.ptr];
                annotation = Some(0);
                let d = depth(t.data).max(depth(v.data)).max(depth(b.data)) + 1;
                let h = mix(d, mix(hash(t.data), mix(hash(v.data), hash(b.data))));
                (
                    8,
                    4,
                    expr_data(
                        h,
                        d,
                        t.data | v.data | b.data,
                        range(t.data)
                            .max(range(v.data))
                            .max(range(b.data).saturating_sub(1)),
                    ),
                )
            }
            ExprKind::NatVal(id) => {
                self.module
                    .check_reference(self.module.environment().wk.nat)?;
                let n = arena.nat(id);
                let val = self.nat(n)?;
                let h = match n {
                    crate::syntax::NatLit::Small(n) => *n,
                    crate::syntax::NatLit::Big(limbs) => limbs[0],
                };
                fields[0] = self.ctor(0, &[val], &[])?;
                (9, 1, expr_data(mix(3, h), 0, 0, 0))
            }
            ExprKind::StrVal(id) => {
                let wk = &self.module.environment().wk;
                self.module.check_reference(wk.nat)?;
                self.module.check_reference(wk.string_ty)?;
                let s = arena.string(id);
                let val = self.string(s)?;
                fields[0] = self.ctor(1, &[val], &[])?;
                (9, 1, expr_data(mix(3, string_hash(s)), 0, 0, 0))
            }
            ExprKind::Proj(n, i, e) => {
                self.module.check_reference(n)?;
                let (n, e) = (self.name(n)?, self.expr_node(e));
                fields[..3].copy_from_slice(&[n.ptr, boxed(i), e.ptr]);
                let d = depth(e.data) + 1;
                (
                    11,
                    3,
                    expr_data(
                        mix(d, mix(n.data, mix(u64::from(i), hash(e.data)))),
                        d,
                        e.data,
                        range(e.data),
                    ),
                )
            }
        };
        let mut tail = [0; 9];
        tail[..8].copy_from_slice(&data.to_le_bytes());
        tail[8] = annotation.unwrap_or_default();
        let ptr = self.ctor(
            tag,
            &fields[..count],
            &tail[..8 + usize::from(annotation.is_some())],
        )?;
        Ok(Node { ptr, data })
    }
}
