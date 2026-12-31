// SPDX-License-Identifier: BSD-2-Clause

//! Application spine queries, DAG binder substitution, and structural equality (`Stratum 0`).

use stria::{FlatMap, FlatSet};

use crate::syntax::expr::{ExprBank, ExprEntry, ExprId, ExprKind, FVarId, TAG_APP, TAG_PI};
use crate::syntax::{LevelId, LevelMut, NameId, subst_level};

impl ExprBank {
    /// Unwinds nested applications, returning `(head, arity)`.
    pub fn app_head_and_arity(&self, mut e: ExprId) -> (ExprId, usize) {
        let mut n = 0usize;
        while self.entry(e).tag() == TAG_APP {
            e = self.entry(e).w1;
            n += 1;
        }
        (e, n)
    }

    #[inline(always)]
    pub(crate) fn collect_app_slice<const N: usize>(
        &self,
        base_es: &[ExprEntry],
        mut cur: ExprId,
        out: &mut [ExprId; N],
    ) -> (ExprId, usize, bool) {
        let (mut n, bl) = (0usize, base_es.len() as u32);
        while cur < bl {
            let e = base_es[cur as usize];
            if e.tag() != TAG_APP {
                return (cur, n, false);
            }
            if n == N {
                return (cur, N, true);
            }
            (out[n], cur, n) = (e.w2, e.w1, n + 1);
        }
        loop {
            let e = self.entry(cur);
            if e.tag() != TAG_APP {
                return (cur, n, false);
            }
            if n == N {
                return (cur, N, true);
            }
            (out[n], cur, n) = (e.w2, e.w1, n + 1);
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn collect_apps_wide(
        &self,
        base_es: &[ExprEntry],
        mut c: ExprId,
    ) -> (ExprId, Vec<ExprId>) {
        let (mut ov, bl) = (Vec::with_capacity(32), base_es.len() as u32);
        loop {
            let ce = if c < bl {
                base_es[c as usize]
            } else {
                self.entry(c)
            };
            if ce.tag() != TAG_APP {
                return (c, ov);
            }
            ov.push(ce.w2);
            c = ce.w1;
        }
    }

    /// Returns `true` if `e` is syntactically [`ExprKind::Pi`].
    pub fn is_pi(&self, e: ExprId) -> bool {
        self.entry(e).tag() == TAG_PI
    }

    /// Unwinds curried applications `f a_0 ... a_{n-1}` into `out_args` (left-to-right).
    pub fn unfold_apps(&self, mut e: ExprId, out_args: &mut Vec<ExprId>) -> ExprId {
        let base = out_args.len();
        while self.entry(e).tag() == TAG_APP {
            let ent = self.entry(e);
            out_args.push(ent.w2);
            e = ent.w1;
        }
        out_args[base..].reverse();
        e
    }

    /// Lean `instantiate_rev(e, subst)`: `BVar(0)` maps to `subst.last()`.
    pub fn instantiate_rev(&mut self, e: ExprId, subst: &[ExprId]) -> ExprId {
        if subst.is_empty() || self.loose_bvar_range(e) == 0 {
            return e;
        }
        self.fold_dag(
            e,
            0,
            true,
            |a, id, off| a.loose_bvar_range(id) <= off,
            |a, id, off| match a.kind(id) {
                ExprKind::BVar(idx) if idx >= off => {
                    let rel = (idx - off) as usize;
                    if rel < subst.len() {
                        a.lift_loose_bvars(subst[subst.len() - 1 - rel], 0, off)
                    } else {
                        a.mk_bvar(idx - subst.len() as u32)
                    }
                }
                _ => id,
            },
        )
    }

    /// Single-binder instantiation (`BVar(0) -> arg`).
    pub fn instantiate1(&mut self, e: ExprId, arg: ExprId) -> ExprId {
        self.instantiate_rev(e, &[arg])
    }

    /// Shifts loose `BVar(i)` with `i >= from` up by `amount`.
    pub fn lift_loose_bvars(&mut self, e: ExprId, from: u32, amount: u32) -> ExprId {
        if amount == 0 || self.loose_bvar_range(e) <= from {
            return e;
        }
        self.fold_dag(
            e,
            from,
            true,
            |a, id, f| a.loose_bvar_range(id) <= f,
            |a, id, f| match a.kind(id) {
                ExprKind::BVar(i) if i >= f => a.mk_bvar(i + amount),
                _ => id,
            },
        )
    }

    /// Abstracts `fvars[0..n]` into `BVar(n-1) .. BVar(0)`.
    pub fn abstract_fvars(&mut self, e: ExprId, fvars: &[FVarId]) -> ExprId {
        if fvars.is_empty() || !self.has_fvar(e) {
            return e;
        }
        let sorted = fvars.windows(2).all(|w| w[0] < w[1]);
        self.fold_dag(
            e,
            0,
            true,
            |a, id, _| !a.has_fvar(id),
            |a, id, off| match a.kind(id) {
                ExprKind::FVar(fv) => {
                    let pos = if sorted {
                        fvars.binary_search(&fv).ok()
                    } else {
                        fvars.iter().rposition(|&x| x == fv)
                    };
                    pos.map_or(id, |p| a.mk_bvar(off + (fvars.len() - 1 - p) as u32))
                }
                _ => id,
            },
        )
    }

    /// Substitutes universe parameters `params := args` across `e`.
    pub fn subst_levels(
        &mut self,
        levels: &mut impl LevelMut,
        e: ExprId,
        params: &[NameId],
        args: &[LevelId],
    ) -> ExprId {
        if params.is_empty() || !self.has_level_param(e) {
            return e;
        }
        self.fold_dag(
            e,
            0,
            false,
            |a, id, _| !a.has_level_param(id),
            |a, id, _| match a.kind(id) {
                ExprKind::Sort(u) => {
                    let nu = subst_level(levels, u, params, args);
                    if nu == u { id } else { a.mk_sort(levels, nu) }
                }
                ExprKind::Const(name, sl) => {
                    let old = a.level_slice(sl).to_vec();
                    let new_us: Vec<LevelId> = old
                        .iter()
                        .map(|&u| subst_level(levels, u, params, args))
                        .collect();
                    if new_us == old {
                        id
                    } else {
                        a.mk_const(levels, name, &new_us)
                    }
                }
                _ => id,
            },
        )
    }

    fn fold_dag(
        &mut self,
        root: ExprId,
        init_d: u32,
        track_d: bool,
        skip: impl Fn(&Self, ExprId, u32) -> bool,
        mut leaf: impl FnMut(&mut Self, ExprId, u32) -> ExprId,
    ) -> ExprId {
        if skip(self, root, init_d) {
            return root;
        }
        let (mut memo, mut work, mut vals) =
            (FlatMap::new(), vec![(root, init_d, false)], Vec::new());
        while let Some((id, d, post)) = work.pop() {
            if !post {
                if skip(self, id, d) {
                    vals.push(id);
                    continue;
                }
                if let Some(&m) = memo.get(&(id, d)) {
                    vals.push(m);
                    continue;
                }
                let nd = if track_d { d + 1 } else { d };
                match self.kind(id) {
                    ExprKind::App(f, a) => {
                        work.extend([(id, d, true), (a, d, false), (f, d, false)])
                    }
                    ExprKind::Lam(_, _, ty, b) | ExprKind::Pi(_, _, ty, b) => {
                        work.extend([(id, d, true), (b, nd, false), (ty, d, false)]);
                    }
                    ExprKind::Let(_, ty, v, b) => {
                        work.extend([(id, d, true), (b, nd, false), (v, d, false), (ty, d, false)]);
                    }
                    ExprKind::Proj(_, _, s) => work.extend([(id, d, true), (s, d, false)]),
                    _ => {
                        let r = leaf(self, id, d);
                        vals.push(r);
                    }
                }
                continue;
            }
            let r = match self.kind(id) {
                ExprKind::App(f, a) => {
                    let (na, nf) = (vals.pop().unwrap(), vals.pop().unwrap());
                    if nf == f && na == a {
                        id
                    } else {
                        self.mk_app(nf, na)
                    }
                }
                ExprKind::Lam(n, bi, ty, b) => {
                    let (nb, nty) = (vals.pop().unwrap(), vals.pop().unwrap());
                    if nty == ty && nb == b {
                        id
                    } else {
                        self.mk_lam(n, bi, nty, nb)
                    }
                }
                ExprKind::Pi(n, bi, ty, b) => {
                    let (nb, nty) = (vals.pop().unwrap(), vals.pop().unwrap());
                    if nty == ty && nb == b {
                        id
                    } else {
                        self.mk_pi(n, bi, nty, nb)
                    }
                }
                ExprKind::Let(n, ty, v, b) => {
                    let (nb, nv, nty) = (
                        vals.pop().unwrap(),
                        vals.pop().unwrap(),
                        vals.pop().unwrap(),
                    );
                    if nty == ty && nv == v && nb == b {
                        id
                    } else {
                        self.mk_let(n, nty, nv, nb)
                    }
                }
                ExprKind::Proj(sn, idx, s) => {
                    let ns = vals.pop().unwrap();
                    if ns == s {
                        id
                    } else {
                        self.mk_proj(sn, idx, ns)
                    }
                }
                _ => unreachable!(),
            };
            memo.insert((id, d), r);
            vals.push(r);
        }
        vals.pop().unwrap()
    }

    /// Iterative DAG-memoized structural alpha-equivalence across base and overlay nodes.
    pub fn struct_eq(&self, a: ExprId, b: ExprId) -> bool {
        if a == b {
            return true;
        }
        let mut inl = [(0u32, 0u32); 16];
        inl[0] = (a, b);
        let (mut ilen, mut visits) = (1usize, 0usize);
        let mut heap: Vec<(ExprId, ExprId)> = Vec::new();
        let mut seen = FlatSet::new();
        let push = |p: (ExprId, ExprId),
                    il: &mut usize,
                    arr: &mut [(u32, u32); 16],
                    hp: &mut Vec<(ExprId, ExprId)>| {
            if *il < 16 {
                arr[*il] = p;
                *il += 1;
            } else {
                hp.push(p);
            }
        };
        loop {
            let (x, y) = if let Some(p) = heap.pop() {
                p
            } else if ilen > 0 {
                ilen -= 1;
                inl[ilen]
            } else {
                return true;
            };
            if x == y {
                continue;
            }
            visits += 1;
            if visits > 32 && !seen.insert((x, y)) {
                continue;
            }
            match (self.kind(x), self.kind(y)) {
                (ExprKind::BVar(i), ExprKind::BVar(j)) if i == j => {}
                (ExprKind::FVar(i), ExprKind::FVar(j)) if i == j => {}
                (ExprKind::Sort(u), ExprKind::Sort(v)) if u == v => {}
                (ExprKind::Const(na, sa), ExprKind::Const(nb, sb))
                    if (na, self.level_slice(sa)) == (nb, self.level_slice(sb)) => {}
                (ExprKind::App(fa, aa), ExprKind::App(fb, ab)) => {
                    push((fa, fb), &mut ilen, &mut inl, &mut heap);
                    push((aa, ab), &mut ilen, &mut inl, &mut heap);
                }
                (ExprKind::Lam(_, _, ta, ba), ExprKind::Lam(_, _, tb, bb))
                | (ExprKind::Pi(_, _, ta, ba), ExprKind::Pi(_, _, tb, bb)) => {
                    push((ta, tb), &mut ilen, &mut inl, &mut heap);
                    push((ba, bb), &mut ilen, &mut inl, &mut heap);
                }
                (ExprKind::Let(_, ta, va, ba), ExprKind::Let(_, tb, vb, bb)) => {
                    push((ta, tb), &mut ilen, &mut inl, &mut heap);
                    push((va, vb), &mut ilen, &mut inl, &mut heap);
                    push((ba, bb), &mut ilen, &mut inl, &mut heap);
                }
                (ExprKind::NatVal(ia), ExprKind::NatVal(ib)) if self.nat(ia) == self.nat(ib) => {}
                (ExprKind::StrVal(ia), ExprKind::StrVal(ib))
                    if self.string(ia) == self.string(ib) => {}
                (ExprKind::Proj(sa, ia, xa), ExprKind::Proj(sb, ib, xb))
                    if (sa, ia) == (sb, ib) =>
                {
                    push((xa, xb), &mut ilen, &mut inl, &mut heap);
                }
                _ => return false,
            }
        }
    }
}
