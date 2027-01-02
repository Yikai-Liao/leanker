// SPDX-License-Identifier: BSD-2-Clause

//! Environment causal-order and universe-parameter well-formedness summaries.

use crate::syntax::expr::BankSlice;
use crate::syntax::expr::{
    ExprId, ExprKind, TAG_APP, TAG_BVAR, TAG_CONST, TAG_FVAR, TAG_LAM, TAG_LET, TAG_NAT, TAG_PI,
    TAG_PROJ, TAG_SORT, TAG_STR,
};
use crate::syntax::{
    LEVEL_ONE, LevelId, NameId, allowed_level_param_mask, check_level_params, format_name,
    level_param_mask,
};

use crate::syntax::theory::{DeclKind, Environment, KernelError, Safety, kerr};
#[derive(Clone, Copy, Debug)]
struct WfNode {
    pub(crate) params: u32,
    pub(crate) order: u32,
    pub(crate) dep_sum: u32,
}
#[inline(always)]
fn fold_pm(m: u64) -> u32 {
    (m as u32) | (u32::from((m >> 31) != 0) << 31)
}

/// Reusable O(|E|) causal-order & 64-bit universe-parameter well-formedness summary cache.
#[derive(Clone, Debug, Default)]
pub struct WfCache {
    nodes: Vec<WfNode>,
    visited: Vec<u64>,
    touched: Vec<usize>,
    stack: Vec<(ExprId, bool)>,
}

impl WfCache {
    /// Creates an empty [`WfCache`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Pre-allocates exact capacity for `cap` expression nodes.
    pub fn reserve_exact_nodes(&mut self, cap: usize) {
        if cap > self.nodes.capacity() {
            self.nodes.reserve_exact(cap - self.nodes.len());
        }
    }

    /// Number of expression entries recorded in this cache.
    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline(always)]
    pub(crate) fn get_raw(&self, a: ExprId) -> (u32, u32, u32) {
        let n = self.nodes[a as usize];
        (n.order, n.params, n.dep_sum)
    }

    #[inline(always)]
    pub(crate) fn node_one(&self, a: ExprId) -> (u32, u32) {
        let n = self.nodes[a as usize];
        (n.order, n.params)
    }

    #[inline(always)]
    pub(crate) fn node_pair(&self, a: ExprId, b: ExprId) -> (u32, u32) {
        let (na, nb) = (self.nodes[a as usize], self.nodes[b as usize]);
        (na.order.max(nb.order), na.params | nb.params)
    }

    #[inline(always)]
    pub(crate) fn node_triple(&self, a: ExprId, b: ExprId, c: ExprId) -> (u32, u32) {
        let (na, nb, nc) = (
            self.nodes[a as usize],
            self.nodes[b as usize],
            self.nodes[c as usize],
        );
        (
            na.order.max(nb.order).max(nc.order),
            na.params | nb.params | nc.params,
        )
    }

    #[inline(always)]
    pub(crate) fn dep_sum(&self, a: ExprId) -> u32 {
        self.nodes.get(a as usize).map_or(0, |n| n.dep_sum)
    }

    #[inline(always)]
    pub(crate) fn put_dep(&mut self, e: ExprId, (order, params): (u32, u32), dep_sum: u32) {
        let idx = e as usize;
        let nd = WfNode {
            params,
            order,
            dep_sum,
        };
        if idx == self.nodes.len() {
            self.nodes.push(nd);
        } else {
            if idx >= self.nodes.len() {
                self.nodes.resize(
                    idx + 1,
                    WfNode {
                        params: 0,
                        order: u32::MAX,
                        dep_sum: 0,
                    },
                );
            }
            self.nodes[idx] = nd;
        }
    }

    #[inline(always)]
    pub(crate) fn put(&mut self, e: ExprId, wf: (u32, u32)) {
        self.put_dep(e, wf, 0);
    }

    fn ensure_cap(&mut self, expr_len: usize) {
        if self.nodes.len() < expr_len {
            self.nodes.resize(
                expr_len,
                WfNode {
                    params: 0,
                    order: u32::MAX,
                    dep_sum: 0,
                },
            );
        }
        let words = expr_len.div_ceil(64);
        if self.visited.len() < words {
            self.visited.resize(words, 0);
        }
    }

    fn clear_visited(&mut self) {
        for idx in self.touched.drain(..) {
            self.visited[idx] = 0;
        }
        self.stack.clear();
    }
}

impl Environment {
    pub(crate) fn is_std_ctor(&self, cid: NameId, idx: u32, nf: u32) -> Option<ExprId> {
        let c = self.get(cid)?;
        matches!(c.kind, DeclKind::Constructor { num_fields, cidx, .. } if num_fields == nf && cidx == idx).then_some(c.ty)
    }

    pub(crate) fn check_2ctor_ind(
        &self,
        ty_id: NameId,
        c0: NameId,
        c1: NameId,
        nf1: u32,
    ) -> Option<ExprId> {
        let ind = self.get(ty_id)?;
        (ind.safety == Safety::Safe
            && ind.level_params.is_empty()
            && self.exprs.kind(ind.ty) == ExprKind::Sort(LEVEL_ONE)
            && matches!(&ind.kind, DeclKind::Inductive { num_params: 0, num_indices: 0, ctors, all, .. }
                if all.as_slice() == [ty_id] && ctors.as_slice() == [c0, c1])
            && self.is_std_ctor(c0, 0, 0).is_some())
        .then(|| self.is_std_ctor(c1, 1, nf1))
        .flatten()
    }

    pub(crate) fn refresh_nat_verified(&mut self) {
        if let Some(sty) = self.check_2ctor_ind(self.wk.nat, self.wk.nat_zero, self.wk.nat_succ, 1)
            && let ExprKind::Pi(_, _, dom, cod) = self.exprs.kind(sty)
            && matches!((self.exprs.kind(dom), self.exprs.kind(cod)),
                (ExprKind::Const(dn, ds), ExprKind::Const(cn, cs))
                if dn == self.wk.nat && cn == self.wk.nat && ds.is_empty() && cs.is_empty())
        {
            (self.nat_verified, self.nat_verified_at) = (true, self.const_vec.len() as u32);
        }
    }

    pub(crate) fn refresh_bool_verified(&mut self) {
        if self
            .check_2ctor_ind(self.wk.bool_ty, self.wk.bool_false, self.wk.bool_true, 0)
            .is_some()
        {
            self.bool_verified = true;
        }
    }

    #[inline(always)]
    pub(crate) fn nat_wf(&self) -> (u32, u32) {
        (self.nat_verified_at, 0)
    }

    #[inline(always)]
    pub(crate) fn str_wf(&self) -> (u32, u32) {
        let mo = match (self.nat_verified, self.get(self.wk.string_ty)) {
            (true, Some(si)) => self.nat_verified_at.max(si.order_id.saturating_add(1)),
            _ => u32::MAX,
        };
        (mo, 0)
    }

    #[inline(always)]
    pub(crate) fn sort_wf(&self, u: LevelId) -> (u32, u32) {
        (0, fold_pm(level_param_mask(&self.levels, u)))
    }

    #[inline(always)]
    pub(crate) fn const_wf(&self, cname: NameId, us: &[LevelId]) -> (u32, u32) {
        match self.get(cname) {
            Some(i) if i.safety == Safety::Safe && us.len() == i.level_params.len() => {
                let pm = us
                    .iter()
                    .fold(0u32, |m, u| m | fold_pm(level_param_mask(&self.levels, *u)));
                (i.order_id.saturating_add(1), pm)
            }
            _ => (u32::MAX, 0),
        }
    }

    /// Propagates O(1) bottom-up `(safe_max_order, param_mask)` summary when `e` is constructed.
    #[inline(always)]
    pub fn record_expr_wf(&self, cache: &mut WfCache, e: ExprId) {
        let ent = self.exprs.entry(e);
        let wf = match (ent.w0 & 0xF) as u8 {
            TAG_BVAR | TAG_FVAR => (0, 0),
            TAG_NAT => self.nat_wf(),
            TAG_STR => self.str_wf(),
            TAG_SORT => self.sort_wf(ent.w1),
            TAG_CONST => self.const_wf(
                ent.w1,
                if ent.w3 == 0 {
                    &[]
                } else {
                    self.exprs.level_slice(BankSlice::from_raw(ent.w2, ent.w3))
                },
            ),
            TAG_APP | TAG_LAM | TAG_PI => cache.node_pair(ent.w1, ent.w2),
            TAG_LET => cache.node_triple(ent.w1, ent.w2, ent.w3),
            TAG_PROJ => cache.node_one(ent.w3),
            _ => unreachable!(),
        };
        cache.put(e, wf);
    }

    /// Synchronizes `cache` with expressions appended directly to `self.exprs`
    /// outside bottom-up `"ie"` ingestion (such as quotient/inductive synthesis
    /// or pre-populated session arenas).
    pub fn sync_wf_cache(&self, cache: &mut WfCache) {
        let target = self.exprs.len();
        let start = cache.len();
        if start < target {
            for raw in (start as u32)..(target as u32) {
                self.record_expr_wf(cache, raw);
            }
        }
    }

    /// Monotonic-ceiling well-formedness check sharing an O(|E|) causal & 64-bit universe [`WfCache`].
    pub fn check_expr_wf_monotonic(
        &self,
        e: ExprId,
        level_params: &[NameId],
        caller_safety: Safety,
        order_ceiling: u32,
        allowed_self: &[NameId],
        cache: &mut WfCache,
    ) -> Result<(), KernelError> {
        let root_idx = e as usize;
        if root_idx >= self.exprs.len() {
            return Err(kerr("expression id out of bounds"));
        }
        if self.exprs.has_fvar(e) {
            return Err(kerr("expression contains free variables"));
        }
        if self.exprs.loose_bvar_range(e) != 0 {
            return Err(kerr("expression contains loose bound variables"));
        }
        let allowed_mask =
            (allowed_level_param_mask(&self.levels, level_params) as u32) & !(1u32 << 31);
        if let Some(rn) = cache.nodes.get(root_idx)
            && rn.order != u32::MAX
            && rn.order <= order_ceiling
            && (rn.params & !allowed_mask) == 0
        {
            return Ok(());
        }
        cache.ensure_cap(self.exprs.len());
        cache.clear_visited();
        let can_promote = caller_safety == Safety::Safe && allowed_self.is_empty();
        cache.stack.push((e, false));
        let res = (|| -> Result<(), KernelError> {
            while let Some((cur, post)) = cache.stack.pop() {
                let idx = cur as usize;
                if post {
                    if can_promote {
                        self.record_expr_wf(cache, cur);
                    }
                    continue;
                }
                let cn = cache.nodes[idx];
                if cn.order != u32::MAX
                    && cn.order <= order_ceiling
                    && (cn.params & !allowed_mask) == 0
                {
                    continue;
                }
                let (word, bit) = (idx >> 6, 1u64 << (cur & 63));
                if (cache.visited[word] & bit) != 0 {
                    continue;
                }
                if cache.visited[word] == 0 {
                    cache.touched.push(word);
                }
                cache.visited[word] |= bit;
                if can_promote {
                    cache.stack.push((cur, true));
                }
                match self.exprs.kind(cur) {
                    ExprKind::BVar(_) | ExprKind::FVar(_) => {}
                    ExprKind::NatVal(_) if !self.nat_verified => {
                        return Err(kerr("Nat literal used before valid Nat type"));
                    }
                    ExprKind::StrVal(_)
                        if !self.nat_verified || !self.contains(self.wk.string_ty) =>
                    {
                        return Err(kerr("String literal used before String/Nat types"));
                    }
                    ExprKind::NatVal(_) | ExprKind::StrVal(_) => {}
                    ExprKind::Sort(u) if !check_level_params(&self.levels, u, level_params) => {
                        return Err(kerr("undeclared universe parameter in Sort"));
                    }
                    ExprKind::Sort(_) => {}
                    ExprKind::Const(name, sl) => {
                        let Some(info) = self.get(name) else {
                            return Err(kerr(format!(
                                "unknown constant `{}`",
                                format_name(&self.names, name)
                            )));
                        };
                        if info.order_id >= order_ceiling && !allowed_self.contains(&name) {
                            return Err(kerr(format!(
                                "forward reference to constant `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                        if caller_safety == Safety::Safe && info.safety == Safety::Partial {
                            return Err(kerr(format!(
                                "safe declaration references partial constant `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                        if caller_safety != Safety::Unsafe && info.safety == Safety::Unsafe {
                            return Err(kerr(format!(
                                "non-unsafe declaration references unsafe constant `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                        let us = self.exprs.level_slice(sl);
                        if us.len() != info.level_params.len() {
                            return Err(kerr(format!(
                                "universe level arity mismatch on `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                        if us
                            .iter()
                            .any(|&u| !check_level_params(&self.levels, u, level_params))
                        {
                            return Err(kerr(format!(
                                "undeclared universe parameter in `{}`",
                                format_name(&self.names, name)
                            )));
                        }
                    }
                    ExprKind::App(f, a) | ExprKind::Lam(_, _, f, a) | ExprKind::Pi(_, _, f, a) => {
                        cache.stack.extend([(a, false), (f, false)]);
                    }
                    ExprKind::Let(_, t, v, b) => {
                        cache.stack.extend([(b, false), (v, false), (t, false)])
                    }
                    ExprKind::Proj(_, _, s) => cache.stack.push((s, false)),
                }
            }
            Ok(())
        })();
        cache.clear_visited();
        res
    }

    /// Checks static well-formedness against all currently admitted constants.
    pub fn check_expr_wf(
        &self,
        e: ExprId,
        level_params: &[NameId],
        caller_safety: Safety,
    ) -> Result<(), KernelError> {
        self.check_expr_wf_monotonic(
            e,
            level_params,
            caller_safety,
            u32::MAX,
            &[],
            &mut WfCache::new(),
        )
    }
}
