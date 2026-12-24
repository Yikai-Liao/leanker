// SPDX-License-Identifier: BSD-2-Clause

//! Import dag implementation.

use crate::io::import::*;

pub(crate) enum DeferredTask {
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

pub(crate) struct DeferredBody {
    pub(crate) decl_index: usize,
    pub(crate) order_ceiling: u32,
    pub(crate) name: NameId,
    pub(crate) task: DeferredTask,
}

#[derive(Clone, Default)]
pub(crate) struct ExportIdTable {
    pub(crate) identity_len: u32,
    pub(crate) contig_len: u32,
    pub(crate) dense: Vec<u32>,
    pub(crate) sparse: FlatMap<u64, u32>,
}

impl ExportIdTable {
    pub(crate) const DENSE_LIMIT: u64 = 128_000_000;
    pub(crate) const EMPTY: u32 = u32::MAX;

    pub(crate) fn with_dense_capacity(cap: usize) -> Self {
        Self {
            identity_len: 0,
            contig_len: 0,
            dense: Vec::with_capacity(cap),
            sparse: FlatMap::new(),
        }
    }

    #[inline(always)]
    pub(crate) fn insert(&mut self, key: u64, val: u32) -> bool {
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
    pub(crate) fn next_seq_id(&self) -> Option<u32> {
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
    pub(crate) fn map_seq(&self, raw: u32) -> u32 {
        if self.dense.is_empty() {
            raw
        } else {
            self.dense[raw as usize]
        }
    }

    #[inline(always)]
    pub(crate) fn has_u32(&self, key: u32) -> bool {
        key < self.contig_len || key < self.identity_len || self.get(u64::from(key)).is_some()
    }

    #[inline(always)]
    pub(crate) fn get_u32(&self, key: u32) -> Option<u32> {
        if key < self.contig_len {
            Some(self.dense[key as usize])
        } else if key < self.identity_len {
            Some(key)
        } else {
            self.get(u64::from(key))
        }
    }

    #[inline(always)]
    pub(crate) fn get(&self, key: u64) -> Option<u32> {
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

pub(crate) const DEP_MANY: u32 = 1 << 31;

pub(crate) struct DepRecorder {
    pub(crate) expr_start: u32,
    pub(crate) unit_of_const: Vec<u32>,
    pub(crate) unit_spans: Vec<(u32, u32)>,
    pub(crate) stamp: Vec<u32>,
    pub(crate) edges: Vec<u32>,
    pub(crate) edge_ends: Vec<u32>,
    pub(crate) broken: bool,
}

impl Default for DepRecorder {
    fn default() -> Self {
        Self::new(0)
    }
}

impl DepRecorder {
    pub(crate) fn new(decl_cap: usize) -> Self {
        Self {
            expr_start: 0,
            unit_of_const: Vec::with_capacity(decl_cap),
            unit_spans: Vec::with_capacity(decl_cap),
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
    pub(crate) fn mark(&mut self, u: u32, here: u32) {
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
    pub(crate) fn on_const(&mut self, env: &Environment, cname: NameId, here: u32) -> u32 {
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
            here + 1
        }
    }

    #[inline(always)]
    pub(crate) fn join_child(&mut self, acc: &mut u32, c: ExprId, s: u32, here: u32) {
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
    pub(crate) fn on_one_sum(&mut self, a: ExprId, sa: u32, here: u32) -> u32 {
        let mut acc = 0;
        self.join_child(&mut acc, a, sa, here);
        if (acc & DEP_MANY) != 0 {
            DEP_MANY | here
        } else {
            acc
        }
    }

    #[inline(always)]
    pub(crate) fn on_pair_sum(&mut self, a: ExprId, sa: u32, b: ExprId, sb: u32, here: u32) -> u32 {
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
    pub(crate) fn on_triple_sum(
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
    pub(crate) fn on_one(&mut self, wf: &WfCache, a: ExprId, here: u32) -> u32 {
        self.on_one_sum(a, wf.dep_sum(a), here)
    }

    #[inline(always)]
    pub(crate) fn on_pair(&mut self, wf: &WfCache, a: ExprId, b: ExprId, here: u32) -> u32 {
        self.on_pair_sum(a, wf.dep_sum(a), b, wf.dep_sum(b), here)
    }

    #[inline(always)]
    pub(crate) fn on_triple(
        &mut self,
        wf: &WfCache,
        a: ExprId,
        b: ExprId,
        c: ExprId,
        here: u32,
    ) -> u32 {
        self.on_triple_sum(
            (a, wf.dep_sum(a)),
            (b, wf.dep_sum(b)),
            (c, wf.dep_sum(c)),
            here,
        )
    }

    pub(crate) fn on_str(&mut self, env: &Environment, here: u32) -> u32 {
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
    pub(crate) fn on_root(&mut self, wf: &WfCache, e: ExprId, here: u32) {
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

    pub(crate) fn set_span(&mut self, lo: usize, hi: usize, val: u32) {
        if hi > self.unit_of_const.len() {
            self.unit_of_const.resize(hi, u32::MAX);
        }
        self.unit_of_const[lo..hi].fill(val);
    }

    pub(crate) fn finish_deferred(&mut self, lo: usize, hi: usize, expr_len: u32, here: u32) {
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

    pub(crate) fn finish_non_deferred(&mut self, lo: usize, hi: usize, expr_len: u32, _here: u32) {
        self.set_span(lo, hi, u32::MAX);
        if let Some(&last) = self.edge_ends.last() {
            self.edges.truncate(last as usize);
        }
        self.expr_start = expr_len;
    }
}
