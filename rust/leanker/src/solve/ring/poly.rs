// SPDX-License-Identifier: BSD-2-Clause

use super::engine::RingEngine;
use crate::syntax::expr::ExprId;

pub(super) type PolyId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum HPoly {
    Const(i128),
    /// Canonical `p * var(v) + q` with `p != Const(0)`, `min_var(p) >= v`, `min_var(q) > v`.
    Horner {
        p: PolyId,
        v: usize,
        q: PolyId,
    },
}

#[derive(Clone, Copy)]
pub(super) struct NormTerm {
    pub(super) poly: PolyId,
    pub(super) expr: ExprId,
    pub(super) proof: ExprId,
}

impl RingEngine<'_, '_> {
    pub(super) fn alloc_poly(&mut self, p: HPoly) -> PolyId {
        let id = self.polys.len() as PolyId;
        self.polys.push(p);
        id
    }

    #[inline]
    pub(super) fn mk_const_poly(&mut self, c: i128) -> PolyId {
        match c {
            0 => self.zero_poly,
            1 => self.one_poly,
            _ => self.alloc_poly(HPoly::Const(c)),
        }
    }

    #[inline]
    pub(super) fn mk_horner_poly(&mut self, p: PolyId, v: usize, q: PolyId) -> PolyId {
        self.alloc_poly(HPoly::Horner { p, v, q })
    }

    #[inline]
    pub(super) fn load_poly(&self, edge: &PolyId) -> PolyId {
        *edge
    }

    #[inline]
    pub(super) fn top_var(&self, p: PolyId) -> Option<usize> {
        match self.polys[p as usize] {
            HPoly::Const(_) => None,
            HPoly::Horner { v, .. } => Some(v),
        }
    }

    pub(super) fn poly_eq(&self, a: PolyId, b: PolyId) -> bool {
        if a == b {
            return true;
        }
        match (self.polys[a as usize], self.polys[b as usize]) {
            (HPoly::Const(c1), HPoly::Const(c2)) => c1 == c2,
            (
                HPoly::Horner {
                    p: p1,
                    v: v1,
                    q: q1,
                },
                HPoly::Horner {
                    p: p2,
                    v: v2,
                    q: q2,
                },
            ) => {
                if v1 != v2 {
                    return false;
                }
                let lp1 = self.load_poly(&p1);
                let lp2 = self.load_poly(&p2);
                if !self.poly_eq(lp1, lp2) {
                    return false;
                }
                let lq1 = self.load_poly(&q1);
                let lq2 = self.load_poly(&q2);
                self.poly_eq(lq1, lq2)
            }
            _ => false,
        }
    }
}
