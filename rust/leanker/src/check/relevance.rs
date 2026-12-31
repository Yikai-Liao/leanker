// SPDX-License-Identifier: BSD-2-Clause

//! Syntactic relevance and primitive-shape queries used by checking and reduction.

use stria::FlatMap;

use crate::nbe::val::{CHECKED_BIT, Head, NONE, ValBank, ValId};
use crate::syntax::expr::{
    ExprBank, ExprId, TAG_APP, TAG_BVAR, TAG_CONST, TAG_LAM, TAG_LET, TAG_PI, TAG_SORT,
};
use crate::syntax::{
    LEVEL_ZERO, LevelScratch, NameId, NameView, level_is_always_nonzero, name_view,
};

use crate::syntax::theory::{ConstantInfo, DeclKind, Environment, Safety};
impl Environment {
    pub(crate) fn lookup_visible<'a>(
        &'a self,
        local: Option<&'a FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
    ) -> Option<&'a ConstantInfo> {
        if let Some(lc) = local
            && let Some(info) = lc.get(&cname)
        {
            return Some(info);
        }
        self.get_visible(cname, ceil)
    }
    pub(crate) fn nat_binop(&self, cname: NameId) -> Option<crate::syntax::NatOp> {
        use crate::syntax::NatOp::{
            Add, Beq, Ble, Div, Gcd, Land, Lor, Mod, Mul, Pow, Shl, Shr, Sub, Xor,
        };
        let w = &self.wk;
        [
            (w.nat_add, Add),
            (w.nat_sub, Sub),
            (w.nat_mul, Mul),
            (w.nat_pow, Pow),
            (w.nat_div, Div),
            (w.nat_mod, Mod),
            (w.nat_gcd, Gcd),
            (w.nat_beq, Beq),
            (w.nat_ble, Ble),
            (w.nat_land, Land),
            (w.nat_lor, Lor),
            (w.nat_xor, Xor),
            (w.nat_shl, Shl),
            (w.nat_shr, Shr),
        ]
        .into_iter()
        .find_map(|(k, op)| (k == cname).then_some(op))
    }
    pub(crate) fn is_nat_prim(&self, cname: NameId) -> bool {
        cname == self.wk.nat_succ || self.nat_binop(cname).is_some()
    }
    pub(crate) fn is_nat_backed(&self, cname: NameId) -> bool {
        self.is_nat_prim(cname)
            || matches!(name_view(&self.names, cname), NameView::Str(p, _) | NameView::Num(p, _) if self.is_nat_prim(p))
    }

    pub(crate) fn single_ctor_struct<'a>(
        &'a self,
        local: Option<&'a FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        ind_name: NameId,
        allow_rec: bool,
    ) -> Option<(&'a ConstantInfo, NameId, u32, u32)> {
        let ind_info = self.lookup_visible(local, ceil, ind_name)?;
        let DeclKind::Inductive {
            num_params,
            num_indices: 0,
            ref ctors,
            is_rec,
            ..
        } = ind_info.kind
        else {
            return None;
        };
        if !allow_rec && is_rec {
            return None;
        }
        let &[ctor_name] = ctors.as_slice() else {
            return None;
        };
        let DeclKind::Constructor {
            num_params: cp,
            num_fields,
            ..
        } = self.lookup_visible(local, ceil, ctor_name)?.kind
        else {
            return None;
        };
        (cp == num_params).then_some((ind_info, ctor_name, num_params, num_fields))
    }

    pub(crate) fn is_partial_eta_cand(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
        len: u32,
    ) -> bool {
        let Some(info) = self.lookup_visible(local, ceil, cname) else {
            return false;
        };
        match &info.kind {
            DeclKind::Constructor {
                induct,
                num_params,
                num_fields,
                ..
            } => {
                len < num_params + num_fields
                    && self
                        .single_ctor_struct(local, ceil, *induct, false)
                        .is_some()
            }
            DeclKind::Recursor {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                k,
                ..
            } => {
                len <= num_params + num_motives + num_minors + num_indices
                    && (*k
                        || (all.len() == 1
                            && self
                                .single_ctor_struct(local, ceil, all[0], false)
                                .is_some()))
            }
            _ => false,
        }
    }

    pub(crate) fn strip_pis(exprs: &ExprBank, mut ty: ExprId, n: usize) -> Option<ExprId> {
        for _ in 0..n {
            let ce = exprs.entry(ty);
            ((ce.w0 & 0xF) as u8 == TAG_PI).then_some(())?;
            ty = ce.w2;
        }
        Some(ty)
    }

    pub(crate) fn const_pos_sort(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprBank,
        scratch: &LevelScratch,
        cname: NameId,
        len: usize,
    ) -> bool {
        self.lookup_visible(local, ceil, cname)
            .and_then(|i| Self::strip_pis(exprs, i.ty, len))
            .is_some_and(|s| {
                let se = exprs.entry(s);
                (se.w0 & 0xF) as u8 == TAG_SORT
                    && level_is_always_nonzero(&(&self.levels, scratch), se.w1)
            })
    }

    pub(crate) fn const_not_proof(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprBank,
        scratch: &LevelScratch,
        cname: NameId,
        len: u32,
    ) -> bool {
        let Some(cod) = self
            .lookup_visible(local, ceil, cname)
            .and_then(|i| Self::strip_pis(exprs, i.ty, len as usize))
        else {
            return false;
        };
        if (exprs.entry(cod).w0 & 0xF) as u8 == TAG_SORT {
            return true;
        }
        let (h, arity) = exprs.app_head_and_arity(cod);
        let he = exprs.entry(h);
        (he.w0 & 0xF) as u8 == TAG_CONST
            && self.const_pos_sort(local, ceil, exprs, scratch, he.w1, arity)
    }

    pub(crate) fn codomain_is_prop(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprBank,
        mut cur: ExprId,
        mut rem: usize,
        mut depth: u8,
    ) -> bool {
        loop {
            while rem > 0 && (exprs.entry(cur).w0 & 0xF) as u8 == TAG_PI {
                cur = exprs.entry(cur).w2;
                rem -= 1;
            }
            let ce = exprs.entry(cur);
            let tag = (ce.w0 & 0xF) as u8;
            if rem == 0 && tag == TAG_SORT {
                return ce.w1 == LEVEL_ZERO;
            }
            if tag == TAG_LET {
                cur = ce.w3;
                continue;
            }
            if depth >= 4 {
                return false;
            }
            let (h, app_arity) = exprs.app_head_and_arity(cur);
            let he = exprs.entry(h);
            if (he.w0 & 0xF) as u8 != TAG_CONST {
                return false;
            }
            let Some(&DeclKind::Def {
                value: Some(mut body),
                ..
            }) = self.lookup_visible(local, ceil, he.w1).map(|i| &i.kind)
            else {
                return false;
            };
            for _ in 0..app_arity {
                let be = exprs.entry(body);
                if (be.w0 & 0xF) as u8 != TAG_LAM {
                    return false;
                }
                body = be.w2;
            }
            cur = body;
            depth += 1;
        }
    }

    pub(crate) fn is_syn_prop(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprBank,
        mut e: ExprId,
        doms: &mut Vec<ExprId>,
    ) -> bool {
        let ent = exprs.entry(e);
        let etag = (ent.w0 & 0xF) as u8;
        if etag == TAG_PI || etag == TAG_LET {
            doms.push(ent.w1);
            let next = if etag == TAG_PI { ent.w2 } else { ent.w3 };
            let r = self.is_syn_prop(local, ceil, exprs, next, doms);
            doms.pop();
            return r;
        }
        let mut arity = 0usize;
        while (exprs.entry(e).w0 & 0xF) as u8 == TAG_APP {
            (e, arity) = (exprs.entry(e).w1, arity + 1);
        }
        let he = exprs.entry(e);
        let head_ty = match (he.w0 & 0xF) as u8 {
            TAG_CONST => match self.lookup_visible(local, ceil, he.w1) {
                Some(info) => info.ty,
                None => return false,
            },
            TAG_BVAR => match doms.len().checked_sub(he.w1 as usize + 1) {
                Some(i) => doms[i],
                None => return false,
            },
            _ => return false,
        };
        self.codomain_is_prop(local, ceil, exprs, head_ty, arity, 0)
    }

    #[inline(always)]
    pub(crate) fn valid_nat_def(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
    ) -> bool {
        self.lookup_visible(local, ceil, cname).is_some_and(|i| {
            i.safety == Safety::Safe
                && i.level_params.is_empty()
                && matches!(i.kind, DeclKind::Def { value: Some(_), .. })
        })
    }

    pub(crate) fn val_not_proof(
        &self,
        bank: &ValBank,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprBank,
        scratch: &LevelScratch,
        v: ValId,
    ) -> bool {
        let m_ty = bank.memo(v).ty;
        if m_ty != NONE {
            let ty_v = m_ty & !CHECKED_BIT;
            if matches!(bank.decode(ty_v), crate::nbe::val::Val::Sort(_)) {
                return true;
            }
            let s_ty = bank.memo(ty_v).ty;
            if s_ty != NONE
                && let crate::nbe::val::Val::Sort(l) = bank.decode(s_ty & !CHECKED_BIT)
            {
                return level_is_always_nonzero(&(&self.levels, scratch), l);
            }
        }
        match bank.decode(v) {
            crate::nbe::val::Val::Sort(_)
            | crate::nbe::val::Val::Pi(..)
            | crate::nbe::val::Val::NatSmall(_)
            | crate::nbe::val::Val::NatBig(_)
            | crate::nbe::val::Val::Str(_) => true,
            crate::nbe::val::Val::Neu(Head::Const(cname, _), _, len) => {
                self.const_not_proof(local, ceil, exprs, scratch, cname, len)
            }
            crate::nbe::val::Val::Neu(Head::Local(lidx), _, 0) => {
                match bank.decode(bank.locals[lidx as usize].1) {
                    crate::nbe::val::Val::Sort(_) => true,
                    crate::nbe::val::Val::Neu(Head::Const(tc_name, _), _, len) => {
                        self.const_pos_sort(local, ceil, exprs, scratch, tc_name, len as usize)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub(crate) fn const_relevant_mask64(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprBank,
        cname: NameId,
        count: usize,
        typed: bool,
    ) -> u64 {
        let capped = count.min(64);
        let mut mask = if capped == 64 {
            u64::MAX
        } else {
            (1u64 << capped) - 1
        };
        if self.is_nat_prim(cname) {
            return mask;
        }
        let Some(info) = self.lookup_visible(local, ceil, cname) else {
            return mask;
        };
        if let DeclKind::Def {
            value: Some(mut body),
            ..
        } = info.kind
        {
            let mut consumed = 0usize;
            while consumed < capped && (exprs.entry(body).w0 & 0xF) as u8 == TAG_LAM {
                (body, consumed) = (exprs.entry(body).w2, consumed + 1);
            }
            if consumed > 0
                && let Some(mut rem) = exprs.bvar_mask63(body)
            {
                mask &= !if consumed == 64 {
                    u64::MAX
                } else {
                    (1u64 << consumed) - 1
                };
                while rem != 0 {
                    let j = rem.trailing_zeros() as usize;
                    rem &= rem - 1;
                    if let Some(arg_i) = consumed.checked_sub(j + 1) {
                        mask |= 1u64 << arg_i;
                    }
                }
            }
        }
        if typed {
            let (mut ty, mut doms) = (info.ty, Vec::new());
            for i in 0..capped {
                let te = exprs.entry(ty);
                if (te.w0 & 0xF) as u8 != TAG_PI {
                    break;
                }
                if ((mask >> i) & 1) != 0 && self.is_syn_prop(local, ceil, exprs, te.w1, &mut doms)
                {
                    mask &= !(1u64 << i);
                }
                doms.push(te.w1);
                ty = te.w2;
            }
        }
        mask
    }
}
