// SPDX-License-Identifier: BSD-2-Clause

//! Checker recursor operations. Errors and resource limits retain the public checker contract.

use crate::nbe::val::{DUMMY_VAL, EMPTY_VENV, Head, VT_PI, VT_STR, Val, ValId};
use crate::nbe::{EMPTY_LEVELS, LevelSliceId, level_slice, strip_motive_level};
use crate::syntax::theory::{DeclKind, QuotKind};
use crate::syntax::{
    NameId, NatOp, eval_nat_pool_bin, eval_nat_pool_shr_land, eval_nat_pool_succ,
    level_is_always_nonzero, level_is_zero,
};

use crate::check::context::{R, StructEta, TypeChecker};

impl<'env> TypeChecker<'env> {
    pub(crate) fn inst_params(
        &mut self,
        mut cur: ValId,
        params: &[ValId],
        cache_pi: bool,
    ) -> R<Option<ValId>> {
        for &p in params {
            let w = if (self.s.bank.raw(cur).0[0] & 7) == VT_PI {
                cur
            } else {
                self.whnf_val(cur)?
            };
            let Val::Pi(_, c) = self.s.bank.decode(w) else {
                return Ok(None);
            };
            cur = if cache_pi {
                self.inst_pi(w, c, p)?
            } else {
                self.inst_clo(c, p)?
            };
        }
        Ok(Some(cur))
    }

    pub(crate) fn valid_struct_eta(
        &mut self,
        (ind, ctor, cls, nf): (NameId, NameId, LevelSliceId, u32),
        params: &[ValId],
        s_val: ValId,
        allow_prop: bool,
    ) -> R<bool> {
        let ind_ty = self.infer_const(ind, cls)?;
        let Some(cur) = self.inst_params(ind_ty, params, true)? else {
            return Ok(false);
        };
        let sort_w = self.whnf_val(cur)?;
        let Val::Sort(ind_lvl) = self.s.bank.decode(sort_w) else {
            return Ok(false);
        };
        if !allow_prop && level_is_zero(&self.env.levels, &mut self.s.level_scratch, ind_lvl) {
            return Ok(false);
        }
        if level_is_always_nonzero(&self.levels(), ind_lvl) || nf == 0 {
            return Ok(true);
        }
        let ctor_base = self.infer_const(ctor, cls)?;
        let Some(mut ctor_ty) = self.inst_params(ctor_base, params, false)? else {
            return Ok(false);
        };
        for j in 0..nf {
            let w = self.whnf_val(ctor_ty)?;
            let Val::Pi(dom, c) = self.s.bank.decode(w) else {
                return Ok(false);
            };
            if !self.is_prop_val(dom)? {
                return Ok(false);
            }
            if j + 1 < nf {
                let pj = if c.uses_b0 {
                    self.mk_proj(ind, j, s_val)
                } else {
                    DUMMY_VAL
                };
                ctor_ty = self.inst_clo(c, pj)?;
            }
        }
        Ok(true)
    }

    pub(crate) fn struct_eta_check(
        &mut self,
        ind: NameId,
        v: ValId,
        cls_opt: Option<LevelSliceId>,
        allow_prop: bool,
    ) -> R<Option<StructEta>> {
        let Some((_, ctor, np, nf)) =
            self.env
                .single_ctor_struct(self.local_consts, self.order_ceiling, ind, false)
        else {
            return Ok(None);
        };
        let t = self.type_of_val(v)?;
        let tw = self.whnf_val(t)?;
        let Val::Neu(Head::Const(n, ls), st, len) = self.s.bank.decode(tw) else {
            return Ok(None);
        };
        if n != ind || len != np {
            return Ok(None);
        }
        let mut params = Vec::with_capacity((np + nf) as usize);
        params.extend_from_slice(self.s.bank.spine(st, np));
        if !self.valid_struct_eta(
            (ind, ctor, cls_opt.unwrap_or(ls), nf),
            &params,
            v,
            allow_prop,
        )? {
            return Ok(None);
        }
        Ok(Some((ctor, ls, nf, tw, params)))
    }

    pub(crate) fn eta_expand_struct(
        &mut self,
        (ind, ctor, cls, nf): (NameId, NameId, LevelSliceId, u32),
        mut all: Vec<ValId>,
        major: ValId,
    ) -> ValId {
        for f in 0..nf {
            all.push(self.mk_proj(ind, f, major));
        }
        self.s.mk_neu(Head::Const(ctor, cls), &all)
    }

    pub(crate) fn is_ctor_val(&self, v: ValId) -> bool {
        matches!(self.s.bank.decode(v), Val::Neu(Head::Const(c, _), _, _)
            if matches!(self.lookup_const(c).map(|i| &i.kind), Some(DeclKind::Constructor { .. })))
    }

    pub(crate) fn try_eta_major(
        &mut self,
        ind: NameId,
        rec_ls: LevelSliceId,
        rec_st: u32,
        major: ValId,
    ) -> R<Option<ValId>> {
        if (self.s.bank.raw(major).0[0] & 7) <= VT_STR
            || self.is_ctor_val(major)
            || (self.deriving && is_open(major))
        {
            return Ok(None);
        }
        let Some((ind_info, ctor, np, nf)) =
            self.env
                .single_ctor_struct(self.local_consts, self.order_ceiling, ind, false)
        else {
            return Ok(None);
        };
        if level_slice(&self.s.subs, rec_ls).len() != ind_info.level_params.len() + 1 {
            return Ok(None);
        }
        let Some(cls) = strip_motive_level(&mut self.s.subs, rec_ls, ind_info.level_params.len())
        else {
            return Ok(None);
        };
        let mut all = Vec::with_capacity((np + nf) as usize);
        all.extend_from_slice(self.s.bank.spine(rec_st, np));
        if !self.valid_struct_eta((ind, ctor, cls, nf), &all, major, false)? {
            return Ok(None);
        }
        Ok(Some(self.eta_expand_struct(
            (ind, ctor, cls, nf),
            all,
            major,
        )))
    }

    pub(crate) fn reduce_rec_or_quot(
        &mut self,
        cname: NameId,
        ls: LevelSliceId,
        st: u32,
        len: u32,
    ) -> R<Option<ValId>> {
        let Some(info) = self.lookup_const(cname) else {
            return Ok(None);
        };
        match &info.kind {
            DeclKind::Quot(qk) => {
                let mk_pos = match qk {
                    QuotKind::Lift => 5usize,
                    QuotKind::Ind => 4usize,
                    _ => return Ok(None),
                };
                if (len as usize) <= mk_pos {
                    return Ok(None);
                }
                let mk_w = self.whnf_val(self.s.bank.spine_at(st as usize + mk_pos))?;
                let Val::Neu(Head::Const(mc, _), mst, 3) = self.s.bank.decode(mk_w) else {
                    return Ok(None);
                };
                if mc != self.env.wk.quot_mk {
                    return Ok(None);
                }
                self.counters.iota_steps += 1;
                let (fn_v, arg_v) = (
                    self.s.bank.spine_at(st as usize + 3),
                    self.s.bank.spine_at(mst as usize + 2),
                );
                let r = self.apply(fn_v, &[arg_v])?;
                let rem = mk_pos as u32 + 1;
                self.apply_spine(r, st + rem, len - rem).map(Some)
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
                let prefix = (*num_params + *num_motives + *num_minors) as usize;
                let major_idx = prefix + *num_indices as usize;
                if (len as usize) <= major_idx
                    || level_slice(&self.s.subs, ls).len() != info.level_params.len()
                {
                    return Ok(None);
                }
                let mut major = self.s.bank.spine_at(st as usize + major_idx);
                let ind_opt = (all.len() == 1).then(|| all[0]);
                if *k
                    && rules.len() == 1
                    && rules[0].nfields == 0
                    && !(self.deriving && is_open(major))
                    && let Some(ind_name) = ind_opt
                {
                    let m_ty = self.type_of_val(major)?;
                    let m_ty_w = self.whnf_val(m_ty)?;
                    if let Val::Neu(Head::Const(n, mls), mst, mlen) = self.s.bank.decode(m_ty_w)
                        && n == ind_name
                        && mlen >= *num_params
                        && self.is_prop_val(m_ty_w)?
                    {
                        let params = self.s.bank.spine(mst, *num_params).to_vec();
                        let nc = self.s.mk_neu(Head::Const(rules[0].ctor, mls), &params);
                        let nt = self.type_of_val(nc)?;
                        if self.def_eq_val(m_ty_w, nt, true)? {
                            major = nc;
                        }
                    }
                }
                if let Some(ind_name) = ind_opt
                    && let Some(eta_m) = self.try_eta_major(ind_name, ls, st, major)?
                {
                    major = eta_m;
                } else {
                    major = self.whnf_unstr(major)?;
                    match self.s.bank.decode(major) {
                        Val::NatSmall(_) | Val::NatBig(_) => {
                            major = self.s.nat_to_ctor(self.env, major);
                        }
                        _ if ind_opt.is_some()
                            && !self.is_ctor_val(major)
                            && !(self.deriving && is_open(major)) =>
                        {
                            let ind_name = ind_opt.unwrap();
                            if let Some((cn, cls, nf, _, all_a)) =
                                self.struct_eta_check(ind_name, major, None, false)?
                            {
                                major =
                                    self.eta_expand_struct((ind_name, cn, cls, nf), all_a, major);
                            }
                        }
                        _ => {}
                    }
                }
                let Val::Neu(Head::Const(ctor_name, _), mst, mlen) = self.s.bank.decode(major)
                else {
                    return Ok(None);
                };
                let Some(ri) = rules.iter().position(|r| r.ctor == ctor_name) else {
                    return Ok(None);
                };
                let nf = rules[ri].nfields;
                let ctor_np = match self.lookup_const(ctor_name).map(|ci| &ci.kind) {
                    Some(DeclKind::Constructor { num_params: cp, .. }) => *cp,
                    _ => *num_params,
                };
                if mlen != ctor_np + nf {
                    return Ok(None);
                }
                self.counters.iota_steps += 1;
                let rkey = (cname, ri as u32, ls);
                let rhs_val = if self.local_consts.is_some() {
                    let sub = self.mk_sub(&info.level_params, ls);
                    self.eval(EMPTY_VENV, sub, rules[ri].rhs)?
                } else {
                    match self.s.rec_rules.get(&rkey) {
                        Some(&rv) => rv,
                        None => {
                            let sub = self.mk_sub(&info.level_params, ls);
                            let rv = self.eval(EMPTY_VENV, sub, rules[ri].rhs)?;
                            if !is_open(rv) {
                                self.s.rec_rules.insert(rkey, rv);
                            }
                            rv
                        }
                    }
                };
                let (pfx, extra) = (prefix as u32, len - (major_idx as u32 + 1));
                let mut args = Vec::with_capacity((pfx + nf + extra) as usize);
                args.extend_from_slice(self.s.bank.spine(st, pfx));
                args.extend_from_slice(self.s.bank.spine(mst + ctor_np, nf));
                args.extend_from_slice(self.s.bank.spine(st + major_idx as u32 + 1, extra));
                self.apply(rhs_val, &args).map(Some)
            }
            _ => Ok(None),
        }
    }

    pub(crate) fn extract_nat_opt(&mut self, v: ValId, deep: bool) -> R<Option<Result<u64, u32>>> {
        let w = if deep { self.whnf_val(v)? } else { v };
        Ok(match self.s.bank.decode(w) {
            Val::NatSmall(n) => Some(Ok(n)),
            Val::NatBig(ni) => Some(Err(ni)),
            Val::Neu(Head::Const(c, EMPTY_LEVELS), _, 0)
                if self.env.nat_verified && c == self.env.wk.nat_zero =>
            {
                Some(Ok(0))
            }
            _ => None,
        })
    }

    pub(crate) fn reduce_nat_opt(&mut self, v: ValId, deep: bool) -> R<Option<ValId>> {
        if !self.env.nat_verified {
            return Ok(None);
        }
        let Val::Neu(Head::Const(cname, EMPTY_LEVELS), st, len) = self.s.bank.decode(v) else {
            return Ok(None);
        };
        let wk = &self.env.wk;
        if len == 1 {
            if cname != wk.nat_succ {
                return Ok(None);
            }
            let Some(x) = self.extract_nat_opt(self.s.bank.spine_at(st as usize), deep)? else {
                return Ok(None);
            };
            self.counters.nat_evals += 1;
            return Ok(Some(match eval_nat_pool_succ(x, &self.s.bank.nats) {
                Ok(s) => self.s.mk_nat_u64(s),
                Err(lit) => self.s.mk_nat(lit),
            }));
        }
        let Some((op, a0, a1)) = (len == 2)
            .then(|| {
                self.s
                    .check_nat_bin(self.env, self.local_consts, self.order_ceiling, cname, st)
            })
            .flatten()
        else {
            return Ok(None);
        };
        if op == NatOp::Land
            && let Val::Neu(Head::Const(cs, EMPTY_LEVELS), sst, 2) = self.s.bank.decode(a0)
            && cs == wk.nat_shr
            && self
                .env
                .valid_nat_def(self.local_consts, self.order_ceiling, cs)
            && let Some(Ok(mask)) = self.extract_nat_opt(a1, deep)?
            && let [sa0, sa1] = [
                self.s.bank.spine_at(sst as usize),
                self.s.bank.spine_at(sst as usize + 1),
            ]
            && let (Some(x), Some(Ok(sh))) = (
                self.extract_nat_opt(sa0, deep)?,
                self.extract_nat_opt(sa1, deep)?,
            )
            && let Some(w) = eval_nat_pool_shr_land(x, sh, mask, &self.s.bank.nats)
        {
            self.counters.nat_evals += 2;
            return Ok(Some(self.s.mk_nat_u64(w)));
        }
        let (Some(lhs), Some(rhs)) = (
            self.extract_nat_opt(a0, deep)?,
            self.extract_nat_opt(a1, deep)?,
        ) else {
            return Ok(None);
        };
        let Some(res) = eval_nat_pool_bin(op, lhs, rhs, &self.s.bank.nats) else {
            return Ok(None);
        };
        self.counters.nat_evals += 1;
        Ok(Some(match res {
            Ok(lit) => self.s.mk_nat(lit),
            Err(b) => self
                .s
                .mk_const_head(if b { wk.bool_true } else { wk.bool_false }, EMPTY_LEVELS),
        }))
    }
}

use crate::nbe::val::is_open;
