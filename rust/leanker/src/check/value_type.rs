// SPDX-License-Identifier: BSD-2-Clause

//! Checker value type operations. Errors and resource limits retain the public checker contract.

use stria::{hash_u32x2, mix64};

use crate::nbe::val::{
    CHECKED_BIT, Clo, DUMMY_VAL, EMPTY_VENV, Head, NONE, VT_PI, Val, ValId, ValRaw, pack_u64,
};
use crate::nbe::{EMPTY_LEVELS, ID_LEVEL_SUB, LevelSliceId, level_slice};
use crate::syntax::expr::{TAG_BVAR, TAG_PI};
use crate::syntax::{
    LEVEL_ONE, NameId, format_name, intern_level_imax, intern_level_succ, level_eq,
    level_is_always_nonzero,
};

use crate::check::context::{R, TypeChecker, guard_stack, vtry};

impl<'env> TypeChecker<'env> {
    #[inline(always)]
    pub(crate) fn infer_const(&mut self, cname: NameId, ls: LevelSliceId) -> R<ValId> {
        if ls == EMPTY_LEVELS
            && self.local_consts.is_none()
            && let Some(ty) = self.s.try_mono_const_ty(cname)
        {
            return Ok(ty);
        }
        let key = pack_u64(cname, ls);
        let h = mix64(key);
        if self.local_consts.is_none()
            && let Some(&w) = self.s.wm64[0].get_with_hash(h, key)
            && (w as u32) != NONE
        {
            let ty = w as u32;
            if ls == EMPTY_LEVELS {
                self.s.put_mono_const_pair(cname, (w >> 32) as u32, ty);
            }
            return Ok(ty);
        }
        let Some(info) = self.lookup_const(cname) else {
            let dn = format_name(&self.env.names, cname);
            return self.fail(format!("unknown constant `{dn}`"));
        };
        self.req(
            level_slice(&self.s.subs, ls).len() == info.level_params.len(),
            "constant universe arity mismatch",
        )?;
        let sub = if ls == EMPTY_LEVELS {
            ID_LEVEL_SUB
        } else {
            self.mk_sub(&info.level_params, ls)
        };
        let v = self.eval(EMPTY_VENV, sub, info.ty)?;
        if self.local_consts.is_none() && !is_open(v) {
            let e = self.s.wm64[0].get_or_insert_with_hash(h, key, || u64::MAX);
            let hd = (*e >> 32) as u32;
            *e = pack_u64(hd, v);
            if ls == EMPTY_LEVELS {
                self.s.put_mono_const_pair(cname, hd, v);
            }
        }
        Ok(v)
    }

    pub(crate) fn literal_type_val(&mut self, cname: NameId, label: &'static str) -> R<ValId> {
        let Some(info) = self.lookup_const(cname) else {
            return self.fail(label);
        };
        self.req(
            info.level_params.is_empty(),
            "invalid literal type universe params",
        )?;
        let ty = self.s.mk_const_head(cname, EMPTY_LEVELS);
        let s = self.type_of_val(ty)?;
        let l = self.ensure_sort_val(s)?;
        let ok = level_eq(&self.env.levels, &mut self.s.level_scratch, l, LEVEL_ONE);
        self.req(ok, "invalid literal type sort")?;
        Ok(ty)
    }
    pub(crate) fn type_of_val(&mut self, v: ValId) -> R<ValId> {
        let cached = self.s.bank.memo(v).ty;
        if cached != NONE {
            Ok(cached & !CHECKED_BIT)
        } else {
            self.type_of_miss(v)
        }
    }

    #[inline(never)]
    pub(crate) fn type_of_miss(&mut self, v: ValId) -> R<ValId> {
        guard_stack!(self, |tc| tc.type_of_miss(v));
        self.tick()?;
        let t = match self.s.bank.decode(v) {
            Val::Sort(l) => {
                let su = intern_level_succ(&mut self.levels_mut(), l);
                self.s.mk_sort(su)
            }
            Val::NatSmall(_) | Val::NatBig(_) => {
                self.literal_type_val(self.env.wk.nat, "Nat not in environment")?
            }
            Val::Str(_) => {
                self.literal_type_val(self.env.wk.string_ty, "String not in environment")?
            }
            Val::Pi(d, c) => {
                let s1_v = self.type_of_val(d)?;
                let s1 = self.ensure_sort_val(s1_v)?;
                let s2_v = self.with_depth(|tc| {
                    let x = tc.binder_local(d);
                    let b = tc.inst_clo(c, x)?;
                    tc.type_of_val(b)
                })?;
                let s2 = self.ensure_sort_val(s2_v)?;
                let im = intern_level_imax(&mut self.levels_mut(), s1, s2);
                self.s.mk_sort(im)
            }
            Val::Lam(de, c) => {
                let d = self.eval(c.env, c.sub, de)?;
                self.s.hc_intern(
                    ValRaw::binder(VT_PI, d, Clo { typed: true, ..c }),
                    is_open(v | d),
                )
            }
            Val::Neu(head, st, len) => {
                let mut cur_t = match head {
                    Head::Local(li) => self.s.bank.locals[li as usize].1,
                    Head::Const(cname, ls) => self.infer_const(cname, ls)?,
                    Head::Proj(sname, idx, sv) => {
                        self.proj_type_val(sname, idx, sv, None, false)?
                    }
                };
                let mut i = 0;
                while i < len {
                    let mut p = self.s.bank.spine_at((st + i) as usize);
                    let w = if (self.s.bank.raw(cur_t).0[0] & 7) == VT_PI {
                        cur_t
                    } else {
                        self.whnf_val(cur_t)?
                    };
                    let Val::Pi(_, c) = self.s.bank.decode(w) else {
                        return self.fail("function expected in neutral spine");
                    };
                    i += 1;
                    let c_cod = self.s.bank.memo(w).whnf_core;
                    if c_cod != NONE {
                        cur_t = c_cod;
                        continue;
                    }
                    if !c.uses_b0 {
                        if !is_open(w) && !self.deriving {
                            cur_t = self.inst_pi(w, c, DUMMY_VAL)?;
                            continue;
                        }
                        p = DUMMY_VAL;
                    } else {
                        let h = hash_u32x2(w, p);
                        if let Some(v) = self.s.get_inst_pi(h, w, p) {
                            cur_t = v;
                            continue;
                        }
                        let can_fuse = i < len
                            && !c.typed
                            && (self.entry(c.body).w0 & 0xF) as u8 == TAG_PI
                            && self.s.should_fuse_pi(w, p, h);
                        if !can_fuse {
                            let v = self.inst_pi_miss(w, c, p, h);
                            cur_t = self.ok_val(v)?;
                            continue;
                        }
                    }
                    if i < len && !c.typed && (self.entry(c.body).w0 & 0xF) as u8 == TAG_PI {
                        let mut capture = c.env;
                        let mut pi_e = c.body;
                        loop {
                            let pi_ent = self.entry(pi_e);
                            capture = if (pi_ent.w0 >> 8) == 0 {
                                EMPTY_VENV
                            } else {
                                self.s.push_env(capture, p)
                            };
                            p = self.s.bank.spine_at((st + i) as usize);
                            i += 1;
                            let next_body = pi_ent.w2;
                            let more_pi =
                                i < len && (self.entry(next_body).w0 & 0xF) as u8 == TAG_PI;
                            if !more_pi {
                                let end_env = if (self.entry(next_body).w0 >> 8) == 0 {
                                    EMPTY_VENV
                                } else {
                                    self.s.push_env(capture, p)
                                };
                                cur_t = self.eval(end_env, c.sub, next_body)?;
                                break;
                            }
                            pi_e = next_body;
                        }
                    } else {
                        cur_t = self.inst_pi(w, c, p)?;
                    }
                }
                cur_t
            }
        };
        self.s.bank.set_ty_if_none(v, t);
        Ok(t)
    }

    pub(crate) fn proj_type_val(
        &mut self,
        sname: NameId,
        idx: u32,
        sv: ValId,
        known_ty: Option<ValId>,
        check_prop: bool,
    ) -> R<ValId> {
        let st = match known_ty {
            Some(t) => t,
            None => self.type_of_val(sv)?,
        };
        let st_w = self.whnf_val(st)?;
        let Val::Neu(Head::Const(iname, ls), sp_st, sp_len) = self.s.bank.decode(st_w) else {
            return self.fail("projection target does not have inductive structure type");
        };
        self.req(iname == sname, "projection structure name mismatch")?;
        if self.local_consts.is_none()
            && let Some(ref plans) = self.env.sealed_plans
            && let Some(ind_info) = self.lookup_const(sname)
            && let Some(&sp) = plans.struct_plans.get(ind_info.order_id as usize)
            && sp.fields_start != u32::MAX
            && sp_len == u32::from(sp.num_params)
            && idx < u32::from(sp.num_fields)
            && (!check_prop || sp.always_nonzero_sort)
        {
            let (fdom, non_dep) = plans.struct_fields[(sp.fields_start + idx) as usize];
            if non_dep
                && (sp_len + idx) <= 48
                && let Some(cinfo) = self.lookup_const(sp.ctor_name)
                && level_slice(&self.s.subs, ls).len() == cinfo.level_params.len()
            {
                let fde = self.entry(fdom);
                if (fde.w0 & 0xF) as u8 == TAG_BVAR && fde.w1 >= idx && (fde.w1 - idx) < sp_len {
                    return Ok(self
                        .s
                        .bank
                        .spine_at((sp_st + sp_len - 1 - (fde.w1 - idx)) as usize));
                }
                let tot = (idx + sp_len) as usize;
                let f_env = if tot == 0 {
                    EMPTY_VENV
                } else if idx == 0 && sp_len == 1 {
                    let p0 = self.s.bank.spine_at(sp_st as usize);
                    self.s.push_env(EMPTY_VENV, p0)
                } else {
                    let mut buf = [DUMMY_VAL; 48];
                    let mut open = false;
                    let np = sp_len as usize;
                    for k in 0..np {
                        let pk = self.s.bank.spine_at(sp_st as usize + (np - 1 - k));
                        buf[idx as usize + k] = pk;
                        if is_open(pk) {
                            open = true;
                        }
                    }
                    self.s.mk_frame_in(&buf[..tot], open)
                };
                let c_sub = if ls == EMPTY_LEVELS {
                    ID_LEVEL_SUB
                } else {
                    self.mk_sub(&cinfo.level_params, ls)
                };
                return self.eval(f_env, c_sub, fdom);
            }
        }
        let Some((_, ctor, np, nf)) =
            self.env
                .single_ctor_struct(self.local_consts, self.order_ceiling, sname, true)
        else {
            return self.fail("projections require single-constructor zero-index structures");
        };
        self.req(
            sp_len == np && idx < nf,
            "projection index or parameter mismatch",
        )?;
        let maybe_prop = if check_prop {
            let s_ty = self.type_of_val(st_w)?;
            let sort = self.ensure_sort_val(s_ty)?;
            !level_is_always_nonzero(&self.levels(), sort)
        } else {
            false
        };
        let params = self.s.bank.spine(sp_st, sp_len).to_vec();
        let ctor_base = self.infer_const(ctor, ls)?;
        let Some(mut r) = self.inst_params(ctor_base, &params, false)? else {
            return self.fail("malformed constructor parameter telescope");
        };
        for i in 0..idx {
            let w = self.whnf_val(r)?;
            let Val::Pi(d, c) = self.s.bank.decode(w) else {
                return self.fail("malformed constructor field telescope");
            };
            let pj = if c.uses_b0 {
                let ok = !maybe_prop || self.is_prop_val(d)?;
                self.req(
                    ok,
                    "invalid dependent projection from potentially-Prop structure",
                )?;
                self.mk_proj(sname, i, sv)
            } else {
                DUMMY_VAL
            };
            r = self.inst_clo(c, pj)?;
        }
        let w = self.whnf_val(r)?;
        let Val::Pi(d, _) = self.s.bank.decode(w) else {
            return self.fail("malformed constructor field telescope");
        };
        let ok = !maybe_prop || self.is_prop_val(d)?;
        self.req(
            ok,
            "invalid projection of non-Prop field from potentially-Prop structure",
        )?;
        Ok(d)
    }
    pub(crate) fn inst_pi(&mut self, p_val: ValId, c: Clo, x: ValId) -> R<ValId> {
        let v = self.inst_pi_raw(p_val, c, x);
        self.ok_val(v)
    }
    pub(crate) fn inst_pi_raw(&mut self, p_val: ValId, c: Clo, x: ValId) -> ValId {
        let c_cod = self.s.bank.memo(p_val).whnf_core;
        if c_cod != NONE {
            return c_cod;
        }
        if !c.uses_b0 {
            return self.inst_pi_const_miss(p_val, c);
        }
        let h = hash_u32x2(p_val, x);
        if let Some(v) = self.s.get_inst_pi(h, p_val, x) {
            return v;
        }
        self.inst_pi_miss(p_val, c, x, h)
    }

    #[inline(never)]
    pub(crate) fn inst_pi_const_miss(&mut self, p_val: ValId, c: Clo) -> ValId {
        let v = vtry!(self.inst_clo_raw(c, DUMMY_VAL));
        if !self.deriving || !is_open(p_val) {
            self.s.bank.set_whnf_core(p_val, v);
        }
        v
    }

    #[inline(never)]
    pub(crate) fn inst_pi_miss(&mut self, p_val: ValId, c: Clo, x: ValId, h: u64) -> ValId {
        let v = vtry!(self.inst_clo_raw(c, x));
        if !self.deriving || !is_open(p_val | x) {
            self.s.put_inst_pi(h, p_val, x, v);
        }
        v
    }
}

use crate::nbe::val::is_open;
