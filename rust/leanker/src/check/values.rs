// SPDX-License-Identifier: BSD-2-Clause

//! Values operations over shared session state.

use stria::hash_u64_pair;

use crate::nbe::val::VT_SORT;
use crate::nbe::val::{
    DUMMY_VAL, NAT0_VAL, NONE, SMALL_NAT_CAP, SORT1_VAL, VT_NATB, VT_NATS, VT_NEU, ValId, ValRaw,
    pack_u64,
};
use crate::nbe::{
    EMPTY_LEVELS, ID_LEVEL_SUB, LevelSliceId, LevelSubId, apply_level_sub, intern_level_1,
    probe_const_level_slice, subst_const_level_slice,
};
use crate::syntax::NatLit;
use crate::syntax::expr::BankSlice;
use crate::syntax::expr::{ExprBank, ExprId};
use crate::syntax::expr::{ExprEntry, FLAG_HAS_LEVEL_PARAM};
use crate::syntax::{LEVEL_ONE, LEVEL_ZERO, LevelBank, LevelId};
use stria::{hash_u32x2, mix64};

use crate::check::state::SavedTcState;
impl SavedTcState {
    pub(crate) fn hc_intern(&mut self, v: ValRaw, open: bool) -> ValId {
        let t = usize::from(open);
        let h = hash_u64_pair(v.0[0], v.0[1]);
        let raw = self.it[t][0].intern_in(
            &mut self.bank.tiers[t],
            h,
            |tier, id| tier.raws[id as usize] == v,
            |tier| tier.push_raw(v),
        );
        raw | open_tag(open)
    }

    #[inline(always)]
    pub(crate) fn mk_sort(&mut self, l: LevelId) -> ValId {
        match l {
            LEVEL_ZERO => DUMMY_VAL,
            LEVEL_ONE => SORT1_VAL,
            _ => self.hc_intern(ValRaw([(l as u64) << 32, 0]), false),
        }
    }

    #[inline(always)]
    pub(crate) fn mk_nat_u64(&mut self, n: u64) -> ValId {
        if n < SMALL_NAT_CAP {
            NAT0_VAL + n as u32
        } else {
            self.hc_intern(ValRaw([VT_NATS, n]), false)
        }
    }
    pub(crate) fn mk_nat(&mut self, n: NatLit) -> ValId {
        match n {
            NatLit::Small(v) => self.mk_nat_u64(v),
            big => {
                let ni = self.bank.nats.len() as u32;
                self.bank.nats.push(big);
                self.bank
                    .push_val(ValRaw([((ni as u64) << 32) | VT_NATB, 0]), false)
            }
        }
    }
    pub(crate) fn mk_local_raw(&mut self, uid: u32, ty: ValId, let_val: ValId) -> ValId {
        let li = self.bank.locals.len() as u32;
        self.bank.locals.push((uid, ty, let_val));
        let v = self
            .bank
            .push_val(ValRaw([((li as u64) << 32) | VT_NEU, 0]), true);
        if let_val == NONE && (self.bank.raw(ty).0[0] & 7) == VT_SORT {
            let fp = (mix64(0xD1B5_4A32_D192_ED03 ^ (uid as u64)) as u32) | 1;
            self.bank.set_rigid_fp(v, fp);
        }
        v
    }
    pub(crate) fn conv_local(&mut self, depth: u32, dom: ValId) -> ValId {
        let key = pack_u64(depth, dom);
        let h = mix64(key);
        if let Some(&v) = self.wm[2].get_with_hash(h, key) {
            return v;
        }
        let uid = self.next_local_uid;
        self.next_local_uid += 1;
        let v = self.mk_local_raw(uid, dom, NONE);
        self.wm[2].insert_with_hash(h, key, v);
        v
    }

    #[inline(always)]
    pub(crate) fn const_lslice(
        &mut self,
        exprs: &ExprBank,
        base_levels: &LevelBank,
        sub: LevelSubId,
        cur: ExprId,
        ce: ExprEntry,
    ) -> LevelSliceId {
        if ce.w3 == 0 {
            return EMPTY_LEVELS;
        }
        let eff = if (ce.w0 & ((FLAG_HAS_LEVEL_PARAM as u32) << 4)) != 0 {
            sub
        } else {
            ID_LEVEL_SUB
        };
        if ce.w3 == 1 {
            let u = exprs.level_at(ce.w2);
            let l = if eff == ID_LEVEL_SUB {
                u
            } else {
                apply_level_sub(
                    &mut self.subs,
                    &mut (base_levels, &mut self.level_scratch),
                    eff,
                    u,
                )
            };
            return intern_level_1(&mut self.subs, l);
        }
        let h = hash_u32x2(cur, eff);
        if let Some(ls) = probe_const_level_slice(&self.subs, h, cur, eff) {
            return ls;
        }
        self.const_lslice_many(exprs, base_levels, (h, eff, cur), ce.w2, ce.w3)
    }

    #[inline(never)]
    pub(crate) fn const_lslice_many(
        &mut self,
        exprs: &ExprBank,
        base_levels: &LevelBank,
        (h, eff, cur): (u64, LevelSubId, ExprId),
        w2: u32,
        w3: u32,
    ) -> LevelSliceId {
        let raw = exprs.level_slice(BankSlice::from_raw(w2, w3));
        subst_const_level_slice(
            &mut self.subs,
            &mut (base_levels, &mut self.level_scratch),
            (h, eff, cur),
            raw,
        )
    }
}

use crate::nbe::val::open_tag;
