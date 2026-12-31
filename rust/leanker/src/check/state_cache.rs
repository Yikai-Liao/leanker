// SPDX-License-Identifier: BSD-2-Clause

//! State cache operations over shared session state.

use crate::nbe::val::{SENTINEL_VALS, VT_LAM, ValId, pack_sym};
use crate::syntax::expr::ExprBank;
use crate::syntax::sync_level_scratch_base;
use stria::mix64;

use crate::syntax::theory::Environment;

use crate::check::state::{DNode, OpenAppSlot, SavedTcState};
impl SavedTcState {
    #[inline(always)]
    pub(crate) fn get_inst_pi(&self, h: u64, p_val: ValId, x: ValId) -> Option<ValId> {
        let slot = if !is_open(p_val | x) { 3 } else { 1 };
        self.ec2[slot].get_with_hash(h, [p_val, x])
    }

    #[inline(always)]
    pub(crate) fn put_inst_pi(&mut self, h: u64, p_val: ValId, x: ValId, v: ValId) {
        let open_key = is_open(p_val | x);
        if !open_key && is_open(v) {
            return;
        }
        let slot = if open_key { 1 } else { 3 };
        self.ec2[slot].insert_with_hash(h, [p_val, x], v);
    }

    #[inline(always)]
    pub(crate) fn lookup_verdict(&self, t: ValId, s: ValId, typed: bool) -> Option<bool> {
        let tier = usize::from(is_open(t | s));
        let key = pack_sym(t, s);
        let b = *self.verdicts[tier].get_with_hash(mix64(key), key)?;
        let (tb, fb) = if typed { (1 | 2, 4) } else { (2, 4 | 8) };
        if (b & tb) != 0 {
            Some(true)
        } else if (b & fb) != 0 {
            Some(false)
        } else {
            None
        }
    }
    pub(crate) fn record_verdict(
        &mut self,
        deriving: bool,
        t: ValId,
        s: ValId,
        typed: bool,
        eq: bool,
    ) {
        if !eq
            && (deriving
                || (self.bank.raw(t).0[0] & 7) == VT_LAM
                || (self.bank.raw(s).0[0] & 7) == VT_LAM)
        {
            return;
        }
        let bits = match (typed, eq) {
            (true, true) => 1u8,
            (false, true) => 3u8,
            (true, false) => 12u8,
            (false, false) => 8u8,
        };
        let tier = usize::from(is_open(t | s));
        let key = pack_sym(t, s);
        *self.verdicts[tier].get_or_insert_with_hash(mix64(key), key, || 0) |= bits;
    }

    pub(crate) fn push_dleaf(&mut self, r: ValId) -> u32 {
        let mut cnt = 0usize;
        let nd = if self.bank.template_size(r, &mut cnt) > 256 {
            DNode::Fail
        } else {
            DNode::Leaf(r)
        };
        let id = self.dnodes.len() as u32;
        self.dnodes.push(nd);
        id
    }

    pub(crate) fn flush_fvars(&mut self, env: &Environment) {
        if !self.fvar_decls.is_empty() {
            self.fvar_base = self.fvar_base.saturating_add(self.fvar_decls.len() as u32);
            self.fvar_decls.clear();
            self.app_memo.fill(OpenAppSlot::EMPTY);
        }
        let prims = (env.nat_verified, env.bool_verified);
        if self.tainted || self.last_prims != prims || self.fvar_base >= (1 << 29) {
            self.reset_all(&env.levels);
            self.last_prims = prims;
        }
    }

    pub(crate) fn sync_session(
        &mut self,
        env: &Environment,
        exprs: &mut ExprBank,
        order_ceiling: u32,
    ) -> bool {
        self.derivations = 0;
        self.flush_fvars(env);
        let lvl_diverged = sync_level_scratch_base(&env.levels, &mut self.level_scratch);
        let (closed_b, open_b) = (self.closed_used_bytes(), self.open_used_bytes());
        let total_b = closed_b + open_b;
        let ovl_over = exprs.has_base() && exprs.overlay_bytes() >= OPEN_QUOTA_BYTES;
        let tier1_over = self.bank.tiers[1].raws.len() > 8_192 && open_b >= OPEN_QUOTA_BYTES;
        let tot_over = self.bank.tiers[1].raws.len() > 8_192 && total_b >= WORKER_QUOTA_BYTES;
        let uid_over = self.next_local_uid >= (1 << 29);
        let over_open = ovl_over || tier1_over || tot_over || uid_over;
        let non_mono_reset = lvl_diverged
            || (order_ceiling < self.last_ceiling
                && env.sealed_plans.as_deref().is_none_or(|p| {
                    order_ceiling < p.pin_ceiling || self.last_ceiling < p.pin_ceiling
                }));
        if non_mono_reset {
            if exprs.has_base() {
                exprs.reset_worker_overlay();
            }
            self.reset_all(&env.levels);
            self.last_prims = (env.nat_verified, env.bool_verified);
        } else if over_open {
            if exprs.has_base() {
                exprs.reset_worker_overlay();
            }
            self.reset_open();
            self.last_prims = (env.nat_verified, env.bool_verified);
        }
        pub(crate) const CLOSED_QUOTA_BYTES: usize = WORKER_QUOTA_BYTES - 4 * 1024 * 1024;

        let over_closed = self.bank.tiers[0].raws.len() > SENTINEL_VALS + 32_768
            && closed_b >= CLOSED_QUOTA_BYTES;
        if over_closed {
            if exprs.has_base() {
                exprs.reset_worker_overlay();
            }
            self.reset_all(&env.levels);
            self.last_prims = (env.nat_verified, env.bool_verified);
        }
        self.sealed_plans = env.sealed_plans.clone();
        self.last_ceiling = order_ceiling;
        over_open || over_closed
    }
}

use crate::check::session::{OPEN_QUOTA_BYTES, WORKER_QUOTA_BYTES};

use crate::nbe::val::is_open;
