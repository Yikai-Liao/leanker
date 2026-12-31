// SPDX-License-Identifier: BSD-2-Clause

//! Value env operations over shared session state.

use stria::hash_u64_pair;

use crate::nbe::val::{DUMMY_VAL, EMPTY_VENV, VENV_FRAME, ValEnvId, ValEnvNode, ValId};
use stria::{hash_u32_pair_slices, hash_u32x2};

use crate::check::state::SavedTcState;
impl SavedTcState {
    #[inline(always)]
    pub(crate) fn push_env(&mut self, env: ValEnvId, v: ValId) -> ValEnvId {
        let open = is_open(env | v);
        let slot = if open { 2 } else { 0 };
        let (key, h) = ([env, v], hash_u32x2(env, v));
        if let Some(id) = self.ec2[slot].get_with_hash(h, key) {
            return id;
        }
        self.push_env_miss(env, v, open, slot, h)
    }

    #[inline(never)]
    pub(crate) fn push_env_miss(
        &mut self,
        env: ValEnvId,
        v: ValId,
        open: bool,
        slot: usize,
        h: u64,
    ) -> ValEnvId {
        let ValEnvNode(_, _, nbase, meta) = self.bank.venv_node(env);
        let (base, depth) = if (meta & VENV_FRAME) == 0 && (meta & 0xFFFF) != 0 {
            (nbase, (meta & 0xFFFF) as u16)
        } else {
            (env, 0)
        };
        let id = if depth >= 64 {
            let mut vals = Vec::with_capacity(self.bank.env_size(env) + 1);
            vals.push(v);
            let mut cur = env;
            while cur != EMPTY_VENV {
                let ValEnvNode(a, b, _, cm) = self.bank.venv_node(cur);
                if (cm & VENV_FRAME) != 0 {
                    vals.extend_from_slice(self.bank.frame_slice(cur, a, b));
                    break;
                }
                vals.push(a);
                cur = b;
            }
            self.mk_frame_in(&vals, open)
        } else {
            let t = usize::from(open);
            let raw = self.bank.tiers[t].venvs.len() as u32;
            self.bank.tiers[t]
                .venvs
                .push(ValEnvNode(v, env, base, (depth + 1) as u32));
            raw | open_tag(open)
        };
        self.ec2[slot].insert_with_hash(h, [env, v], id);
        id
    }

    pub(crate) fn mk_frame_in(&mut self, vals: &[ValId], open: bool) -> ValEnvId {
        if vals.is_empty() {
            return EMPTY_VENV;
        }
        let t = usize::from(open);
        let raw = self.it[t][2].intern_in(
            &mut self.bank.tiers[t],
            hash_u32_pair_slices(30, vals, &[]),
            |tier, id| {
                let ValEnvNode(a, len, _, m) = tier.venvs[id as usize];
                (m & VENV_FRAME) != 0 && &tier.frames_buf[a as usize..(a + len) as usize] == vals
            },
            |tier| {
                let st = tier.frames_buf.len() as u32;
                tier.frames_buf.extend_from_slice(vals);
                let id = tier.venvs.len() as u32;
                tier.venvs
                    .push(ValEnvNode(st, vals.len() as u32, 0, VENV_FRAME));
                id
            },
        );
        raw | open_tag(open)
    }

    pub(crate) fn trim_env(&mut self, env: ValEnvId, w0: u32, mask: u64) -> Option<ValEnvId> {
        if (w0 >> 8) == 0 || mask == 0 {
            return Some(EMPTY_VENV);
        }
        if mask == u64::MAX {
            return Some(env);
        }
        if mask == 1 {
            let v0 = self.bank.venv_get(env, 0)?;
            return Some(self.push_env(EMPTY_VENV, v0));
        }
        let n = (64 - mask.leading_zeros()) as usize;
        if mask.count_ones() as usize == n
            && self.bank.env_size(env) == n
            && (self.bank.venv_node(env).3 & 0xFFFF) <= 8
        {
            return Some(env);
        }
        let h = hash_u64_pair(env as u64, mask);
        if let Some(id) = self.prunes.get_with_hash(h, (env, mask)) {
            return Some(id);
        }
        let (mut buf, mut open, mut rem, mut cur, mut at) = ([DUMMY_VAL; 64], false, mask, env, 0);
        while rem != 0 {
            let bit = rem.trailing_zeros();
            rem &= rem - 1;
            let v = self.bank.adv_venv(&mut cur, &mut at, bit)?;
            buf[bit as usize] = v;
            open |= is_open(v);
        }
        let framed = self.mk_frame_in(&buf[..n], open);
        self.prunes.insert_with_hash(h, (env, mask), framed);
        Some(framed)
    }

    pub(crate) fn env_projects(&self, a: ValEnvId, b: ValEnvId, mask: u64) -> Option<bool> {
        if a == b || mask == 0 {
            return Some(true);
        }
        if mask == u64::MAX {
            return None;
        }
        if (mask & 1) == 0 {
            let (na, nb) = (self.bank.venv_node(a), self.bank.venv_node(b));
            if ((na.3 | nb.3) & VENV_FRAME) == 0
                && (na.3 & 0xFFFF) != 0
                && (nb.3 & 0xFFFF) != 0
                && na.1 == nb.1
            {
                return Some(true);
            }
        }
        if (mask & (mask - 1)) == 0 {
            let i = mask.trailing_zeros();
            return Some(self.bank.venv_get(a, i) == self.bank.venv_get(b, i));
        }
        let (mut rem, mut ca, mut aa, mut cb, mut ab) = (mask, a, 0u32, b, 0u32);
        while rem != 0 {
            if ca == cb && aa == ab {
                return Some(true);
            }
            let bit = rem.trailing_zeros();
            rem &= rem - 1;
            if self.bank.adv_venv(&mut ca, &mut aa, bit)
                != self.bank.adv_venv(&mut cb, &mut ab, bit)
            {
                return Some(false);
            }
        }
        Some(true)
    }
}

use crate::nbe::val::{is_open, open_tag};
