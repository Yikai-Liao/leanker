// SPDX-License-Identifier: BSD-2-Clause

//! Reusable checker value state and cache ownership.

use std::sync::Arc;
use stria::FlatMap;

use crate::nbe::val::{
    Clo, Head, NONE, OpenPinMark, VENV_FRAME, VT_LAM, VT_NEU, VT_PI, Val, ValBank, ValEnvId,
    ValEnvNode, ValId, ValRaw, ValTier, pack_u64,
};
use crate::nbe::{LevelSliceId, LevelSubTable};
use crate::perf::TcCounters;
use crate::syntax::expr::ExprId;
use crate::syntax::{LevelScratch, NameId};
use stria::{EpochCache, IdTable, WordMap};

use crate::syntax::theory::SealedPlans;
pub(crate) const HOT_NEVER: u32 = 1 << 30;
pub(crate) const HOT_RULE: u32 = 1 << 31;
pub(crate) const V_PFAIL: u8 = 16;

#[derive(Clone, Copy)]
pub(crate) enum DNode {
    Fail,
    Leaf(ValId),
    Split(u16, u32, u16),
}

pub(crate) const APP_MEMO_CAP: usize = 4_096;
pub(crate) const APP_MEMO_MASK: usize = APP_MEMO_CAP - 1;
pub(crate) const MONO_CONST_CAP: usize = 2_048;
pub(crate) const MONO_CONST_MASK: usize = MONO_CONST_CAP - 1;
pub(crate) const SEEN_PI_WORDS: usize = 512;
pub(crate) const SEEN_PI_MASK: usize = SEEN_PI_WORDS - 1;

#[derive(Clone, Copy)]
pub(crate) struct MonoConstSlot {
    pub(crate) cname: u32,
    pub(crate) head_val: u32,
    pub(crate) ty_val: u32,
}

impl MonoConstSlot {
    pub(crate) const EMPTY: Self = Self {
        cname: u32::MAX,
        head_val: NONE,
        ty_val: NONE,
    };
}

#[derive(Clone, Copy)]
pub(crate) struct OpenAppSlot {
    pub(crate) expr_id: u32,
    pub(crate) sub: u32,
    pub(crate) val_env: u32,
    pub(crate) val: u32,
    pub(crate) ty_env: u32,
    pub(crate) ty_enc: u32,
}

impl OpenAppSlot {
    pub(crate) const EMPTY: Self = Self {
        expr_id: u32::MAX,
        sub: 0,
        val_env: 0,
        val: NONE,
        ty_env: 0,
        ty_enc: NONE,
    };
}

pub(crate) struct SavedTcState {
    pub(crate) bank: ValBank,
    pub(crate) level_scratch: LevelScratch,
    pub(crate) subs: LevelSubTable,
    pub(crate) it: [[IdTable; 3]; 2],
    pub(crate) wm: [WordMap<u32>; 3],
    pub(crate) wm64: [WordMap<u64>; 3],
    pub(crate) wm64_1_keys: Vec<u64>,
    pub(crate) verdicts: [WordMap<u8>; 2],
    pub(crate) rec_rules: FlatMap<(NameId, u32, LevelSliceId), ValId>,
    pub(crate) ec2: [EpochCache<[u32; 2], u32>; 4],
    pub(crate) ec_open: [EpochCache<u64, u32>; 2],
    pub(crate) app_memo: Vec<OpenAppSlot>,
    pub(crate) mono_consts: Vec<MonoConstSlot>,
    pub(crate) seen_pi: [u64; SEEN_PI_WORDS],
    pub(crate) prunes: EpochCache<(ValEnvId, u64), ValEnvId>,
    pub(crate) checked_lam: EpochCache<[u32; 4], bool>,
    pub(crate) drules: Vec<(u16, u32)>,
    pub(crate) dnodes: Vec<DNode>,
    pub(crate) dbranches: Vec<(NameId, LevelSliceId, u16, u16, u32)>,
    pub(crate) dnodes_pinned: usize,
    pub(crate) open_pin: OpenPinMark,
    pub(crate) zeta_memo: [WordMap<u32>; 2],
    pub(crate) fvar_decls: Vec<(ExprId, Option<ExprId>, ValId)>,
    pub(crate) fvar_base: u32,
    pub(crate) next_local_uid: u32,
    pub(crate) derivations: u32,
    pub(crate) last_ceiling: u32,
    pub(crate) last_prims: (bool, bool),
    pub(crate) had_local_consts: bool,
    pub(crate) tainted: bool,
    pub(crate) sealed_plans: Option<Arc<SealedPlans>>,
    pub(crate) counters: TcCounters,
    #[cfg(feature = "tc-stats")]
    pub(crate) bank_stats: crate::perf::BankStats,
}

pub(crate) fn remap_open_venv(
    bank: &ValBank,
    dst: &mut ValTier,
    dst_locals: &mut Vec<(u32, ValId, ValId)>,
    vmap: &mut [u32],
    emap: &mut [u32],
    lmap: &mut [u32],
    env: ValEnvId,
) -> ValEnvId {
    if !is_open(env) {
        return env;
    }
    let (_, idx) = tier_index(env);
    if emap[idx] != NONE {
        return emap[idx];
    }
    let ValEnvNode(a, b, base, meta) = bank.tiers[1].venvs[idx];
    let raw = if (meta & VENV_FRAME) != 0 {
        let mut vals = Vec::with_capacity(b as usize);
        for &v in &bank.tiers[1].frames_buf[a as usize..(a + b) as usize] {
            vals.push(remap_open_template(
                bank, dst, dst_locals, vmap, emap, lmap, v,
            ));
        }
        let st = dst.frames_buf.len() as u32;
        dst.frames_buf.extend_from_slice(&vals);
        let id = dst.venvs.len() as u32;
        dst.venvs.push(ValEnvNode(st, b, 0, VENV_FRAME));
        id
    } else {
        let nv = remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, a);
        let nt = remap_open_venv(bank, dst, dst_locals, vmap, emap, lmap, b);
        let nb = if base == 0 {
            0
        } else {
            remap_open_venv(bank, dst, dst_locals, vmap, emap, lmap, base)
        };
        let id = dst.venvs.len() as u32;
        dst.venvs.push(ValEnvNode(nv, nt, nb, meta));
        id
    };
    let out = raw | open_tag(true);
    emap[idx] = out;
    out
}

pub(crate) fn remap_open_template(
    bank: &ValBank,
    dst: &mut ValTier,
    dst_locals: &mut Vec<(u32, ValId, ValId)>,
    vmap: &mut [u32],
    emap: &mut [u32],
    lmap: &mut [u32],
    v: ValId,
) -> ValId {
    if !is_open(v) {
        return v;
    }
    let (_, idx) = tier_index(v);
    if vmap[idx] != NONE {
        return vmap[idx];
    }
    let raw = match bank.decode(v) {
        Val::Pi(dom, clo) => {
            let nd = remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, dom);
            let ne = remap_open_venv(bank, dst, dst_locals, vmap, emap, lmap, clo.env);
            dst.push_raw(ValRaw::binder(VT_PI, nd, Clo { env: ne, ..clo }))
        }
        Val::Lam(de, clo) => {
            let ne = remap_open_venv(bank, dst, dst_locals, vmap, emap, lmap, clo.env);
            dst.push_raw(ValRaw::binder(VT_LAM, de, Clo { env: ne, ..clo }))
        }
        Val::Neu(head, st, len) => {
            let nhead = match head {
                Head::Const(c, ls) => Head::Const(c, ls),
                Head::Proj(s, i, x) => {
                    let nx = remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, x);
                    Head::Proj(s, i, nx)
                }
                Head::Local(li) => {
                    let nli = if lmap[li as usize] != NONE {
                        lmap[li as usize]
                    } else {
                        let (uid, ty, lv) = bank.locals[li as usize];
                        let nty = remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, ty);
                        let nlv = if lv == NONE {
                            NONE
                        } else {
                            remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, lv)
                        };
                        let id = dst_locals.len() as u32;
                        dst_locals.push((uid, nty, nlv));
                        lmap[li as usize] = id;
                        id
                    };
                    Head::Local(nli)
                }
            };
            let n = len as usize;
            let nst = if n == 0 {
                open_tag(true)
            } else {
                let mut args = Vec::with_capacity(n);
                for &a in bank.spine(st, len) {
                    args.push(remap_open_template(
                        bank, dst, dst_locals, vmap, emap, lmap, a,
                    ));
                }
                let s = dst.spines.len() as u32;
                dst.spines.extend_from_slice(&args);
                s | open_tag(true)
            };
            let lbits = (n as u64) << 5;
            let enc = match nhead {
                Head::Local(li) => ValRaw([((li as u64) << 32) | lbits | VT_NEU, nst as u64]),
                Head::Const(c, ls) => {
                    ValRaw([((c as u64) << 32) | lbits | 8 | VT_NEU, pack_u64(ls, nst)])
                }
                Head::Proj(s, i, x) => {
                    let pid = dst.projs.len() as u64;
                    dst.projs.push((s, i, x));
                    ValRaw([(pid << 32) | lbits | 16 | VT_NEU, nst as u64])
                }
            };
            dst.push_raw(enc)
        }
        _ => return v,
    };
    let out = raw | open_tag(true);
    vmap[idx] = out;
    out
}

use crate::nbe::val::{is_open, open_tag, tier_index};
