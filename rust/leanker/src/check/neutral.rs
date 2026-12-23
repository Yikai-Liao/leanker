// SPDX-License-Identifier: BSD-2-Clause

//! Neutral operations over shared session state.

use stria::hash_u64_pair;

use crate::expr::{Head, IDX_MASK, NONE, VT_NEU, ValId, ValRaw, ValueBank, pack_u64};
use crate::nbe::{EMPTY_LEVELS, LevelSliceId};
use crate::syntax::NameId;
use stria::{hash_u32_pair_slices, mix64};

use crate::check::state::{MONO_CONST_MASK, MonoConstSlot, SavedTcState};
impl SavedTcState {
    #[cold]
    #[inline(never)]
    pub(crate) fn alloc_neu(
        b: &mut ValueBank,
        open: bool,
        head: Head,
        tw0: u64,
        st1: u32,
        len1: u32,
        sp2: &[ValId],
    ) -> u32 {
        let t = usize::from(open);
        let obit = open_tag(open);
        let n = len1 as usize + sp2.len();
        let st = if n == 0 {
            obit
        } else {
            let s = b.tiers[t].spines.len() as u32;
            if len1 != 0 {
                let t1 = ((st1 >> 30) & 1) as usize;
                let i1 = (st1 & IDX_MASK) as usize;
                if t1 == t {
                    b.tiers[t].spines.extend_from_within(i1..i1 + len1 as usize);
                } else {
                    let (lo, hi) = b.tiers.split_at_mut(1);
                    hi[0]
                        .spines
                        .extend_from_slice(&lo[0].spines[i1..i1 + len1 as usize]);
                }
            }
            b.tiers[t].spines.extend_from_slice(sp2);
            s | obit
        };
        let tier = &mut b.tiers[t];
        let enc = match head {
            Head::Local(_) => ValRaw([tw0, st as u64]),
            Head::Const(_, ls) => ValRaw([tw0, pack_u64(ls, st)]),
            Head::Proj(s, i, x) => {
                let pid = tier.projs.len() as u64;
                tier.projs.push((s, i, x));
                ValRaw([(pid << 32) | tw0, st as u64])
            }
        };
        tier.push_raw(enc)
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn alloc_neu_insert(
        &mut self,
        (open, tw0, h): (bool, u64, u64),
        head: Head,
        st1: u32,
        len1: u32,
        sp2: &[ValId],
    ) -> u32 {
        let t = usize::from(open);
        let n = len1 as usize + sp2.len();
        #[cfg(feature = "tc-stats")]
        {
            self.bank_stats.spine_words_copied += n as u64;
        }
        let id = Self::alloc_neu(&mut self.bank, open, head, tw0, st1, len1, sp2);
        let vid = id | open_tag(open);
        if let Head::Const(cname, _) = head
            && !self.had_local_consts
            && let Some(ref plans) = self.sealed_plans
            && let Some(&oid) = plans.name_to_order.get(cname as usize)
            && oid < self.last_ceiling
            && let Some(&ar) = plans.ind_total_arity.get(oid as usize)
            && ar as usize == n
        {
            let st = (self.bank.tiers[t].raws[id as usize].0[1] as u32) as usize;
            let mut rfp = mix64(0x94D0_49BB_1331_11EB ^ pack_u64(cname, n as u32));
            let mut all_rigid = true;
            for k in 0..n {
                let afp = self.bank.rigid_fp(self.bank.spine_at(st + k));
                if afp == 0 {
                    all_rigid = false;
                    break;
                }
                rfp = hash_u64_pair(rfp, u64::from(afp));
            }
            if all_rigid {
                self.bank.set_rigid_fp(vid, (rfp as u32) | 1);
            }
        }
        self.it[t][1].insert_unique(h, id);
        vid
    }

    #[inline(always)]
    pub(crate) fn neu_tw0_and_hash(
        head: Head,
        open_base: bool,
        s1: &[ValId],
        s2: &[ValId],
    ) -> (u64, bool, u64) {
        let (m, n) = (s1.len(), s1.len() + s2.len());
        let lbits = (n as u64) << 5;
        let (tw0, seed) = match head {
            Head::Local(li) => {
                let w = ((li as u64) << 32) | lbits | VT_NEU;
                (w, w)
            }
            Head::Const(c, ls) => {
                let w = ((c as u64) << 32) | lbits | 8 | VT_NEU;
                (w, w ^ ((ls as u64) << 19))
            }
            Head::Proj(s, i, x) => (
                lbits | 16 | VT_NEU,
                pack_u64(s, i) ^ ((x as u64) << 17) ^ lbits,
            ),
        };
        let (open, h) = if n <= 4 {
            let mut a = [0u32; 4];
            a[..m].copy_from_slice(s1);
            a[m..n].copy_from_slice(s2);
            let ob = open_base || is_open(a[0] | a[1] | a[2] | a[3]);
            let hv = match n {
                0 => mix64(seed),
                1 => hash_u64_pair(seed, a[0] as u64),
                2 => hash_u64_pair(seed, pack_u64(a[0], a[1])),
                3 => hash_u64_pair(hash_u64_pair(seed, pack_u64(a[0], a[1])), a[2] as u64),
                _ => hash_u64_pair(
                    hash_u64_pair(seed, pack_u64(a[0], a[1])),
                    pack_u64(a[2], a[3]),
                ),
            };
            (ob, hv)
        } else {
            (
                open_base || is_open(s2.iter().fold(0u32, |o, &x| o | x)),
                hash_u32_pair_slices(seed, s1, s2),
            )
        };
        (tw0, open, h)
    }

    pub(crate) fn mk_neu_core(
        &mut self,
        head: Head,
        open_base: bool,
        st1: u32,
        len1: u32,
        sp2: &[ValId],
    ) -> ValId {
        let (m, n) = (len1 as usize, len1 as usize + sp2.len());
        let s1 = if len1 == 0 {
            &[]
        } else {
            self.bank.spine(st1, len1)
        };
        let (tw0, open, h) = Self::neu_tw0_and_hash(head, open_base, s1, sp2);
        let t = usize::from(open);
        #[cfg(feature = "tc-stats")]
        {
            self.bank_stats.neu_probes[t] += 1;
        }
        let bank = &self.bank;
        let tier = &bank.tiers[t];
        if let Some(hit) = self.it[t][1].find_id(h, |sid| {
            let [w0, w1] = tier.raws[sid as usize].0;
            let h_ok = match head {
                Head::Local(_) => w0 == tw0,
                Head::Const(_, ls) => w0 == tw0 && (w1 >> 32) as u32 == ls,
                Head::Proj(s, i, x) => {
                    (w0 as u32) == (tw0 as u32) && tier.projs[(w0 >> 32) as usize] == (s, i, x)
                }
            };
            h_ok && if n == 0 {
                true
            } else if m == 0 {
                bank.spine(w1 as u32, n as u32) == sp2
            } else {
                let sl = bank.spine(w1 as u32, n as u32);
                &sl[..m] == bank.spine(st1, len1) && &sl[m..] == sp2
            }
        }) {
            #[cfg(feature = "tc-stats")]
            {
                self.bank_stats.neu_hits[t] += 1;
            }
            return hit | open_tag(open);
        }
        self.alloc_neu_insert((open, tw0, h), head, st1, len1, sp2)
    }
    pub(crate) fn mk_neu(&mut self, head: Head, args: &[ValId]) -> ValId {
        let ob = match head {
            Head::Local(_) => true,
            Head::Const(_, _) => false,
            Head::Proj(_, _, x) => is_open(x),
        };
        self.mk_neu_core(head, ob, 0, 0, args)
    }

    #[inline(always)]
    pub(crate) fn try_mono_const_ty(&self, cname: NameId) -> Option<ValId> {
        let slot = self.mono_consts[(cname as usize) & MONO_CONST_MASK];
        (slot.cname == cname && slot.ty_val != NONE).then_some(slot.ty_val)
    }

    #[inline(always)]
    pub(crate) fn put_mono_const_pair(&mut self, cname: NameId, hd: u32, ty: u32) {
        let slot = &mut self.mono_consts[(cname as usize) & MONO_CONST_MASK];
        if slot.cname == cname {
            if hd != NONE {
                slot.head_val = hd;
            }
            if ty != NONE {
                slot.ty_val = ty;
            }
        } else {
            *slot = MonoConstSlot {
                cname,
                head_val: hd,
                ty_val: ty,
            };
        }
    }

    #[inline(always)]
    pub(crate) fn mono_const_head(&mut self, cname: NameId) -> ValId {
        let idx = (cname as usize) & MONO_CONST_MASK;
        let slot = self.mono_consts[idx];
        if slot.cname == cname && slot.head_val != NONE {
            return slot.head_val;
        }
        self.mono_const_head_miss(cname, idx)
    }

    #[inline(never)]
    pub(crate) fn mono_const_head_miss(&mut self, cname: NameId, idx: usize) -> ValId {
        let key = pack_u64(cname, EMPTY_LEVELS);
        let h = mix64(key);
        if let Some(&w) = self.wm64[0].get_with_hash(h, key) {
            let (hd, ty) = ((w >> 32) as u32, w as u32);
            if hd != NONE {
                self.mono_consts[idx] = MonoConstSlot {
                    cname,
                    head_val: hd,
                    ty_val: ty,
                };
                return hd;
            }
        }
        let v = self.mk_neu(Head::Const(cname, EMPTY_LEVELS), &[]);
        let e = self.wm64[0].get_or_insert_with_hash(h, key, || u64::MAX);
        let ty = *e as u32;
        *e = pack_u64(v, ty);
        self.mono_consts[idx] = MonoConstSlot {
            cname,
            head_val: v,
            ty_val: ty,
        };
        v
    }

    #[inline(always)]
    pub(crate) fn mk_const_head(&mut self, cname: NameId, ls: LevelSliceId) -> ValId {
        if ls == EMPTY_LEVELS {
            return self.mono_const_head(cname);
        }
        self.poly_const_head(cname, ls)
    }

    #[inline(never)]
    pub(crate) fn poly_const_head(&mut self, cname: NameId, ls: LevelSliceId) -> ValId {
        let key = pack_u64(cname, ls);
        let h = mix64(key);
        if let Some(&w) = self.wm64[0].get_with_hash(h, key)
            && (w >> 32) as u32 != NONE
        {
            return (w >> 32) as u32;
        }
        let v = self.mk_neu(Head::Const(cname, ls), &[]);
        let e = self.wm64[0].get_or_insert_with_hash(h, key, || u64::MAX);
        *e = pack_u64(v, *e as u32);
        v
    }
}

use crate::nbe::val::{is_open, open_tag};
