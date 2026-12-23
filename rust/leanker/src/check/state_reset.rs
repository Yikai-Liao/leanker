// SPDX-License-Identifier: BSD-2-Clause

//! State reset operations over shared session state.

use stria::{FlatMap, hash_u64_pair};

use crate::expr::{DUMMY_VAL, NONE, OpenPinMark, SORT1_VAL, ValId, ValTier, ValueBank};
use crate::nbe::{LevelSubTable, clear_const_level_slices, reset_level_subs};
use crate::perf::TcCounters;
use crate::syntax::{LEVEL_ONE, LEVEL_ZERO, LevelBank, LevelScratch, reset_level_scratch};
use stria::{EpochCache, IdTable, WordMap};

use crate::check::state::{
    APP_MEMO_CAP, DNode, MONO_CONST_CAP, MonoConstSlot, OpenAppSlot, SEEN_PI_MASK, SEEN_PI_WORDS,
    SavedTcState, remap_open_template,
};
impl SavedTcState {
    pub(crate) fn new(base_levels: &LevelBank) -> Self {
        let mut s = Self {
            bank: ValueBank::new(),
            level_scratch: LevelScratch::new(base_levels),
            subs: LevelSubTable::new(),
            it: [
                [512, 1_024, 128].map(IdTable::with_capacity),
                [512, 1_024, 128].map(IdTable::with_capacity),
            ],
            wm: [1_024, 1_024, 128].map(WordMap::with_capacity),
            wm64: [512, 256, 128].map(WordMap::with_capacity),
            wm64_1_keys: Vec::with_capacity(128),
            verdicts: [WordMap::with_capacity(512), WordMap::with_capacity(512)],
            rec_rules: FlatMap::with_capacity(128),
            ec2: [4_096, 2_048, 4_096, 2_048].map(EpochCache::with_capacity),
            ec_open: core::array::from_fn(|_| EpochCache::with_capacity(512)),
            app_memo: vec![OpenAppSlot::EMPTY; APP_MEMO_CAP],
            mono_consts: vec![MonoConstSlot::EMPTY; MONO_CONST_CAP],
            seen_pi: [0u64; SEEN_PI_WORDS],
            prunes: EpochCache::with_capacity(1_024),
            checked_lam: EpochCache::with_capacity(2_048),
            drules: Vec::new(),
            dnodes: Vec::new(),
            dbranches: Vec::new(),
            dnodes_pinned: 0,
            open_pin: OpenPinMark::default(),
            zeta_memo: [WordMap::new(), WordMap::new()],
            fvar_decls: Vec::new(),
            fvar_base: 0,
            next_local_uid: 1,
            derivations: 0,
            last_ceiling: 0,
            last_prims: (false, false),
            had_local_consts: false,
            tainted: false,
            sealed_plans: None,
            counters: TcCounters::default(),
            #[cfg(feature = "tc-stats")]
            bank_stats: crate::perf::BankStats::default(),
        };
        s.seed();
        s
    }

    pub(crate) fn seed(&mut self) {
        for (l, id) in [(LEVEL_ZERO, DUMMY_VAL), (LEVEL_ONE, SORT1_VAL)] {
            self.it[0][0].insert_unique(hash_u64_pair((l as u64) << 32, 0), id);
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn compact_dnodes_open(&mut self) {
        let mut dst_tier = ValTier::default();
        let mut dst_locals = Vec::new();
        let mut vmap = vec![NONE; self.bank.tiers[1].raws.len()];
        let mut emap = vec![NONE; self.bank.tiers[1].venvs.len()];
        let mut lmap = vec![NONE; self.bank.locals.len()];
        for nd in &mut self.dnodes {
            if let DNode::Leaf(r) = *nd {
                *nd = DNode::Leaf(remap_open_template(
                    &self.bank,
                    &mut dst_tier,
                    &mut dst_locals,
                    &mut vmap,
                    &mut emap,
                    &mut lmap,
                    r,
                ));
            }
        }
        self.bank.tiers[1] = dst_tier;
        self.bank.locals = dst_locals;
        self.open_pin = self.bank.open_mark();
        self.dnodes_pinned = self.dnodes.len();
    }

    pub(crate) fn reset_open(&mut self) {
        (self.fvar_base, self.next_local_uid, self.derivations) = (0, 1, 0);
        self.had_local_consts = false;
        self.fvar_decls.clear();
        if self.dnodes.is_empty() {
            self.bank.reset_open();
            self.open_pin = OpenPinMark::default();
            self.dnodes_pinned = 0;
        } else if self.dnodes.len() == self.dnodes_pinned {
            self.bank.truncate_open(self.open_pin);
        } else {
            self.compact_dnodes_open();
        }
        clear_const_level_slices(&mut self.subs);
        for (t, k) in self.it[1].iter_mut().zip([16_384, 65_536, 4_096]) {
            t.clear_shrinking(k);
        }
        self.wm[2].clear_shrinking(2_048);
        self.verdicts[1].clear_shrinking(16_384);
        self.ec2[1].clear_shrinking(2_048);
        self.ec2[2].clear_shrinking(4_096);
        self.ec_open.iter_mut().for_each(|c| c.clear_shrinking(512));
        self.app_memo.fill(OpenAppSlot::EMPTY);
        self.prunes.clear_shrinking(1_024);
        self.checked_lam.clear_shrinking(2_048);
        self.zeta_memo.iter_mut().for_each(WordMap::clear);
    }

    pub(crate) fn reset_all(&mut self, base_levels: &LevelBank) {
        self.tainted = false;
        self.drules.clear();
        self.dnodes.clear();
        self.dbranches.clear();
        self.dnodes_pinned = 0;
        self.open_pin = OpenPinMark::default();
        self.wm64_1_keys.clear();
        self.wm64_1_keys.shrink_to(2_048);
        self.reset_open();
        self.bank.reset();
        reset_level_scratch(&mut self.level_scratch, base_levels);
        reset_level_subs(&mut self.subs);
        for (t, k) in self.it[0].iter_mut().zip([32_768, 131_072, 8_192]) {
            t.clear_shrinking(k);
        }
        for (m, k) in self.wm[..2].iter_mut().zip([65_536, 65_536]) {
            m.clear_shrinking(k);
        }
        for (m, k) in self.wm64.iter_mut().zip([8_192, 4_096, 1_024]) {
            m.clear_shrinking(k);
        }
        self.verdicts[0].clear_shrinking(16_384);
        self.rec_rules.clear();
        self.ec2[0].clear_shrinking(4_096);
        self.ec2[3].clear_shrinking(2_048);
        self.mono_consts.fill(MonoConstSlot::EMPTY);
        self.seen_pi.fill(0);
        self.seed();
    }

    pub(crate) fn finish_local_consts(&mut self) {
        if self.had_local_consts {
            #[cfg(feature = "tc-stats")]
            {
                self.bank_stats.verdict_clears += 1;
            }
            self.verdicts.iter_mut().for_each(WordMap::clear);
            self.ec_open.iter_mut().for_each(EpochCache::clear);
            self.app_memo.fill(OpenAppSlot::EMPTY);
            self.had_local_consts = false;
        }
    }

    #[inline(always)]
    pub(crate) fn should_fuse_pi(&mut self, p_val: ValId, x: ValId, h: u64) -> bool {
        if is_open(p_val | x) {
            return true;
        }
        let idx = (h as usize) & SEEN_PI_MASK;
        let bit = 1u64 << ((h >> 9) & 63);
        let prev = self.seen_pi[idx];
        if (prev & bit) == 0 {
            self.seen_pi[idx] = prev | bit;
            true
        } else {
            false
        }
    }

    pub(crate) fn open_used_bytes(&self) -> usize {
        let [_, it1] = &self.it;
        self.bank.open_used_bytes()
            + it1.iter().map(IdTable::allocated_bytes).sum::<usize>()
            + self.wm[2].allocated_bytes()
            + self.verdicts[1].allocated_bytes()
            + self.ec2[1].allocated_bytes()
            + self.ec2[2].allocated_bytes()
            + self
                .ec_open
                .iter()
                .map(EpochCache::allocated_bytes)
                .sum::<usize>()
            + self.prunes.allocated_bytes()
            + self.checked_lam.allocated_bytes()
    }

    pub(crate) fn closed_used_bytes(&self) -> usize {
        self.bank
            .used_bytes()
            .saturating_sub(self.bank.open_used_bytes())
            + self.level_scratch.allocated_bytes()
            + self.subs.allocated_bytes()
            + self.it[0]
                .iter()
                .map(IdTable::allocated_bytes)
                .sum::<usize>()
            + self.wm64_1_keys.capacity() * 8
            + self.wm[0].allocated_bytes()
            + self.wm[1].allocated_bytes()
            + self
                .wm64
                .iter()
                .map(WordMap::allocated_bytes)
                .sum::<usize>()
            + self.verdicts[0].allocated_bytes()
            + self.rec_rules.allocated_bytes()
            + self.ec2[0].allocated_bytes()
            + self.ec2[3].allocated_bytes()
            + self.app_memo.capacity() * core::mem::size_of::<OpenAppSlot>()
            + self.mono_consts.capacity() * core::mem::size_of::<MonoConstSlot>()
            + core::mem::size_of::<[u64; SEEN_PI_WORDS]>()
            + self.drules.capacity() * 8
            + self.dnodes.capacity() * 12
            + self.dbranches.capacity() * 20
    }

    pub(crate) fn approx_used_bytes(&self) -> usize {
        self.closed_used_bytes() + self.open_used_bytes()
    }
}

use crate::nbe::val::is_open;
