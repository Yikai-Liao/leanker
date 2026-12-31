// SPDX-License-Identifier: BSD-2-Clause

//! Checker derive operations. Errors and resource limits retain the public checker contract.

use crate::check::state::{DNode, HOT_NEVER, HOT_RULE};
use crate::nbe::val::{DERIVE_UID_BIT, DUMMY_VAL, Head, NONE, Val, ValId};
use crate::syntax::expr::{ExprId, TAG_LAM};
use crate::syntax::theory::DeclKind;

use crate::check::context::{DeriveSlot, R, Stop, Subst, TypeChecker};

impl<'env> TypeChecker<'env> {
    #[cold]
    #[inline(never)]
    pub(crate) fn derive_rule(&mut self, f_val: ValId, body: ExprId) -> R<u32> {
        let (mut arity, mut cur) = (0usize, body);
        while (self.entry(cur).w0 & 0xF) as u8 == TAG_LAM {
            (arity, cur) = (arity + 1, self.entry(cur).w2);
        }
        if arity == 0 || arity > 16 || self.s.derivations >= 256 {
            return Ok(HOT_NEVER);
        }
        self.s.derivations += 1;
        let prev_fuel = self.get_fuel();
        let budget = prev_fuel.map_or(65_536, |f| f.min(65_536));
        self.deriving = true;
        self.set_fuel(Some(budget));
        let mut slots: Vec<DeriveSlot> = (0..arity)
            .map(|k| {
                let u = DERIVE_UID_BIT | (k as u32);
                (u, self.s.mk_local_raw(u, DUMMY_VAL, NONE), None)
            })
            .collect();
        let mark = (self.s.dnodes.len(), self.s.dbranches.len());
        let res = self.explore_derive(f_val, arity, &mut slots, 0, mark.0);
        let used = budget.saturating_sub(self.get_fuel().unwrap_or(0));
        self.deriving = false;
        self.set_fuel(prev_fuel.map(|f| f.saturating_sub(used)));
        match res {
            Ok(root) if !matches!(self.s.dnodes[root as usize], DNode::Fail) => {
                let rid = self.s.drules.len() as u32;
                self.s.drules.push((arity as u16, root));
                Ok(HOT_RULE | rid)
            }
            Err(Stop::Err)
                if self
                    .fail_msg
                    .as_ref()
                    .is_some_and(|e| e.message.contains("4 GiB")) =>
            {
                Err(Stop::Err)
            }
            _ => {
                self.fail_msg = None;
                self.s.dnodes.truncate(mark.0);
                self.s.dbranches.truncate(mark.1);
                Ok(HOT_NEVER)
            }
        }
    }

    pub(crate) fn resolve_slot(&mut self, slots: &[DeriveSlot], i: usize) -> R<ValId> {
        let Some((head, k, n)) = slots[i].2 else {
            return Ok(slots[i].1);
        };
        let mut vs = Vec::with_capacity(n);
        for j in k..k + n {
            vs.push(self.resolve_slot(slots, j)?);
        }
        self.apply(head, &vs)
    }

    pub(crate) fn explore_derive(
        &mut self,
        f_val: ValId,
        arity: usize,
        slots: &mut Vec<DeriveSlot>,
        depth: u32,
        base_nodes: usize,
    ) -> R<u32> {
        if self.s.dnodes.len() - base_nodes >= 64 {
            self.last_stop = Stop::Fuel;
            return Err(Stop::Fuel);
        }
        let mut args = [DUMMY_VAL; 16];
        for (i, slot) in args[..arity].iter_mut().enumerate() {
            *slot = self.resolve_slot(slots, i)?;
        }
        let app = self.apply(f_val, &args[..arity])?;
        let r = self.whnf_val(app)?;
        let mut split = None;
        if depth < 3 {
            let mut cur = r;
            for _ in 0..8 {
                match self.s.bank.decode(cur) {
                    Val::Neu(Head::Const(cname, ls), st, len) => {
                        let Some(DeclKind::Recursor {
                            all,
                            num_params,
                            num_indices,
                            num_motives,
                            num_minors,
                            ..
                        }) = self.lookup_const(cname).map(|i| &i.kind)
                        else {
                            break;
                        };
                        let midx =
                            (*num_params + *num_motives + *num_minors + *num_indices) as usize;
                        if all.len() != 1 || (len as usize) <= midx {
                            break;
                        }
                        let mw = self.whnf_val(self.s.bank.spine_at(st as usize + midx))?;
                        if let Val::Neu(Head::Local(li), _, 0) = self.s.bank.decode(mw)
                            && self.s.bank.locals[li as usize].2 == NONE
                        {
                            let uid = self.s.bank.locals[li as usize].0;
                            split = slots
                                .iter()
                                .position(|s| s.0 == uid && s.2.is_none())
                                .map(|i| (i, all[0], ls));
                            break;
                        }
                        cur = mw;
                    }
                    Val::Neu(Head::Proj(_, _, sv), _, _) => cur = self.whnf_val(sv)?,
                    _ => break,
                }
            }
        }
        let mut ctor_arities = [(0u32, 0usize); 8];
        let Some((slot_idx, cls, n_ctors)) = split.and_then(|(si, ind, rls)| {
            self.s
                .prep_derive_ctors(
                    self.env,
                    self.local_consts,
                    self.order_ceiling,
                    (ind, rls, slots.len()),
                    &mut ctor_arities,
                )
                .map(|(cls, nc)| (si, cls, nc))
        }) else {
            return Ok(self.s.push_dleaf(r));
        };
        let mut built = Vec::with_capacity(n_ctors);
        for &(c, n) in &ctor_arities[..n_ctors] {
            let k = slots.len();
            for j in 0..n {
                let u = DERIVE_UID_BIT | ((k + j) as u32);
                slots.push((u, self.s.mk_local_raw(u, DUMMY_VAL, NONE), None));
            }
            slots[slot_idx].2 = Some((self.s.mk_const_head(c, cls), k, n));
            let child = self.explore_derive(f_val, arity, slots, depth + 1, base_nodes)?;
            slots[slot_idx].2 = None;
            slots.truncate(k);
            built.push((c, cls, n as u16, k as u16, child));
        }
        let (bstart, blen) = (self.s.dbranches.len() as u32, built.len() as u16);
        self.s.dbranches.extend_from_slice(&built);
        let id = self.s.dnodes.len() as u32;
        self.s
            .dnodes
            .push(DNode::Split(slot_idx as u16, bstart, blen));
        Ok(id)
    }

    #[inline(never)]
    pub(crate) fn fire_rule(&mut self, rule_idx: u32, st: u32, len: u32) -> R<Option<ValId>> {
        let (arity, mut node) = self.s.drules[rule_idx as usize];
        let (ar, n) = (arity as usize, len as usize);
        if n < ar || ar > 64 {
            return Ok(None);
        }
        self.tick()?;
        let mut slot_vals = [DUMMY_VAL; 64];
        slot_vals[..ar].copy_from_slice(self.s.bank.spine(st, arity as u32));
        let extra = self
            .s
            .bank
            .spine(st + arity as u32, len - arity as u32)
            .to_vec();
        loop {
            match self.s.dnodes[node as usize] {
                DNode::Fail => return Ok(None),
                DNode::Leaf(r) => {
                    let v = self.run_zeta(Subst::Slots(&slot_vals), r)?;
                    return Ok(Some(if extra.is_empty() {
                        v
                    } else {
                        self.apply(v, &extra)?
                    }));
                }
                DNode::Split(slot, start, blen) => {
                    let w = self.whnf_unstr(slot_vals[slot as usize])?;
                    let Some(next) =
                        self.s
                            .step_dbranch(self.env, (start, blen), w, &mut slot_vals)
                    else {
                        return Ok(None);
                    };
                    node = next;
                }
            }
        }
    }
}
