// SPDX-License-Identifier: BSD-2-Clause
//! Reachability, Cooper-Harvey-Kennedy dominators, SSA placement, and effect paths.
use super::cfg_ir::CfgRequest;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(super) struct Graph {
    pub(super) blocks: BTreeMap<u32, usize>,
    pub(super) nodes: BTreeMap<u32, usize>,
    pub(super) positions: BTreeMap<u32, (usize, usize)>,
    pub(super) rpo: Vec<usize>,
    idom: Vec<usize>,
}
impl Graph {
    pub(super) fn build(r: &CfgRequest) -> Result<Self, String> {
        if r.blocks.is_empty() || r.blocks.len() > 4096 || r.nodes.len() > 16384 {
            return Err("CFG size outside supported limits".into());
        }
        let mut blocks = BTreeMap::new();
        let mut nodes = BTreeMap::new();
        for (i, b) in r.blocks.iter().enumerate() {
            if b.id == u32::MAX || blocks.insert(b.id, i).is_some() {
                return Err("duplicate/reserved block id".into());
            }
            if b.nodes.is_empty() {
                return Err("empty block requires explicit terminator".into());
            }
        }
        for (i, n) in r.nodes.iter().enumerate() {
            if n.id == u32::MAX || nodes.insert(n.id, i).is_some() {
                return Err("duplicate/reserved SSA id".into());
            }
            if n.op >= 32 || n.val_rep >= 16 {
                return Err("unknown opcode or val_rep".into());
            }
        }
        let entry = *blocks.get(&r.entry_block).ok_or("dangling entry block")?;
        let mut preds = vec![Vec::new(); r.blocks.len()];
        let mut positions = BTreeMap::new();
        for (bi, b) in r.blocks.iter().enumerate() {
            let mut edges = BTreeSet::new();
            for target in &b.successors {
                let ti = *blocks.get(target).ok_or("dangling successor block")?;
                if !edges.insert(ti) {
                    return Err("duplicate successor edge".into());
                }
                preds[ti].push(bi);
            }
            for (ni, id) in b.nodes.iter().enumerate() {
                let n = &r.nodes[*nodes.get(id).ok_or("dangling block instruction")?];
                if positions.insert(*id, (bi, ni)).is_some() {
                    return Err("SSA node belongs to multiple positions".into());
                }
                let term = matches!(n.op, 23 | 24 | 28);
                if term != (ni + 1 == b.nodes.len()) {
                    return Err("missing or misplaced terminator".into());
                }
                if term {
                    let valid = match n.op {
                        23 => b.successors.len() == 2 && n.args.len() == 1,
                        24 => b.successors.len() <= 1 && n.args.is_empty(),
                        28 => b.successors.is_empty() && n.args.is_empty(),
                        _ => false,
                    };
                    if !valid || n.val_rep != 0 {
                        return Err("malformed control terminator".into());
                    }
                }
            }
        }
        if positions.len() != nodes.len() {
            return Err("unplaced SSA node".into());
        }
        if !preds[entry].is_empty() {
            return Err("entry block cannot have predecessors".into());
        }
        let mut seen = BTreeSet::from([entry]);
        let mut stack = vec![(entry, 0)];
        let mut postorder = Vec::new();
        while let Some((bi, edge)) = stack.last_mut() {
            if *edge < r.blocks[*bi].successors.len() {
                let next = blocks[&r.blocks[*bi].successors[*edge]];
                *edge += 1;
                if seen.insert(next) {
                    stack.push((next, 0));
                }
            } else {
                postorder.push(*bi);
                stack.pop();
            }
        }
        if seen.len() != r.blocks.len() {
            return Err("unreachable block".into());
        }
        postorder.reverse();
        let rpo = postorder;
        let mut rank = vec![0; r.blocks.len()];
        for (i, b) in rpo.iter().enumerate() {
            rank[*b] = i;
        }
        let mut idom = vec![usize::MAX; r.blocks.len()];
        idom[entry] = entry;
        let mut changed = true;
        while changed {
            changed = false;
            for b in rpo.iter().copied().skip(1) {
                let mut known = preds[b].iter().copied().filter(|p| idom[*p] != usize::MAX);
                let mut dom = known.next().ok_or("missing reachable dominator")?;
                for mut p in known {
                    while p != dom {
                        while rank[p] > rank[dom] {
                            p = idom[p];
                        }
                        while rank[dom] > rank[p] {
                            dom = idom[dom];
                        }
                    }
                }
                if idom[b] != dom {
                    idom[b] = dom;
                    changed = true;
                }
            }
        }
        let g = Self {
            blocks,
            nodes,
            positions,
            rpo,
            idom,
        };
        for n in &r.nodes {
            for operand in &n.args {
                if !g.positions.contains_key(operand) {
                    return Err("dangling SSA operand".into());
                }
                if !g.precedes(*operand, n.id) {
                    return Err(
                        "SSA operand does not dominate use; cyclic SSA requires an invariant"
                            .into(),
                    );
                }
                if matches!(r.nodes[g.nodes[operand]].val_rep, 0)
                    || r.nodes[g.nodes[operand]].op == 10
                {
                    return Err("void/guard used as SSA value".into());
                }
            }
        }
        Ok(g)
    }
    fn dominates(&self, a: usize, mut b: usize) -> bool {
        loop {
            if a == b {
                return true;
            }
            let parent = self.idom[b];
            if parent == b {
                return false;
            }
            b = parent;
        }
    }
    pub(super) fn precedes(&self, a: u32, b: u32) -> bool {
        let (ab, ai) = self.positions[&a];
        let (bb, bi) = self.positions[&b];
        if ab == bb {
            ai < bi
        } else {
            self.dominates(ab, bb)
        }
    }
}

pub(super) fn default_effect(op: u8) -> bool {
    matches!(op, 13 | 15 | 17 | 18 | 19 | 21 | 22 | 25 | 29 | 30 | 31)
}

/// Immutable effect summaries reused by all guard/hypothesis pairs.
/// Each source block starts at its exit. Reentering it refreshes the premise.
/// Dirty entries include loop backedges, so later iterations cannot reuse stale facts.
pub(super) struct EffectIndex {
    epochs: Vec<Vec<u32>>,
    dirty_entry: Vec<Vec<bool>>,
}
impl EffectIndex {
    pub(super) fn build(r: &CfgRequest, g: &Graph) -> Result<Self, String> {
        let count = r.blocks.len();
        let edges: usize = r.blocks.iter().map(|b| b.successors.len()).sum();
        // Bound preprocessing independently of guard count before allocating a matrix.
        if count.saturating_mul(count + edges) > 262_144 {
            return Err("effect summary work budget exceeded".into());
        }
        let epochs: Vec<Vec<u32>> = r
            .blocks
            .iter()
            .map(|b| {
                let mut prefix = vec![0];
                for id in &b.nodes {
                    let n = &r.nodes[g.nodes[id]];
                    prefix.push(
                        prefix.last().copied().unwrap_or(0)
                            + u32::from(n.effect_mask != 0 || default_effect(n.op)),
                    );
                }
                prefix
            })
            .collect();
        let successors: Vec<Vec<usize>> = r
            .blocks
            .iter()
            .map(|b| b.successors.iter().map(|id| g.blocks[id]).collect())
            .collect();
        let mut dirty_entry = vec![vec![false; count]; count];
        for (source, dirty_row) in dirty_entry.iter_mut().enumerate() {
            let mut seen = vec![[false; 2]; count];
            let mut queue = VecDeque::new();
            for next in &successors[source] {
                queue.push_back((*next, false));
            }
            while let Some((block, dirty)) = queue.pop_front() {
                if block == source || seen[block][usize::from(dirty)] {
                    continue;
                }
                seen[block][usize::from(dirty)] = true;
                dirty_row[block] |= dirty;
                let dirty = dirty || epochs[block].last().copied().unwrap_or(0) != 0;
                for next in &successors[block] {
                    queue.push_back((*next, dirty));
                }
            }
        }
        Ok(Self {
            epochs,
            dirty_entry,
        })
    }
    /// O(1) after dominance selection. Prefixes exclude the target instruction.
    pub(super) fn unclobbered(&self, g: &Graph, source: u32, target: u32) -> bool {
        let (sb, si) = g.positions[&source];
        let (tb, ti) = g.positions[&target];
        if sb == tb {
            si < ti && self.epochs[sb][si + 1] == self.epochs[tb][ti]
        } else {
            self.epochs[sb][si + 1] == *self.epochs[sb].last().unwrap_or(&0)
                && self.epochs[tb][ti] == 0
                && !self.dirty_entry[sb][tb]
        }
    }
}
