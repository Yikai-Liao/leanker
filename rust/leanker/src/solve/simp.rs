// SPDX-License-Identifier: BSD-2-Clause

//! Certifying congruence-closure and equality rewriting solver (`lk.simp`).
//!
//! Uses `HashMap<ExprId, usize>` `O(1)` node indexing, DAG-memoized AST cost, and a bounded
//! union-find worklist congruence closure (never re-injecting newly constructed expressions during
//! saturation), extracting minimal `@Eq.refl` / `@Eq.symm` / `@Eq.trans` / `@congr` proof chains.

use std::collections::{HashMap, VecDeque};

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::level::{LevelArena, LevelId};
use crate::solve::{
    CongrSpec, HypEntry, SolveError, as_eq_open, lookup_const, mk_congr, mk_const_open, mk_eq_mp,
    mk_eq_mpr, mk_eq_refl, mk_eq_symm, mk_eq_trans, open_hyps,
};
use crate::tc::ScopedTcSession;

const MAX_ENODES: usize = 2048;

/// Certifies `goal_bvar` by congruence closure, quantified rewrite lemmas, and propositional rules.
pub fn prove_simp(
    tc: &mut ScopedTcSession<'_>,
    goal_bvar: ExprId,
    hyps: &[HypEntry],
    extra_lemmas: &[ExprId],
) -> Result<ExprId, SolveError> {
    let goal_open = tc.open_bvars(goal_bvar);
    let mut hyps_open = open_hyps(tc, hyps);
    for &lem_bvar in extra_lemmas {
        let lem_open = tc.open_bvars(lem_bvar);
        let lty = tc
            .infer_open(lem_open)
            .map_err(|e| SolveError::new(format!("simp lemma infer error: {e}")))?;
        hyps_open.push(HypEntry {
            name: None,
            expr: lem_open,
            ty: lty,
        });
    }
    let mut cost_memo = HashMap::new();
    let pf_open = solve_goal_open(tc, goal_open, &hyps_open, &mut cost_memo, 0)?;
    Ok(tc.close_to_bvars(pf_open))
}

fn solve_goal_open(
    tc: &mut ScopedTcSession<'_>,
    goal: ExprId,
    hyps: &[HypEntry],
    cost_memo: &mut HashMap<ExprId, u32>,
    depth: usize,
) -> Result<ExprId, SolveError> {
    if depth > 16 {
        return Err(SolveError::new("`lk.simp` exceeded goal recursion bound"));
    }

    // 1. Direct hypothesis match (including definitional equality & False elimination).
    for h in hyps.iter().rev() {
        if h.ty == goal || tc.is_def_eq_open(h.ty, goal).unwrap_or(false) {
            return Ok(h.expr);
        }
        if is_const_named(tc, h.ty, "False") {
            return mk_false_elim(tc, goal, h.expr);
        }
    }

    // 2. `True` goal -> `True.intro`.
    if is_const_named(tc, goal, "True") {
        return mk_const_open(tc, "True.intro", &[]);
    }

    // 3. `Pi` implication / universal goal -> introduce binder into `ScopedTcSession` and recurse.
    if let ExprKind::Pi(nm, bi, dom, body) = tc.tc.exprs.kind(goal) {
        let (fv, fv_e) = tc.push_binder_open(dom, None);
        let inst_body = tc.tc.exprs.instantiate1(body, fv_e);
        let body_open = tc.tc.exprs.materialize_subst(inst_body);
        let mut child_hyps = hyps.to_vec();
        child_hyps.push(HypEntry {
            name: Some(nm),
            expr: fv_e,
            ty: dom,
        });
        harvest_and_splits(tc, fv_e, dom, &mut child_hyps);
        let body_pf_res = solve_goal_open(tc, body_open, &child_hyps, cost_memo, depth + 1);
        tc.pop_binder();
        let body_pf_open = body_pf_res?;
        let abs_body = tc.tc.exprs.abstract_fvars(body_pf_open, &[fv]);
        let body_bvar = tc.tc.exprs.materialize_subst(abs_body);
        return Ok(tc.tc.exprs.mk_lam(nm, bi, dom, body_bvar));
    }

    // 4. `And(A, B)` goal -> `@And.intro(A, B, pf_a, pf_b)`.
    if let Some((a, b)) = match_bin_const(tc, goal, "And") {
        let pa = solve_goal_open(tc, a, hyps, cost_memo, depth + 1)?;
        let pb = solve_goal_open(tc, b, hyps, cost_memo, depth + 1)?;
        let intro = mk_const_open(tc, "And.intro", &[])?;
        return Ok(tc.tc.exprs.mk_app_many(intro, &[a, b, pa, pb]));
    }

    let mut expanded_hyps = hyps.to_vec();
    for h in hyps {
        harvest_and_splits(tc, h.expr, h.ty, &mut expanded_hyps);
    }

    // 5. Equality goal `@Eq.{u}(ty, lhs, rhs)` via congruence closure + quantified rewrites.
    if let Some((u, ty, lhs, rhs)) = as_eq_open(tc, goal) {
        if tc.is_def_eq_open(lhs, rhs).unwrap_or(false) {
            return mk_eq_refl(tc, u, ty, lhs);
        }
        let mut cc = CongrGraph::new();
        let l_id = cc.intern_dag(tc, lhs, cost_memo);
        let r_id = cc.intern_dag(tc, rhs, cost_memo);
        cc.ingest_hyps_and_rewrites(tc, &expanded_hyps, cost_memo);
        cc.saturate();
        if cc.find(l_id) == cc.find(r_id) {
            return cc.prove_equiv(tc, l_id, r_id, Some((u, ty)));
        }
        // Check if representative terms after rewriting are definitionally equal!
        let l_rep = cc.best_node(l_id);
        let r_rep = cc.best_node(r_id);
        let l_e = cc.nodes[l_rep];
        let r_e = cc.nodes[r_rep];
        if tc.is_def_eq_open(l_e, r_e).unwrap_or(false) {
            let p_l = cc.prove_equiv(tc, l_id, l_rep, Some((u, ty)))?;
            let p_mid = mk_eq_refl(tc, u, ty, l_e)?;
            let p_lr = mk_eq_trans(tc, u, ty, (lhs, l_e, r_e), p_l, p_mid)?;
            let p_r = cc.prove_equiv(tc, r_rep, r_id, Some((u, ty)))?;
            return mk_eq_trans(tc, u, ty, (lhs, r_e, rhs), p_lr, p_r);
        }
    }

    // 6. Propositional rewrite transport: saturate `goal` + hypotheses in `Prop` congruence closure.
    let mut cc = CongrGraph::new();
    let g_id = cc.intern_dag(tc, goal, cost_memo);
    cc.ingest_hyps_and_rewrites(tc, &expanded_hyps, cost_memo);
    cc.saturate();
    let one = tc.tc.levels.mk_succ(LevelArena::ZERO);
    let prop_sort = tc.tc.exprs.mk_sort(&tc.tc.levels, LevelArena::ZERO);
    for h in &expanded_hyps {
        if let Some(&hid) = cc.index.get(&h.ty)
            && cc.find(hid) == cc.find(g_id)
        {
            let eq_pf = cc.prove_equiv(tc, hid, g_id, Some((one, prop_sort)))?;
            return mk_eq_mp(tc, h.ty, goal, eq_pf, h.expr);
        }
    }
    if let Some(true_id) = lookup_const(tc.tc.env, "True") {
        let true_e = tc.tc.exprs.mk_const(&tc.tc.levels, true_id, &[]);
        if let Some(&tid) = cc.index.get(&true_e)
            && cc.find(tid) == cc.find(g_id)
        {
            let ti = mk_const_open(tc, "True.intro", &[])?;
            let eq_pf = cc.prove_equiv(tc, g_id, tid, Some((one, prop_sort)))?;
            return mk_eq_mpr(tc, goal, true_e, eq_pf, ti);
        }
    }

    Err(SolveError::new(
        "`lk.simp` could not discharge goal from hypotheses and congruence closure",
    ))
}

fn harvest_and_splits(
    tc: &mut ScopedTcSession<'_>,
    expr: ExprId,
    ty: ExprId,
    out: &mut Vec<HypEntry>,
) {
    if let Some((a, b)) = match_bin_const(tc, ty, "And")
        && let Some(and_id) = lookup_const(tc.tc.env, "And")
    {
        let e0 = tc.tc.exprs.mk_proj(and_id, 0, expr);
        let e1 = tc.tc.exprs.mk_proj(and_id, 1, expr);
        out.push(HypEntry {
            name: None,
            expr: e0,
            ty: a,
        });
        out.push(HypEntry {
            name: None,
            expr: e1,
            ty: b,
        });
    }
}

fn is_const_named(tc: &ScopedTcSession<'_>, e: ExprId, name: &str) -> bool {
    matches!(tc.tc.exprs.kind(e), ExprKind::Const(c, _) if tc.tc.env.names.display(c) == name)
}

fn match_bin_const(
    tc: &mut ScopedTcSession<'_>,
    e: ExprId,
    name: &str,
) -> Option<(ExprId, ExprId)> {
    let mut args = Vec::new();
    let head = tc.tc.exprs.unfold_apps(e, &mut args);
    if args.len() == 2 && is_const_named(tc, head, name) {
        Some((args[0], args[1]))
    } else {
        None
    }
}

fn mk_false_elim(
    tc: &mut ScopedTcSession<'_>,
    goal: ExprId,
    false_pf: ExprId,
) -> Result<ExprId, SolveError> {
    let u = tc
        .ensure_sort_open(goal)
        .map_err(|e| SolveError::new(format!("False.elim sort: {e}")))?;
    if let Some(id) = lookup_const(tc.tc.env, "False.elim") {
        let c = tc.tc.exprs.mk_const(&tc.tc.levels, id, &[u]);
        return Ok(tc.tc.exprs.mk_app_many(c, &[goal, false_pf]));
    }
    let rec = mk_const_open(tc, "False.rec", &[u])?;
    let false_ty = mk_const_open(tc, "False", &[])?;
    let goal_1 = tc.tc.exprs.lift_loose_bvars(goal, 0, 1);
    let motive = tc.tc.exprs.mk_lam(0, BinderInfo::Default, false_ty, goal_1);
    Ok(tc.tc.exprs.mk_app_many(rec, &[motive, false_pf]))
}

fn dag_ast_cost(tc: &ScopedTcSession<'_>, u: ExprId, memo: &mut HashMap<ExprId, u32>) -> u32 {
    if let Some(&c) = memo.get(&u) {
        return c;
    }
    let cost = match tc.tc.exprs.kind(u) {
        ExprKind::App(f, a) => 1u32
            .saturating_add(dag_ast_cost(tc, f, memo))
            .saturating_add(dag_ast_cost(tc, a, memo)),
        ExprKind::Lam(_, _, d, b) | ExprKind::Pi(_, _, d, b) => 2u32
            .saturating_add(dag_ast_cost(tc, d, memo))
            .saturating_add(dag_ast_cost(tc, b, memo)),
        ExprKind::Let(_, t, v, b) => 2u32
            .saturating_add(dag_ast_cost(tc, t, memo))
            .saturating_add(dag_ast_cost(tc, v, memo))
            .saturating_add(dag_ast_cost(tc, b, memo)),
        ExprKind::Proj(_, _, s) => 1u32.saturating_add(dag_ast_cost(tc, s, memo)),
        _ => 1,
    };
    memo.insert(u, cost);
    cost
}

#[derive(Clone, Copy)]
enum ProofReason {
    Direct {
        proof: ExprId,
        flipped: bool,
        u: LevelId,
        ty: ExprId,
    },
    Congr {
        lhs_app: usize,
        rhs_app: usize,
    },
}

struct CongrGraph {
    nodes: Vec<ExprId>,
    costs: Vec<u32>,
    app_children: Vec<Option<(usize, usize)>>,
    index: HashMap<ExprId, usize>,
    parent: Vec<usize>,
    best_rep: Vec<usize>,
    proof_parent: Vec<Option<(usize, ProofReason)>>,
    pending: VecDeque<(usize, usize, ProofReason)>,
}

impl CongrGraph {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            costs: Vec::new(),
            app_children: Vec::new(),
            index: HashMap::new(),
            parent: Vec::new(),
            best_rep: Vec::new(),
            proof_parent: Vec::new(),
            pending: VecDeque::new(),
        }
    }

    fn intern_dag(
        &mut self,
        tc: &mut ScopedTcSession<'_>,
        e: ExprId,
        cost_memo: &mut HashMap<ExprId, u32>,
    ) -> usize {
        if let Some(&id) = self.index.get(&e) {
            return id;
        }
        if self.nodes.len() >= MAX_ENODES {
            return self.intern_leaf(tc, e, cost_memo);
        }
        if let ExprKind::Let(_, _, val, body) = tc.tc.exprs.kind(e) {
            let inst_let = tc.tc.exprs.instantiate1(body, val);
            let unfolded = tc.tc.exprs.materialize_subst(inst_let);
            let id_e = self.intern_leaf(tc, e, cost_memo);
            let id_u = self.intern_dag(tc, unfolded, cost_memo);
            if id_e != id_u
                && let Ok(ty) = tc.infer_open(e)
                && let Ok(u) = tc.ensure_sort_open(ty)
                && let Ok(refl) = mk_eq_refl(tc, u, ty, e)
            {
                self.enqueue_union(
                    id_e,
                    id_u,
                    ProofReason::Direct {
                        proof: refl,
                        flipped: false,
                        u,
                        ty,
                    },
                );
            }
            return id_e;
        }
        let app_ch = if let ExprKind::App(f, a) = tc.tc.exprs.kind(e) {
            let fid = self.intern_dag(tc, f, cost_memo);
            let aid = self.intern_dag(tc, a, cost_memo);
            Some((fid, aid))
        } else {
            None
        };
        let id = self.intern_leaf(tc, e, cost_memo);
        self.app_children[id] = app_ch;
        id
    }

    fn intern_leaf(
        &mut self,
        tc: &ScopedTcSession<'_>,
        e: ExprId,
        cost_memo: &mut HashMap<ExprId, u32>,
    ) -> usize {
        if let Some(&id) = self.index.get(&e) {
            return id;
        }
        let id = self.nodes.len();
        let cost = dag_ast_cost(tc, e, cost_memo);
        self.nodes.push(e);
        self.costs.push(cost);
        self.app_children.push(None);
        self.index.insert(e, id);
        self.parent.push(id);
        self.best_rep.push(id);
        self.proof_parent.push(None);
        id
    }

    fn find(&self, mut x: usize) -> usize {
        while self.parent[x] != x {
            x = self.parent[x];
        }
        x
    }

    fn best_node(&self, x: usize) -> usize {
        self.best_rep[self.find(x)]
    }

    fn enqueue_union(&mut self, a: usize, b: usize, reason: ProofReason) {
        if self.find(a) != self.find(b) {
            self.pending.push_back((a, b, reason));
        }
    }

    fn ingest_hyps_and_rewrites(
        &mut self,
        tc: &mut ScopedTcSession<'_>,
        hyps: &[HypEntry],
        cost_memo: &mut HashMap<ExprId, u32>,
    ) {
        let mut quant_lemmas = Vec::new();
        for h in hyps {
            if let Some((u, ty, l, r)) = as_eq_open(tc, h.ty) {
                let lid = self.intern_dag(tc, l, cost_memo);
                let rid = self.intern_dag(tc, r, cost_memo);
                self.enqueue_union(
                    lid,
                    rid,
                    ProofReason::Direct {
                        proof: h.expr,
                        flipped: false,
                        u,
                        ty,
                    },
                );
            } else if let Some((l, r)) = match_bin_const(tc, h.ty, "Iff")
                && let Some(propext_id) = lookup_const(tc.tc.env, "propext")
            {
                let pe = tc.tc.exprs.mk_const(&tc.tc.levels, propext_id, &[]);
                let eq_pf = tc.tc.exprs.mk_app_many(pe, &[l, r, h.expr]);
                let one = tc.tc.levels.mk_succ(LevelArena::ZERO);
                let prop_sort = tc.tc.exprs.mk_sort(&tc.tc.levels, LevelArena::ZERO);
                let lid = self.intern_dag(tc, l, cost_memo);
                let rid = self.intern_dag(tc, r, cost_memo);
                self.enqueue_union(
                    lid,
                    rid,
                    ProofReason::Direct {
                        proof: eq_pf,
                        flipped: false,
                        u: one,
                        ty: prop_sort,
                    },
                );
            } else if matches!(tc.tc.exprs.kind(h.ty), ExprKind::Pi(_, _, _, _)) {
                quant_lemmas.push(*h);
            }
        }

        // Up to 2 rounds of bounded 1-step syntactic rewrite instantiation against existing e-nodes.
        for _round in 0..2 {
            let snapshot_len = self.nodes.len();
            if snapshot_len >= MAX_ENODES {
                break;
            }
            for lem in &quant_lemmas {
                self.instantiate_quant_eq(tc, lem, snapshot_len, cost_memo);
            }
        }
    }

    fn instantiate_quant_eq(
        &mut self,
        tc: &mut ScopedTcSession<'_>,
        lem: &HypEntry,
        snapshot_len: usize,
        cost_memo: &mut HashMap<ExprId, u32>,
    ) {
        let mut num_binders = 0usize;
        let mut cur_ty = lem.ty;
        while let ExprKind::Pi(_, _, _, body) = tc.tc.exprs.kind(cur_ty) {
            num_binders += 1;
            cur_ty = body;
            if num_binders > 8 {
                return;
            }
        }
        let Some((_u, _eq_ty, pat_lhs, _pat_rhs)) = match_eq_pattern(tc, cur_ty) else {
            return;
        };
        for idx in 0..snapshot_len {
            if self.nodes.len() >= MAX_ENODES {
                break;
            }
            let cand = self.nodes[idx];
            let mut bindings: Vec<Option<ExprId>> = vec![None; num_binders];
            if !match_bvar_pattern(tc, pat_lhs, cand, num_binders, &mut bindings) {
                continue;
            }
            if bindings.iter().any(Option::is_none) {
                continue;
            }
            let args: Vec<ExprId> = bindings.into_iter().map(|o| o.unwrap()).collect();
            let inst_pf = tc.tc.exprs.mk_app_many(lem.expr, &args);
            let Ok(inst_ty) = tc.infer_open(inst_pf) else {
                continue;
            };
            let Some((u, ty, l, r)) = as_eq_open(tc, inst_ty) else {
                continue;
            };
            if tc.is_def_eq_open(l, cand).unwrap_or(false) {
                let lid = self.intern_dag(tc, l, cost_memo);
                let rid = self.intern_dag(tc, r, cost_memo);
                if lid != idx
                    && let Ok(refl) = mk_eq_refl(tc, u, ty, l)
                {
                    self.enqueue_union(
                        idx,
                        lid,
                        ProofReason::Direct {
                            proof: refl,
                            flipped: false,
                            u,
                            ty,
                        },
                    );
                }
                self.enqueue_union(
                    lid,
                    rid,
                    ProofReason::Direct {
                        proof: inst_pf,
                        flipped: false,
                        u,
                        ty,
                    },
                );
            }
        }
    }

    fn saturate(&mut self) {
        let mut sig_table: HashMap<(usize, usize), usize> = HashMap::new();
        for id in 0..self.nodes.len() {
            if let Some((f, a)) = self.app_children[id] {
                sig_table.insert((self.find(f), self.find(a)), id);
            }
        }

        while let Some((a, b, reason)) = self.pending.pop_front() {
            let ra = self.find(a);
            let rb = self.find(b);
            if ra == rb {
                continue;
            }
            self.reroot_proof_tree(a);
            self.proof_parent[a] = Some((b, reason));
            self.parent[ra] = rb;
            let best_a = self.best_rep[ra];
            let best_b = self.best_rep[rb];
            if self.costs[best_a] < self.costs[best_b] {
                self.best_rep[rb] = best_a;
            }

            sig_table.clear();
            for id in 0..self.nodes.len() {
                if let Some((f, arg)) = self.app_children[id] {
                    let key = (self.find(f), self.find(arg));
                    if let Some(&prev) = sig_table.get(&key) {
                        if self.find(prev) != self.find(id) {
                            self.pending.push_back((
                                prev,
                                id,
                                ProofReason::Congr {
                                    lhs_app: prev,
                                    rhs_app: id,
                                },
                            ));
                        }
                    } else {
                        sig_table.insert(key, id);
                    }
                }
            }
        }
    }

    fn reroot_proof_tree(&mut self, mut cur: usize) {
        let mut prev: Option<(usize, ProofReason)> = None;
        while let Some((next, reason)) = self.proof_parent[cur].take() {
            self.proof_parent[cur] = prev;
            prev = Some((cur, flip_reason(reason)));
            cur = next;
        }
        self.proof_parent[cur] = prev;
    }

    fn prove_equiv(
        &self,
        tc: &mut ScopedTcSession<'_>,
        src: usize,
        dst: usize,
        hint: Option<(LevelId, ExprId)>,
    ) -> Result<ExprId, SolveError> {
        if src == dst {
            let (u, ty) = resolve_node_sort(tc, self.nodes[src], hint)?;
            return mk_eq_refl(tc, u, ty, self.nodes[src]);
        }
        let mut path_src = Vec::new();
        let mut c = src;
        path_src.push(c);
        while let Some((p, _)) = self.proof_parent[c] {
            c = p;
            path_src.push(c);
        }
        let mut path_dst = Vec::new();
        let mut d = dst;
        path_dst.push(d);
        while let Some((p, _)) = self.proof_parent[d] {
            d = p;
            path_dst.push(d);
        }
        let mut i = path_src.len();
        let mut j = path_dst.len();
        while i > 0 && j > 0 && path_src[i - 1] == path_dst[j - 1] {
            i -= 1;
            j -= 1;
        }
        let lca = path_src[i];

        let mut steps: Vec<(usize, usize, ProofReason)> = Vec::new();
        let mut cur = src;
        while cur != lca {
            let (p, r) = self.proof_parent[cur]
                .ok_or_else(|| SolveError::new("broken congruence proof tree"))?;
            steps.push((cur, p, r));
            cur = p;
        }
        let mut rev_steps = Vec::new();
        let mut cur_d = dst;
        while cur_d != lca {
            let (p, r) = self.proof_parent[cur_d]
                .ok_or_else(|| SolveError::new("broken congruence proof tree"))?;
            rev_steps.push((p, cur_d, flip_reason(r)));
            cur_d = p;
        }
        steps.extend(rev_steps.into_iter().rev());

        let (u, ty) = resolve_node_sort(tc, self.nodes[src], hint)?;
        let mut acc_pf = mk_eq_refl(tc, u, ty, self.nodes[src])?;
        let mut acc_mid = src;
        for (x, y, reason) in steps {
            let step_pf = self.build_step_proof(tc, x, y, reason, Some((u, ty)))?;
            acc_pf = mk_eq_trans(
                tc,
                u,
                ty,
                (self.nodes[src], self.nodes[acc_mid], self.nodes[y]),
                acc_pf,
                step_pf,
            )?;
            acc_mid = y;
        }
        Ok(acc_pf)
    }

    fn build_step_proof(
        &self,
        tc: &mut ScopedTcSession<'_>,
        x: usize,
        y: usize,
        reason: ProofReason,
        hint: Option<(LevelId, ExprId)>,
    ) -> Result<ExprId, SolveError> {
        match reason {
            ProofReason::Direct {
                proof,
                flipped,
                u,
                ty,
            } => {
                if flipped {
                    mk_eq_symm(tc, u, ty, self.nodes[y], self.nodes[x], proof)
                } else {
                    Ok(proof)
                }
            }
            ProofReason::Congr { lhs_app, rhs_app } => {
                let (f1, a1) = self.app_children[lhs_app]
                    .ok_or_else(|| SolveError::new("missing lhs app children"))?;
                let (f2, a2) = self.app_children[rhs_app]
                    .ok_or_else(|| SolveError::new("missing rhs app children"))?;
                let (u_b, ty_b) = resolve_node_sort(tc, self.nodes[lhs_app], hint)?;
                let (u_a, ty_a) = resolve_node_sort(tc, self.nodes[a1], None)?;
                let f1_ty = tc
                    .infer_open(self.nodes[f1])
                    .and_then(|t| tc.whnf_open(t))
                    .map_err(|e| SolveError::new(format!("congr fn infer: {e}")))?;
                if let ExprKind::Pi(_, _, _, body) = tc.tc.exprs.kind(f1_ty)
                    && tc.tc.exprs.loose_bvar_range(body) > 0
                {
                    return Err(SolveError::new(
                        "dependent function congruence unsupported in simple `congr`",
                    ));
                }
                let h_f = self.prove_equiv(tc, f1, f2, None)?;
                let h_a = self.prove_equiv(tc, a1, a2, Some((u_a, ty_a)))?;
                let sp = CongrSpec {
                    u_a,
                    u_b,
                    ty_a,
                    ty_b,
                };
                let fwd = mk_congr(
                    tc,
                    &sp,
                    (self.nodes[f1], self.nodes[f2], h_f),
                    (self.nodes[a1], self.nodes[a2], h_a),
                )?;
                if x == lhs_app && y == rhs_app {
                    Ok(fwd)
                } else {
                    mk_eq_symm(tc, u_b, ty_b, self.nodes[lhs_app], self.nodes[rhs_app], fwd)
                }
            }
        }
    }
}

fn flip_reason(r: ProofReason) -> ProofReason {
    match r {
        ProofReason::Direct {
            proof,
            flipped,
            u,
            ty,
        } => ProofReason::Direct {
            proof,
            flipped: !flipped,
            u,
            ty,
        },
        ProofReason::Congr { lhs_app, rhs_app } => ProofReason::Congr { lhs_app, rhs_app },
    }
}

fn resolve_node_sort(
    tc: &mut ScopedTcSession<'_>,
    e: ExprId,
    hint: Option<(LevelId, ExprId)>,
) -> Result<(LevelId, ExprId), SolveError> {
    if let Some(h) = hint {
        return Ok(h);
    }
    let ty = tc
        .infer_open(e)
        .map_err(|e| SolveError::new(format!("simp infer error: {e}")))?;
    let s = tc
        .ensure_sort_open(ty)
        .map_err(|e| SolveError::new(format!("simp sort error: {e}")))?;
    Ok((s, ty))
}

fn match_eq_pattern(
    tc: &mut ScopedTcSession<'_>,
    e: ExprId,
) -> Option<(LevelId, ExprId, ExprId, ExprId)> {
    let mut args = Vec::new();
    let head = tc.tc.exprs.unfold_apps(e, &mut args);
    if args.len() != 3 {
        return None;
    }
    let ExprKind::Const(c, sl) = tc.tc.exprs.kind(head) else {
        return None;
    };
    if lookup_const(tc.tc.env, "Eq") != Some(c) {
        return None;
    }
    let &[u] = tc.tc.exprs.level_slice(sl) else {
        return None;
    };
    Some((u, args[0], args[1], args[2]))
}

fn match_bvar_pattern(
    tc: &ScopedTcSession<'_>,
    pat: ExprId,
    cand: ExprId,
    num_binders: usize,
    bindings: &mut [Option<ExprId>],
) -> bool {
    match tc.tc.exprs.kind(pat) {
        ExprKind::BVar(idx) => {
            let slot = num_binders.checked_sub(1 + (idx as usize));
            let Some(s) = slot else {
                return false;
            };
            if let Some(prev) = bindings[s] {
                prev == cand || tc.tc.exprs.struct_eq(prev, cand)
            } else {
                bindings[s] = Some(cand);
                true
            }
        }
        ExprKind::App(pf, pa) => {
            let ExprKind::App(cf, ca) = tc.tc.exprs.kind(cand) else {
                return false;
            };
            match_bvar_pattern(tc, pf, cf, num_binders, bindings)
                && match_bvar_pattern(tc, pa, ca, num_binders, bindings)
        }
        _ => {
            tc.tc.exprs.loose_bvar_range(pat) == 0
                && (pat == cand || tc.tc.exprs.struct_eq(pat, cand))
        }
    }
}
