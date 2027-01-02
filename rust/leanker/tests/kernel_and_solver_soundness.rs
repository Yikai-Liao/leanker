// SPDX-License-Identifier: BSD-2-Clause
//! Kernel and solver regressions independent of a source-language frontend.

use leanker::solve::{HypEntry, prove_linarith, prove_refl, prove_ring, prove_simp};
use leanker::syntax::{LEVEL_ONE, NatLit, intern_dotted_name, lookup_dotted_name};
use leanker::{BinderInfo, Environment, add_theorem_checked};

mod support {
    pub(crate) mod comm_ring;
    pub(crate) mod linarith;
    pub(crate) mod omega;
}

#[test]
fn name_bank_iterative_format_policy_lookup_and_rewind() {
    use leanker::syntax::{
        ANON_NAME, NameBank, format_name, intern_dotted_name, intern_name_num, intern_name_str,
        lookup_dotted_name, lookup_policy_name, rewind_names,
    };

    let mut bank = NameBank::new();
    assert_eq!(format_name(&bank, ANON_NAME), "[anonymous]");

    // Policy lookup must match strictly non-empty string segments and reject numeric spoofing.
    let nat = intern_name_str(&mut bank, ANON_NAME, "Nat");
    let nat_num = intern_name_num(&mut bank, nat, 0);
    assert_eq!(lookup_dotted_name(&bank, "Nat.0"), Some(nat_num));
    assert_eq!(lookup_policy_name(&bank, "Nat.0"), None);
    assert_eq!(lookup_policy_name(&bank, "Nat..add"), None);
    let nat_str0 = intern_name_str(&mut bank, nat, "0");
    assert_eq!(lookup_policy_name(&bank, "Nat.0"), Some(nat_str0));

    // Tombstone-free rewind and deterministic re-interning.
    let mark = bank.mark();
    let tmp = intern_dotted_name(&mut bank, "Speculative.Branch.Theorem");
    assert_eq!(
        lookup_dotted_name(&bank, "Speculative.Branch.Theorem"),
        Some(tmp)
    );
    rewind_names(&mut bank, mark);
    assert_eq!(
        lookup_dotted_name(&bank, "Speculative.Branch.Theorem"),
        None
    );
    let re = intern_dotted_name(&mut bank, "Speculative.Branch.Theorem");
    assert_eq!(re, tmp);

    // 25,000-deep hierarchical chain must format in O(depth) without recursion stack overflow.
    let mut deep = ANON_NAME;
    for i in 0..25_000u64 {
        deep = if i % 2 == 0 {
            intern_name_str(&mut bank, deep, "seg")
        } else {
            intern_name_num(&mut bank, deep, i)
        };
    }
    let rendered = format_name(&bank, deep);
    assert!(rendered.starts_with("seg.1.seg.3."));
    assert!(rendered.ends_with(".seg.24999"));
}

#[test]
fn level_bank_scratch_merge_imax_overflow_and_memo_table() {
    use leanker::nbe::{
        EMPTY_LEVELS, ID_LEVEL_SUB, LevelSubTable, apply_level_sub, intern_level_slice,
        level_slice, level_slices_eq, mk_level_sub, strip_motive_level,
    };
    use leanker::syntax::{
        ANON_NAME, LEVEL_ONE, LEVEL_ZERO, LevelBank, LevelScratch, LevelView, NameBank,
        check_level_params, intern_level_imax, intern_level_max, intern_level_param,
        intern_level_succ, intern_name_str, level_eq, level_is_zero, level_leq, level_param_mask,
        level_view, merge_level_scratch, rewind_levels, sync_level_scratch_base,
    };

    let mut names = NameBank::new();
    let u_nm = intern_name_str(&mut names, ANON_NAME, "u");
    let v_nm = intern_name_str(&mut names, ANON_NAME, "v");
    let w_nm = intern_name_str(&mut names, ANON_NAME, "w");

    let mut bank = LevelBank::new();
    let mark = bank.mark();
    let u = intern_level_param(&mut bank, u_nm);
    let u_mask = level_param_mask(&bank, u);
    assert_eq!(u_mask, 1);
    rewind_levels(&mut bank, mark);
    assert_eq!(bank.len() as u32, mark.nodes_len());
    // Freed parameter bit slot 0 must be deterministically reused after rewind.
    let v_first = intern_level_param(&mut bank, v_nm);
    assert_eq!(level_param_mask(&bank, v_first), 1);
    rewind_levels(&mut bank, mark);

    let u = intern_level_param(&mut bank, u_nm);
    let mut sc = LevelScratch::new(&bank);
    let v = intern_level_param(&mut (&bank, &mut sc), v_nm);
    let max_uv = intern_level_max(&mut (&bank, &mut sc), u, v);
    let imax_u_max = intern_level_imax(&mut (&bank, &mut sc), u, max_uv);
    let su = intern_level_succ(&mut (&bank, &mut sc), u);
    let imax_su_v = intern_level_imax(&mut (&bank, &mut sc), su, v);
    let s_max_uv = intern_level_succ(&mut (&bank, &mut sc), max_uv);
    let max_su_v = intern_level_max(&mut (&bank, &mut sc), su, v);
    assert!(level_eq(&bank, &mut sc, imax_u_max, max_uv));
    assert!(level_leq(&bank, &mut sc, imax_su_v, s_max_uv));
    assert!(!level_eq(&bank, &mut sc, imax_su_v, max_su_v));
    let imax_u_0 = intern_level_imax(&mut (&bank, &mut sc), u, LEVEL_ZERO);
    assert!(level_is_zero(&bank, &mut sc, imax_u_0));

    // Merge scratch overlay into permanent LevelBank: IDs and masks stay invariant.
    let pre_mask = level_param_mask(&(&bank, &sc), imax_su_v);
    merge_level_scratch(&mut bank, &mut sc);
    assert!(sc.is_empty());
    assert_eq!(level_view(&bank, v), LevelView::Param(v_nm));
    assert_eq!(level_param_mask(&bank, imax_su_v), pre_mask);

    // >63 distinct universe parameters exercise bit-63 overflow exact DAG fallback.
    let mut many_params = Vec::new();
    let mut acc = LEVEL_ZERO;
    for idx in 0..70 {
        let pnm = intern_name_str(&mut names, ANON_NAME, &format!("p{idx}"));
        many_params.push(pnm);
        let pl = intern_level_param(&mut bank, pnm);
        acc = intern_level_max(&mut bank, acc, pl);
    }
    assert!(check_level_params(&bank, acc, &many_params));
    assert!(!check_level_params(&bank, acc, &many_params[..69]));

    // LevelSubTable identity collapse, substitution memoization, and motive stripping.
    let w = intern_level_param(&mut bank, w_nm);
    let mut subs = LevelSubTable::new();
    assert!(level_slice(&subs, EMPTY_LEVELS).is_empty());
    let id_args = intern_level_slice(&mut subs, &[u, v, w]);
    assert_eq!(
        mk_level_sub(&mut subs, &bank, &[u_nm, v_nm, w_nm], id_args),
        ID_LEVEL_SUB
    );
    let concrete_args = intern_level_slice(&mut subs, &[LEVEL_ONE, LEVEL_ZERO]);
    let sub = mk_level_sub(&mut subs, &bank, &[u_nm, v_nm], concrete_args);
    assert_ne!(sub, ID_LEVEL_SUB);
    assert_eq!(
        apply_level_sub(&mut subs, &mut (&bank, &mut sc), sub, imax_su_v),
        LEVEL_ZERO
    );
    let s1 = intern_level_slice(&mut subs, &[imax_u_max]);
    let s2 = intern_level_slice(&mut subs, &[max_uv]);
    assert!(level_slices_eq(&subs, &bank, &mut sc, s1, s2));
    assert_eq!(
        strip_motive_level(&mut subs, id_args, 2),
        Some(intern_level_slice(&mut subs, &[v, w]))
    );
    assert_eq!(strip_motive_level(&mut subs, id_args, 3), Some(id_args));
    assert_eq!(strip_motive_level(&mut subs, id_args, 1), None);

    // Same-length rollback ABA hazard: rewinding LevelBank and re-populating to the identical
    // node count with inverted level meanings must invalidate stale leq_cache verdicts.
    let mut aba_bank = LevelBank::new();
    let aba_mark = aba_bank.mark();
    let a1 = intern_level_param(&mut aba_bank, u_nm);
    let b1 = intern_level_succ(&mut aba_bank, a1);
    let len_before = aba_bank.len();
    let mut aba_sc = LevelScratch::new(&aba_bank);
    assert!(level_leq(&aba_bank, &mut aba_sc, a1, b1));
    rewind_levels(&mut aba_bank, aba_mark);
    // Re-intern at the exact same LevelIds with swapped semantics: slot a1 := 1, slot b1 := Param(u)
    // Wait: slot 1 is already LEVEL_ONE, so intern slot a1 := Param(v), slot b1 := Param(u) (incomparable!).
    let a2 = intern_level_param(&mut aba_bank, v_nm);
    let b2 = intern_level_param(&mut aba_bank, u_nm);
    assert_eq!((a2, b2, aba_bank.len()), (a1, b1, len_before));
    assert!(!level_leq(&aba_bank, &mut aba_sc, a2, b2));
    assert!(!sync_level_scratch_base(&aba_bank, &mut aba_sc));
}
#[test]
#[should_panic(expected = "dirty LevelScratch")]
fn cat6_dirty_level_scratch_imax_split_monotonic_bank_growth_traps() {
    use leanker::syntax::{
        ANON_NAME, LEVEL_ONE, LevelBank, LevelScratch, NameBank, intern_level_imax,
        intern_level_param, intern_name_str, level_leq,
    };
    let mut names = NameBank::new();
    let name_p = intern_name_str(&mut names, ANON_NAME, "p");
    let name_q = intern_name_str(&mut names, ANON_NAME, "q");
    let mut bank = LevelBank::new();
    let p = intern_level_param(&mut bank, name_p);
    let im = intern_level_imax(&mut bank, LEVEL_ONE, p);
    let mut scratch = LevelScratch::new(&bank);
    let _ = level_leq(&bank, &mut scratch, im, p);
    let q = intern_level_param(&mut bank, name_q);
    // Must trap rather than letting scratch overlay Succ(p) shadow permanent Param(q)!
    let _ = level_leq(&bank, &mut scratch, LEVEL_ONE, q);
}

#[test]
#[should_panic(expected = "dirty LevelScratch")]
fn cat6_dirty_level_scratch_param_bit_growth_merge_traps() {
    use leanker::syntax::{
        ANON_NAME, LevelBank, LevelMut, LevelScratch, NameBank, intern_level_param,
        intern_name_str, merge_level_scratch,
    };
    let mut names = NameBank::new();
    let name_p = intern_name_str(&mut names, ANON_NAME, "p");
    let name_q = intern_name_str(&mut names, ANON_NAME, "q");
    let mut bank = LevelBank::new();
    let mut scratch = LevelScratch::new(&bank);
    let _ = intern_level_param(&mut (&bank, &mut scratch), name_p);
    // Mutating bank's parameter table alone (without adding a node) still invalidates base_mark.
    let _ = bank.bit_for_param(name_q);
    merge_level_scratch(&mut bank, &mut scratch);
}

#[test]
#[should_panic(expected = "subst_level arity mismatch")]
fn cat6_subst_level_arity_mismatch_traps() {
    use leanker::syntax::{
        ANON_NAME, LEVEL_ZERO, LevelBank, NameBank, intern_name_str, subst_level,
    };
    let mut names = NameBank::new();
    let p = intern_name_str(&mut names, ANON_NAME, "p");
    let mut bank = LevelBank::new();
    let _ = subst_level(&mut bank, LEVEL_ZERO, &[p], &[]);
}

#[test]
fn cat6_level_scratch_sync_monotonic_growth_and_unnormalized_imax_zero() {
    use leanker::syntax::{
        ANON_NAME, LEVEL_ONE, LEVEL_ZERO, LevelBank, LevelMut, LevelScratch, LevelView, NameBank,
        intern_level_imax, intern_level_max, intern_level_param, intern_level_succ,
        intern_name_str, level_eq, level_leq, level_view, subst_level, sync_level_scratch_base,
    };
    let mut names = NameBank::new();
    let name_p = intern_name_str(&mut names, ANON_NAME, "p");
    let name_q = intern_name_str(&mut names, ANON_NAME, "q");
    let mut bank = LevelBank::new();
    // Empty scratch survives monotonic LevelBank growth across read, subst, intern, and leq.
    let mut empty_sc = LevelScratch::new(&bank);
    let p = intern_level_param(&mut bank, name_p);
    let sp = intern_level_succ(&mut bank, p);
    assert_eq!(level_view(&(&bank, &empty_sc), p), LevelView::Param(name_p));
    assert!(level_leq(&bank, &mut empty_sc, p, sp));
    assert_eq!(
        subst_level(&mut (&bank, &mut empty_sc), sp, &[name_p], &[LEVEL_ZERO]),
        LEVEL_ONE
    );
    let _ = intern_level_max(&mut (&bank, &mut empty_sc), p, LEVEL_ONE);

    // Dirty scratch after imax-split resets cleanly via sync_level_scratch_base and rejects 1 <= q.
    let im = intern_level_imax(&mut bank, LEVEL_ONE, p);
    let mut dirty_sc = LevelScratch::new(&bank);
    assert!(level_leq(&bank, &mut dirty_sc, im, p));
    assert!(!dirty_sc.is_empty());
    let q = intern_level_param(&mut bank, name_q);
    assert!(sync_level_scratch_base(&bank, &mut dirty_sc));
    assert!(!level_leq(&bank, &mut dirty_sc, LEVEL_ONE, q));

    // Unnormalized Max(0, 0) and IMax(1, 0) via LevelMut::intern_view remain equal to 0.
    let raw_m00 = bank.intern_view(LevelView::Max(LEVEL_ZERO, LEVEL_ZERO));
    let raw_im10 = bank.intern_view(LevelView::IMax(LEVEL_ONE, LEVEL_ZERO));
    let mut sc = LevelScratch::new(&bank);
    assert!(level_eq(&bank, &mut sc, raw_m00, raw_im10));
    assert!(level_eq(&bank, &mut sc, raw_im10, LEVEL_ZERO));
}

fn constant(env: &mut Environment, name: &str, levels: &[u32]) -> u32 {
    let name = lookup_dotted_name(&env.names, name).unwrap();
    env.exprs.mk_const(&env.levels, name, levels)
}

fn app(env: &mut Environment, op: u32, a: u32, b: u32) -> u32 {
    env.exprs.mk_app_many(op, &[a, b])
}

fn admit(env: &mut Environment, name: &str, mut goal: u32, mut proof: u32, domains: &[u32]) {
    for &dom in domains.iter().rev() {
        goal = env.exprs.mk_pi(0, BinderInfo::Default, dom, goal);
        proof = env.exprs.mk_lam(0, BinderInfo::Default, dom, proof);
    }
    let name = intern_dotted_name(&mut env.names, name);
    add_theorem_checked(env, name, vec![], goal, proof).unwrap();
}

#[test]
fn ring_and_simp_certify_only_valid_goals() {
    let mut env = support::omega::build_algebraic_test_env();
    let axioms = env.axiom_names();
    let mark = env.checkpoint();
    let nat = constant(&mut env, "Nat", &[]);
    let eq = constant(&mut env, "Eq", &[LEVEL_ONE]);
    let eq = env.exprs.mk_app(eq, nat);
    let add = constant(&mut env, "Nat.add", &[]);
    let mul = constant(&mut env, "Nat.mul", &[]);
    let zero = constant(&mut env, "Nat.zero", &[]);
    let [add_zero, zero_add] = ["Nat.add_zero", "Nat.zero_add"].map(|s| constant(&mut env, s, &[]));
    let one = env.exprs.intern_nat(NatLit::Small(1));
    let two = env.exprs.intern_nat(NatLit::Small(2));
    let x = env.exprs.mk_bvar(1);
    let y = env.exprs.mk_bvar(0);
    let sum = app(&mut env, add, x, y);
    let lhs = app(&mut env, mul, sum, sum);
    let xx = app(&mut env, mul, x, x);
    let yy = app(&mut env, mul, y, y);
    let twice_x = app(&mut env, mul, two, x);
    let cross = app(&mut env, mul, twice_x, y);
    let partial = app(&mut env, add, xx, cross);
    let rhs = app(&mut env, add, partial, yy);
    let ring = app(&mut env, eq, lhs, rhs);
    let wrong_rhs = app(&mut env, add, xx, yy);
    let bad_ring = app(&mut env, eq, lhs, wrong_rhs);
    let xz = app(&mut env, add, x, zero);
    let zy = app(&mut env, add, zero, y);
    let with_zeros = app(&mut env, add, xz, zy);
    let simp = app(&mut env, eq, with_zeros, sum);
    let x1 = app(&mut env, add, x, one);
    let y1 = app(&mut env, add, y, one);
    let bad_simp = app(&mut env, eq, x1, y1);
    let bad_refl = app(&mut env, eq, x, x1);
    let mut shared = x1;
    for _ in 0..9 {
        shared = app(&mut env, add, shared, shared);
    }
    let k = env.exprs.intern_nat(NatLit::Small(512));
    let scaled = app(&mut env, mul, k, x);
    let distributed = app(&mut env, add, scaled, k);
    let dag = app(&mut env, eq, shared, distributed);
    let (ring_pf, simp_pf, dag_pf) = env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        tc.push_binder_open(nat, None);
        tc.push_binder_open(nat, None);
        assert!(prove_ring(tc, bad_ring, &[]).is_err());
        assert!(prove_simp(tc, bad_simp, &[], &[]).is_err());
        assert!(prove_refl(tc, bad_refl).is_err());
        (
            prove_ring(tc, ring, &[]).expect("binomial identity"),
            prove_simp(tc, simp, &[], &[add_zero, zero_add]).expect("congruent rewrites"),
            prove_ring(tc, dag, &[]).expect("shared DAG normalization"),
        )
    });
    admit(&mut env, "RingNatBinomialCert", ring, ring_pf, &[nat, nat]);
    admit(&mut env, "SimpCongrCert", simp, simp_pf, &[nat, nat]);
    admit(&mut env, "RingSharedDagCert", dag, dag_pf, &[nat, nat]);
    assert_eq!(env.axiom_names(), axioms);
    env.rollback(&mark);
    assert!(lookup_dotted_name(&env.names, "RingNatBinomialCert").is_none());
}

#[test]
fn projection_and_case_reduction_certify_under_rollback() {
    let mut env = leanker::io::prelude::build_core_prelude().unwrap();
    let mark = env.checkpoint();
    let nat = constant(&mut env, "Nat", &[]);
    let eq = constant(&mut env, "Eq", &[LEVEL_ONE]);
    let refl = constant(&mut env, "Eq.refl", &[LEVEL_ONE]);
    let pair = constant(&mut env, "Prod.mk", &[0, 0]);
    let some = constant(&mut env, "Option.some", &[0]);
    let option = constant(&mut env, "Option", &[0]);
    let rec = constant(&mut env, "Option.rec", &[LEVEL_ONE, 0]);
    let [zero, seven, nine] = [0, 7, 9].map(|n| env.exprs.intern_nat(NatLit::Small(n)));
    let pair = env.exprs.mk_app_many(pair, &[nat, nat, seven, nine]);
    let prod = lookup_dotted_name(&env.names, "Prod").unwrap();
    let first = env.exprs.mk_proj(prod, 0, pair);
    let option_nat = env.exprs.mk_app(option, nat);
    let some_seven = env.exprs.mk_app_many(some, &[nat, seven]);
    let motive = env.exprs.mk_lam(0, BinderInfo::Default, option_nat, nat);
    let b0 = env.exprs.mk_bvar(0);
    let take = env.exprs.mk_lam(0, BinderInfo::Default, nat, b0);
    let unwrap = env
        .exprs
        .mk_app_many(rec, &[nat, motive, zero, take, some_seven]);
    let goal = env.exprs.mk_app_many(eq, &[nat, first, unwrap]);
    let proof = env.exprs.mk_app_many(refl, &[nat, seven]);
    admit(&mut env, "StructAndMatchCert", goal, proof, &[]);
    let wrong = env.exprs.mk_app_many(eq, &[nat, first, nine]);
    let name = intern_dotted_name(&mut env.names, "WrongField");
    assert!(add_theorem_checked(&mut env, name, vec![], wrong, proof).is_err());
    env.rollback(&mark);
    assert!(lookup_dotted_name(&env.names, "StructAndMatchCert").is_none());
}

#[test]
fn linarith_certifies_order_transitivity_but_not_strictness() {
    let mut env = support::omega::build_algebraic_test_env();
    let axioms = env.axiom_names();
    let nat = constant(&mut env, "Nat", &[]);
    let le = constant(&mut env, "Nat.le", &[]);
    let lt = constant(&mut env, "Nat.lt", &[]);
    let mut domains = vec![nat; 10];
    let edges = [
        (0, 1, le),
        (1, 2, lt),
        (2, 3, le),
        (4, 5, le),
        (5, 6, le),
        (6, 7, le),
        (7, 8, le),
        (8, 9, le),
    ];
    let mut edge_prop = |op, count: u32, a, b| {
        let a = env.exprs.mk_bvar(count - 1 - a);
        let b = env.exprs.mk_bvar(count - 1 - b);
        app(&mut env, op, a, b)
    };
    let hyps: Vec<_> = edges
        .into_iter()
        .enumerate()
        .map(|(i, (a, b, op))| {
            domains.push(edge_prop(op, 10 + i as u32, a, b));
            (
                edges.len() - 1 - i,
                edge_prop(op, (10 + edges.len()) as u32, a, b),
            )
        })
        .collect();
    let goal = edge_prop(lt, (10 + edges.len()) as u32, 0, 3);
    let unentailed = edge_prop(lt, (10 + edges.len()) as u32, 0, 1);
    let hyps: Vec<_> = hyps
        .into_iter()
        .map(|(index, ty)| HypEntry {
            name: None,
            expr: env.exprs.mk_bvar(index as u32),
            ty,
        })
        .collect();
    let proof = env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        for &domain in &domains {
            let open = tc.open_bvars(domain);
            tc.push_binder_open(open, None);
        }
        assert!(prove_linarith(tc, unentailed, &hyps).is_err());
        prove_linarith(tc, goal, &hyps).expect("mixed order transitivity with distractors")
    });
    admit(
        &mut env,
        "LinarithChainWithDistractorsCert",
        goal,
        proof,
        &domains,
    );

    let [b0, b1, b2, b3] = [0, 1, 2, 3].map(|i| env.exprs.mk_bvar(i));
    let falsity = constant(&mut env, "False", &[]);
    let ab = app(&mut env, lt, b1, b0);
    let ba = app(&mut env, le, b1, b2);
    let ab_closed = app(&mut env, lt, b3, b2);
    let ba_closed = app(&mut env, le, b2, b3);
    let proof = env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        for domain in [nat, nat, ab, ba] {
            let open = tc.open_bvars(domain);
            tc.push_binder_open(open, None);
        }
        let hyps = [
            HypEntry {
                name: None,
                expr: b1,
                ty: ab_closed,
            },
            HypEntry {
                name: None,
                expr: b0,
                ty: ba_closed,
            },
        ];
        prove_linarith(tc, falsity, &hyps).expect("order contradiction")
    });
    admit(
        &mut env,
        "LinarithContradictionCert",
        falsity,
        proof,
        &[nat, nat, ab, ba],
    );
    assert_eq!(env.axiom_names(), axioms);
}

#[test]
fn abstract_ring_certifies_difference_of_squares_only() {
    let mut env = support::omega::build_algebraic_test_env();
    let mut fixture = support::comm_ring::RingFixture::seed(&mut env);
    let r = fixture.env.exprs.mk_bvar(0);
    let ring = fixture.class("CommRing", r);
    let sort = fixture.sort;
    let param = fixture.param;
    let (mut goal, bad) = fixture.goals();
    let axioms = env.axiom_names();
    let b1 = env.exprs.mk_bvar(1);
    let b2 = env.exprs.mk_bvar(2);
    let domains = [sort, ring, b1, b2];
    let mut proof = env.with_scoped_tc(|tc| {
        tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
        for domain in domains {
            let open = tc.open_bvars(domain);
            tc.push_binder_open(open, None);
        }
        let ty = tc.tc.exprs.lift_loose_bvars(ring, 0, 3);
        let hyps = [HypEntry {
            name: None,
            expr: b2,
            ty,
        }];
        assert!(prove_ring(tc, bad, &hyps).is_err());
        let proof = prove_ring(tc, goal, &hyps).expect("difference of squares");
        let inferred = tc.open_bvars(proof);
        let inferred = tc.infer_open(inferred).unwrap();
        let goal = tc.open_bvars(goal);
        assert!(tc.is_def_eq_open(inferred, goal).unwrap());
        proof
    });
    let kinds = [
        BinderInfo::Implicit,
        BinderInfo::InstImplicit,
        BinderInfo::Default,
        BinderInfo::Default,
    ];
    for (kind, domain) in kinds.into_iter().zip(domains).rev() {
        goal = env.exprs.mk_pi(0, kind, domain, goal);
        proof = env.exprs.mk_lam(0, kind, domain, proof);
    }
    let name = intern_dotted_name(&mut env.names, "RingAbstractCommRingCert");
    add_theorem_checked(&mut env, name, vec![param], goal, proof).unwrap();
    assert_eq!(env.axiom_names(), axioms);
}

#[test]
fn checked_admission_does_not_replace_prelude_primitives() {
    let mut env = leanker::io::prelude::build_core_prelude().unwrap();
    let pow = lookup_dotted_name(&env.names, "Nat.pow").unwrap();
    let original = env.get(pow).unwrap().clone();
    assert!(leanker::add_decl_checked(&mut env, original.clone()).is_err());
    assert_eq!(env.get(pow).unwrap().ty, original.ty);
    assert!(env.axiom_names().is_empty());
}

#[test]
fn nested_clean_checkpoints_rollback_and_allow_redeclaration() {
    let mut env = leanker::io::prelude::build_core_prelude().unwrap();
    let truth = constant(&mut env, "True", &[]);
    let intro = constant(&mut env, "True.intro", &[]);
    let outer = env.checkpoint();
    let inner = env.checkpoint();
    for mark in [&inner, &outer] {
        admit(&mut env, "Transient", truth, intro, &[]);
        assert!(lookup_dotted_name(&env.names, "Transient").is_some());
        env.rollback(mark);
        assert!(lookup_dotted_name(&env.names, "Transient").is_none());
    }
    admit(&mut env, "Transient", truth, intro, &[truth]);
    assert!(env.axiom_names().is_empty());
}

#[test]
#[should_panic(expected = "nested checkpoint with dirty")]
fn cat5_nested_dirty_checkpoint_traps_deterministically() {
    let mut env = leanker::io::prelude::build_core_prelude().unwrap();
    let truth = constant(&mut env, "True", &[]);
    let intro = constant(&mut env, "True.intro", &[]);
    let _base = env.checkpoint();
    admit(&mut env, "Dirty", truth, intro, &[]);
    let _dirty = env.checkpoint();
}

#[test]
fn linarith_prefix_checks_the_order_instance_and_certifies_shared_sums() {
    use leanker::syntax::LEVEL_ZERO;
    let mut env = leanker::io::prelude::build_core_prelude().unwrap();
    let nat = constant(&mut env, "Nat", &[]);
    let add = constant(&mut env, "Nat.add", &[]);
    let le = constant(&mut env, "Nat.le", &[]);
    let one = env.exprs.intern_nat(NatLit::Small(1));
    let inst_ty = support::linarith::declare_local_order_type(&mut env, nat);
    let projection = constant(&mut env, "LE.le", &[]);
    let inst = env.exprs.mk_bvar(0);
    let local = app(&mut env, projection, nat, inst);
    let x = env.exprs.mk_bvar(1);
    let mut sum = x;
    for depth in 1..=30 {
        sum = app(&mut env, add, sum, sum);
        if depth != 1 && depth != 30 {
            continue;
        }
        for (hyp_le, goal_le) in [(local, le), (le, local), (le, le)] {
            let hyp = app(&mut env, hyp_le, sum, one);
            let goal = app(&mut env, goal_le, x, one);
            let goal = env.exprs.lift_loose_bvars(goal, 0, 1);
            let h = HypEntry {
                name: None,
                expr: env.exprs.mk_bvar(0),
                ty: env.exprs.lift_loose_bvars(hyp, 0, 1),
            };
            let domains = [nat, inst_ty, hyp];
            let result = env.with_scoped_tc(|tc| {
                tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
                for domain in domains {
                    let ty = tc.open_bvars(domain);
                    tc.ensure_sort_open(ty).unwrap();
                    tc.push_binder_open(ty, None);
                }
                let target = tc.open_bvars(goal);
                assert_eq!(tc.ensure_sort_open(target).unwrap(), LEVEL_ZERO);
                prove_linarith(tc, goal, &[h])
            });
            if hyp_le == local || goal_le == local {
                assert!(result.is_err(), "unexpected certificate: {result:?}");
            } else {
                admit(
                    &mut env,
                    &format!("Prefix{depth}"),
                    goal,
                    result.unwrap(),
                    &domains,
                );
            }
        }
    }
}

#[test]
fn linarith_rejects_overflowing_constants_and_coefficients() {
    let mut env = support::omega::build_algebraic_test_env();
    let nat = constant(&mut env, "Nat", &[]);
    let mul = constant(&mut env, "Nat.mul", &[]);
    let le = constant(&mut env, "Nat.le", &[]);
    let max = env.exprs.intern_nat(NatLit::Small(u64::MAX));
    let x = env.exprs.mk_bvar(0);
    let scaled = app(&mut env, mul, max, x);
    for rhs in [max, scaled] {
        let product = app(&mut env, mul, max, rhs);
        let goal = app(&mut env, le, product, x);
        env.with_scoped_tc(|tc| {
            tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
            tc.push_binder_open(nat, None);
            let err = prove_linarith(tc, goal, &[]).unwrap_err();
            assert!(err.message.contains("overflow"), "{err}");
        });
    }
}

#[test]
fn linarith_checks_shared_and_deep_hypotheses_before_search() {
    let mut env = support::omega::build_algebraic_test_env();
    let nat = constant(&mut env, "Nat", &[]);
    let le = constant(&mut env, "Nat.le", &[]);
    let x = env.exprs.mk_bvar(0);
    let add = constant(&mut env, "Nat.add", &[]);
    let mut doubled = x;
    for _ in 0..127 {
        doubled = app(&mut env, add, doubled, doubled);
    }
    let mut deep = doubled;
    for _ in 0..10_000 {
        deep = app(&mut env, add, deep, x);
    }
    for product in [doubled, deep] {
        // Harvest before solving a trivial goal so even the deep case
        // exercises linearization rather than conversion of the goal.
        let hypothesis = app(&mut env, le, product, x);
        let goal = app(&mut env, le, x, x);
        env.with_scoped_tc(|tc| {
            tc.tc.prepare_for_decl(tc.tc.env.len() as u32);
            tc.push_binder_open(nat, None);
            let ty = tc.open_bvars(hypothesis);
            let (_, expr) = tc.push_binder_open(ty, None);
            let goal = tc.tc.exprs.lift_loose_bvars(goal, 0, 1);
            let h = HypEntry {
                name: None,
                expr: tc.close_to_bvars(expr),
                ty: tc.close_to_bvars(ty),
            };
            let err = prove_linarith(tc, goal, &[h]).unwrap_err();
            assert!(err.message.contains("overflow"), "{err}");
        });
    }
}
