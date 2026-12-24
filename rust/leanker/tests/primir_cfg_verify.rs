//! Native typed CFG verification and adversarial controls.
// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]
use leanker::polyglot::*;

fn node(id: u32, op: u8, rep: u8, args: &[u32]) -> CfgNode {
    CfgNode {
        id,
        op,
        val_rep: rep,
        args: args.to_vec(),
        subop: 0,
        value: None,
        effect_mask: 0,
        deopt_anchor: None,
        guard_kind: None,
        elide: false,
    }
}
fn guard(id: u32, kind: GuardKind) -> CfgNode {
    let mut n = node(id, 10, 0, &[30]);
    n.guard_kind = Some(kind);
    n.deopt_anchor = Some(900);
    n.elide = true;
    n
}
fn fixture(looping: bool) -> CfgRequest {
    let mut parameter = node(10, 0, 3, &[]);
    parameter.subop = 1;
    let mut literal = node(20, 0, 3, &[]);
    literal.value = Some("254".into());
    let mut cmp = node(30, 4, 1, &[10, 20]);
    cmp.subop = 3;
    let mut r = CfgRequest {
        schema_version: CFG_SCHEMA.into(),
        compiler_build_id: "v16-test-build".into(),
        source_digest: "source-test".into(),
        artifact_hash: String::new(),
        entry_block: 100,
        blocks: vec![
            CfgBlock {
                id: 100,
                nodes: vec![10, 20, 30, 40, 50],
                successors: vec![200, 300],
            },
            CfgBlock {
                id: 200,
                nodes: vec![60],
                successors: vec![400],
            },
            CfgBlock {
                id: 300,
                nodes: vec![70],
                successors: vec![400],
            },
            CfgBlock {
                id: 400,
                nodes: vec![80, 90],
                successors: vec![],
            },
        ],
        nodes: vec![
            parameter,
            literal,
            cmp,
            guard(40, GuardKind::Entry),
            node(50, 23, 0, &[30]),
            node(60, 24, 0, &[]),
            node(70, 24, 0, &[]),
            guard(80, GuardKind::Internal),
            node(90, 24, 0, &[]),
        ],
    };
    if looping {
        r.blocks[0].successors = vec![400];
        r.nodes[4] = node(50, 24, 0, &[]);
        r.blocks[1].successors = vec![400];
        r.blocks[2].successors = vec![];
        r.blocks[3].successors = vec![200, 300];
        r.nodes[8] = node(90, 23, 0, &[30]);
    }
    r.artifact_hash = r.computed_hash();
    r
}
fn verify(mut r: CfgRequest) -> GuardDecision {
    r.artifact_hash = r.computed_hash();
    verify_primir_cfg(&r)
}
fn denied(r: CfgRequest) {
    let d = verify(r);
    assert!(d.elidable_internal_guard_ids.is_empty(), "{d:?}");
    assert!(!d.claimset_verified, "{d:?}");
}
#[test]
fn diamond_and_loop_header_are_proved_in_kernel() {
    for looping in [false, true] {
        let d = verify(fixture(looping));
        assert_eq!(d.elidable_internal_guard_ids, vec![80], "{d:?}");
        assert!(d.claimset_verified, "{d:?}");
        assert_eq!(d.correspondence_tier, "native_compiler_artifact_bound");
        assert_eq!(d.rejected_guards.len(), 1);
        assert_eq!(d.rejected_guards[0].guard_id, 40);
        assert!(d.diagnostics.is_empty(), "{d:?}");
    }
}
#[test]
fn sibling_guard_cannot_justify_elision() {
    let mut r = fixture(false);
    r.blocks[0].nodes.retain(|id| *id != 40);
    r.blocks[1].nodes.insert(0, 40);
    denied(r);
}
#[test]
fn effects_on_either_diamond_arm_invalidate_hypotheses() {
    for block in [1, 2] {
        let mut r = fixture(false);
        r.blocks[block].nodes.insert(0, 99);
        let mut effect = node(99, 27, 0, &[]);
        effect.effect_mask = 1;
        r.nodes.push(effect);
        denied(r);
    }
}
#[test]
fn backedge_effect_invalidates_entry_hypothesis() {
    let mut r = fixture(true);
    r.blocks[1].nodes.insert(0, 99);
    let mut effect = node(99, 27, 0, &[]);
    effect.effect_mask = 1;
    r.nodes.push(effect);
    denied(r);
}
#[test]
fn same_block_effect_invalidates_hypothesis() {
    let mut r = fixture(false);
    r.blocks[0].nodes.insert(4, 99);
    let mut effect = node(99, 27, 0, &[]);
    effect.effect_mask = 1;
    r.nodes.push(effect);
    denied(r);
}
#[test]
fn tampered_identity_is_rejected() {
    let mut r = fixture(false);
    r.nodes[1].value = Some("255".into());
    assert!(!verify_primir_cfg(&r).diagnostics.is_empty());
    for field in [0, 1] {
        let mut r = fixture(false);
        if field == 0 {
            r.compiler_build_id.clear();
        } else {
            r.source_digest.clear();
        }
        denied(r);
    }
}
#[test]
fn malformed_sparse_references_fail_closed() {
    for case in 0..7 {
        let mut r = fixture(false);
        match case {
            0 => r.nodes[2].args[0] = 777,
            1 => r.blocks[1].successors = vec![999],
            2 => r.nodes[1].id = 10,
            3 => r.blocks[2].id = 200,
            4 => r.nodes[2].args[0] = 30,
            5 => r.blocks[1].nodes.insert(0, 80),
            _ => r.blocks.push(CfgBlock {
                id: 999,
                nodes: vec![999],
                successors: vec![],
            }),
        }
        denied(r);
    }
}
#[test]
fn signed_fp_and_unsupported_semantics_fail_closed() {
    for rep in [8, 10, 11, 12, 13, 14, 15, 16] {
        let mut r = fixture(false);
        r.nodes[0].val_rep = rep;
        denied(r);
    }
    for op in [
        1, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 29, 30, 31, 32,
    ] {
        let mut r = fixture(false);
        r.nodes[0].op = op;
        denied(r);
    }
    let mut r = fixture(false);
    r.nodes[0].val_rep = 8;
    r.nodes[0].subop = 0;
    r.nodes[0].value = Some("9223372036854775808".into());
    denied(r);
}
#[test]
fn unsigned_overflow_cannot_be_assumed_from_later_guard() {
    let mut r = fixture(false);
    let mut one = node(96, 0, 3, &[]);
    one.value = Some("1".into());
    let add = node(97, 2, 3, &[10, 96]);
    r.blocks[0].nodes.splice(3..3, [96, 97]);
    r.nodes.extend([one, add]);
    denied(r);
}
#[test]
fn canonicalization_sorts_records_and_binds_all_fields() {
    let r = fixture(false);
    let hash = r.computed_hash();
    let mut reordered = r.clone();
    reordered.blocks.reverse();
    reordered.nodes.reverse();
    assert_eq!(hash, reordered.computed_hash());
    let mut changed = r.clone();
    changed.nodes[3].deopt_anchor = Some(901);
    assert_ne!(hash, changed.computed_hash());
    let mut changed = r;
    changed.nodes[3].effect_mask = 1;
    assert_ne!(hash, changed.computed_hash());
}
#[test]
fn strict_json_rejects_duplicates_unknown_and_trailing_content() {
    for input in [
        "{}",
        "{\"schema_version\":\"x\",\"schema_version\":\"y\"}",
        "{}{}",
        "{\"unknown\":true}",
        "{\"entry_block\":4294967296}",
    ] {
        let out = verify_primir_cfg_json(input);
        assert!(out.contains("\"claimset_verified\":false"), "{out}");
    }
}

#[test]
fn entry_guard_never_elided_without_internal_candidates() {
    let mut r = fixture(false);
    r.nodes[7].elide = false;
    let d = verify(r);
    assert!(d.elidable_internal_guard_ids.is_empty());
    assert!(!d.claimset_verified);
    assert_eq!(d.rejected_guards[0].guard_id, 40);
}
#[test]
fn verified_internal_guards_and_safe_arithmetic_compose() {
    let mut r = fixture(false);
    let mut one = node(96, 0, 3, &[]);
    one.value = Some("1".into());
    let add = node(97, 2, 3, &[10, 96]);
    r.blocks[3].nodes.splice(1..1, [96, 97, 98]);
    r.nodes.extend([one, add, guard(98, GuardKind::Internal)]);
    let d = verify(r);
    assert_eq!(d.elidable_internal_guard_ids, vec![80, 98], "{d:?}");
    assert!(d.claimset_verified);
}
#[test]
fn request_wide_failure_clears_prior_admission() {
    let mut r = fixture(false);
    let mut one = node(96, 0, 3, &[]);
    one.value = Some("255".into());
    let add = node(97, 2, 3, &[10, 96]);
    r.blocks[3].nodes.splice(1..1, [96, 97]);
    r.nodes.extend([one, add]);
    denied(r);
}
#[test]
fn guard_shapes_and_parameter_invariants_fail_closed() {
    for case in 0..8 {
        let mut r = fixture(false);
        match case {
            0 => r.nodes[7].deopt_anchor = None,
            1 => r.nodes[7].guard_kind = None,
            2 => r.nodes[7].val_rep = 1,
            3 => r.nodes[7].effect_mask = 1,
            4 => r.nodes[2].val_rep = 3,
            5 => r.nodes[0].value = Some("injected()".into()),
            6 => r.nodes[1].value = Some("256".into()),
            _ => r.nodes[7].args = vec![10],
        }
        denied(r);
    }
}
