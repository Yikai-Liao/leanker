// SPDX-License-Identifier: BSD-2-Clause
//! Integration conformance test target.

use leanker::syntax::{mk_app, mk_bvar, mk_const, mk_lam, mk_pi};
use std::fs;
use std::path::Path;

use leanker::{
    BinderInfo, CheckOptions, ImporterSession, TypeChecker, check_bytes_auto, check_leanker_frame,
    check_ndjson, pack_ndjson_to_leanker,
};

const MINIMAL_GOOD: &[u8] = br#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"u"}}
{"il":1,"param":1}
{"ie":0,"sort":1}
{"in":2,"str":{"pre":0,"str":"idType"}}
{"in":3,"str":{"pre":0,"str":"a"}}
{"bvar":0,"ie":1}
{"il":2,"succ":1}
{"ie":4,"sort":2}
{"ie":3,"lam":{"binderInfo":"default","body":1,"name":3,"type":4}}
{"forallE":{"binderInfo":"default","body":4,"name":3,"type":4},"ie":5}
{"def":{"all":[2],"hints":"abbrev","levelParams":[1],"name":2,"safety":"safe","type":5,"value":3}}
"#;

#[test]
fn pack_and_verify_roundtrip_and_policy_gates() {
    let mut opts = CheckOptions {
        jobs: 2,
        allowed_axioms: Some(Vec::new()),
        required_constants: vec!["idType".to_owned()],
        ..CheckOptions::default()
    };
    let rep = check_ndjson(MINIMAL_GOOD, &opts).expect("valid minimal export");
    assert_eq!(rep.constants, 1);
    assert!(rep.axioms.is_empty());

    let packed = pack_ndjson_to_leanker(MINIMAL_GOOD, &opts).expect("pack .leanker");
    let rep2 = check_leanker_frame(&packed, &opts).expect("verify .leanker");
    assert_eq!(rep2.constants, 1);
    let rep3 = check_bytes_auto(&packed, &opts).expect("auto-detect .leanker");
    assert_eq!(rep3.declarations, 1);

    opts.required_constants
        .push("NonExistentTheorem".to_owned());
    assert!(check_leanker_frame(&packed, &opts).is_err());
}

const QUOT_SYNTH_REUSE_GOOD: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"Eq"}}
{"in":2,"str":{"pre":0,"str":"u_1"}}
{"il":1,"param":2}
{"in":3,"str":{"pre":0,"str":"α"}}
{"ie":0,"sort":1}
{"in":4,"str":{"pre":0,"str":"a"}}
{"in":5,"str":{"pre":4,"str":"_@"}}
{"in":6,"str":{"pre":5,"str":"_internal"}}
{"in":7,"str":{"pre":6,"str":"_hyg"}}
{"in":8,"num":{"i":0,"pre":7}}
{"bvar":0,"ie":1}
{"bvar":1,"ie":2}
{"ie":3,"sort":0}
{"forallE":{"binderInfo":"default","body":3,"name":8,"type":2},"ie":4}
{"forallE":{"binderInfo":"default","body":4,"name":8,"type":1},"ie":5}
{"forallE":{"binderInfo":"implicit","body":5,"name":3,"type":0},"ie":6}
{"in":9,"str":{"pre":1,"str":"refl"}}
{"const":{"name":1,"us":[1]},"ie":7}
{"app":{"arg":2,"fn":7},"ie":8}
{"app":{"arg":1,"fn":8},"ie":9}
{"app":{"arg":1,"fn":9},"ie":10}
{"forallE":{"binderInfo":"default","body":10,"name":4,"type":1},"ie":11}
{"forallE":{"binderInfo":"implicit","body":11,"name":3,"type":0},"ie":12}
{"in":10,"str":{"pre":1,"str":"rec"}}
{"in":11,"str":{"pre":0,"str":"u"}}
{"il":2,"param":11}
{"in":12,"str":{"pre":0,"str":"motive"}}
{"in":13,"str":{"pre":0,"str":"t"}}
{"bvar":2,"ie":13}
{"app":{"arg":13,"fn":7},"ie":14}
{"app":{"arg":2,"fn":14},"ie":15}
{"app":{"arg":1,"fn":15},"ie":16}
{"ie":17,"sort":2}
{"forallE":{"binderInfo":"default","body":17,"name":13,"type":16},"ie":18}
{"forallE":{"binderInfo":"default","body":18,"name":8,"type":2},"ie":19}
{"in":14,"str":{"pre":0,"str":"refl"}}
{"app":{"arg":2,"fn":1},"ie":20}
{"const":{"name":9,"us":[1]},"ie":21}
{"app":{"arg":13,"fn":21},"ie":22}
{"app":{"arg":2,"fn":22},"ie":23}
{"app":{"arg":23,"fn":20},"ie":24}
{"bvar":3,"ie":25}
{"bvar":4,"ie":26}
{"app":{"arg":26,"fn":7},"ie":27}
{"app":{"arg":25,"fn":27},"ie":28}
{"app":{"arg":1,"fn":28},"ie":29}
{"app":{"arg":2,"fn":25},"ie":30}
{"app":{"arg":1,"fn":30},"ie":31}
{"forallE":{"binderInfo":"default","body":31,"name":13,"type":29},"ie":32}
{"forallE":{"binderInfo":"implicit","body":32,"name":8,"type":25},"ie":33}
{"forallE":{"binderInfo":"default","body":33,"name":14,"type":24},"ie":34}
{"forallE":{"binderInfo":"implicit","body":34,"name":12,"type":19},"ie":35}
{"forallE":{"binderInfo":"implicit","body":35,"name":8,"type":1},"ie":36}
{"forallE":{"binderInfo":"implicit","body":36,"name":3,"type":0},"ie":37}
{"ie":38,"lam":{"binderInfo":"default","body":1,"name":14,"type":24}}
{"ie":39,"lam":{"binderInfo":"default","body":38,"name":12,"type":19}}
{"ie":40,"lam":{"binderInfo":"default","body":39,"name":8,"type":1}}
{"ie":41,"lam":{"binderInfo":"implicit","body":40,"name":3,"type":0}}
{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[2],"name":9,"numFields":0,"numParams":2,"type":12}],"recs":[{"all":[1],"isUnsafe":false,"k":true,"levelParams":[11,2],"name":10,"numIndices":1,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":9,"nfields":0,"rhs":41}],"type":37}],"types":[{"all":[1],"ctors":[9],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[2],"name":1,"numIndices":1,"numNested":0,"numParams":2,"type":6}]}}
{"in":15,"str":{"pre":0,"str":"Quot"}}
{"in":16,"str":{"pre":0,"str":"r"}}
{"forallE":{"binderInfo":"default","body":17,"name":16,"type":5},"ie":42}
{"forallE":{"binderInfo":"implicit","body":42,"name":3,"type":17},"ie":43}
{"quot":{"kind":"type","levelParams":[11],"name":15,"type":43}}
{"in":17,"str":{"pre":15,"str":"mk"}}
{"const":{"name":15,"us":[2]},"ie":44}
{"app":{"arg":13,"fn":44},"ie":45}
{"app":{"arg":2,"fn":45},"ie":46}
{"forallE":{"binderInfo":"default","body":46,"name":4,"type":2},"ie":47}
{"forallE":{"binderInfo":"default","body":47,"name":16,"type":5},"ie":48}
{"forallE":{"binderInfo":"implicit","body":48,"name":3,"type":17},"ie":49}
{"quot":{"kind":"ctor","levelParams":[11],"name":17,"type":49}}
{"in":18,"str":{"pre":15,"str":"lift"}}
{"in":19,"str":{"pre":0,"str":"v"}}
{"il":3,"param":19}
{"in":20,"str":{"pre":0,"str":"β"}}
{"ie":50,"sort":3}
{"in":21,"str":{"pre":0,"str":"f"}}
{"forallE":{"binderInfo":"default","body":2,"name":4,"type":13},"ie":51}
{"in":22,"str":{"pre":0,"str":"b"}}
{"app":{"arg":2,"fn":26},"ie":52}
{"app":{"arg":1,"fn":52},"ie":53}
{"const":{"name":1,"us":[3]},"ie":54}
{"app":{"arg":26,"fn":54},"ie":55}
{"app":{"arg":13,"fn":25},"ie":56}
{"app":{"arg":56,"fn":55},"ie":57}
{"app":{"arg":30,"fn":57},"ie":58}
{"forallE":{"binderInfo":"default","body":58,"name":4,"type":53},"ie":59}
{"forallE":{"binderInfo":"default","body":59,"name":22,"type":26},"ie":60}
{"forallE":{"binderInfo":"default","body":60,"name":4,"type":25},"ie":61}
{"app":{"arg":26,"fn":44},"ie":62}
{"app":{"arg":25,"fn":62},"ie":63}
{"forallE":{"binderInfo":"default","body":25,"name":4,"type":63},"ie":64}
{"forallE":{"binderInfo":"default","body":64,"name":4,"type":61},"ie":65}
{"forallE":{"binderInfo":"default","body":65,"name":21,"type":51},"ie":66}
{"forallE":{"binderInfo":"implicit","body":66,"name":20,"type":50},"ie":67}
{"forallE":{"binderInfo":"implicit","body":67,"name":16,"type":5},"ie":68}
{"forallE":{"binderInfo":"implicit","body":68,"name":3,"type":17},"ie":69}
{"quot":{"kind":"lift","levelParams":[11,19],"name":18,"type":69}}
{"in":23,"str":{"pre":15,"str":"ind"}}
{"app":{"arg":2,"fn":44},"ie":70}
{"app":{"arg":1,"fn":70},"ie":71}
{"forallE":{"binderInfo":"default","body":3,"name":4,"type":71},"ie":72}
{"in":24,"str":{"pre":0,"str":"mk"}}
{"const":{"name":17,"us":[2]},"ie":73}
{"app":{"arg":25,"fn":73},"ie":74}
{"app":{"arg":13,"fn":74},"ie":75}
{"app":{"arg":1,"fn":75},"ie":76}
{"app":{"arg":76,"fn":2},"ie":77}
{"forallE":{"binderInfo":"default","body":77,"name":4,"type":13},"ie":78}
{"in":25,"str":{"pre":0,"str":"q"}}
{"app":{"arg":25,"fn":44},"ie":79}
{"app":{"arg":13,"fn":79},"ie":80}
{"app":{"arg":1,"fn":13},"ie":81}
{"forallE":{"binderInfo":"default","body":81,"name":25,"type":80},"ie":82}
{"forallE":{"binderInfo":"default","body":82,"name":24,"type":78},"ie":83}
{"forallE":{"binderInfo":"implicit","body":83,"name":20,"type":72},"ie":84}
{"forallE":{"binderInfo":"implicit","body":84,"name":16,"type":5},"ie":85}
{"forallE":{"binderInfo":"implicit","body":85,"name":3,"type":17},"ie":86}
{"quot":{"kind":"ind","levelParams":[11],"name":23,"type":86}}
{"in":26,"str":{"pre":0,"str":"quotMkType"}}
{"def":{"all":[26],"hints":"opaque","levelParams":[11],"name":26,"safety":"safe","type":49,"value":73}}
"#;

#[test]
fn quot_synthesized_expr_reuse_stays_synced_in_wf_cache() {
    let opts = CheckOptions::default();
    let rep = check_ndjson(QUOT_SYNTH_REUSE_GOOD.as_bytes(), &opts).expect("valid quotient export");
    assert_eq!(rep.declarations, 6);
}

#[test]
fn arena_smoke_if_configured() {
    let Some(dir) = std::env::var_os("LEANKER_ARENA_TESTS_DIR") else {
        return;
    };
    let arena = Path::new(&dir);
    if !arena.exists() {
        return;
    }
    let opts = CheckOptions::default();
    let good = fs::read(arena.join("good/tutorial/131_quotIndReduction.ndjson")).unwrap();
    assert!(check_ndjson(&good, &opts).is_ok());
    let bad = fs::read(arena.join("bad/tutorial/100_ruleKbad.ndjson")).unwrap();
    assert!(check_ndjson(&bad, &opts).is_err());
}

#[test]
fn wasm_budget_512kib_stack_handles_50k_deep_terms() {
    let handle = std::thread::Builder::new()
        .name("wasm-512kib".to_owned())
        .stack_size(512 * 1024)
        .spawn(|| {
            let seed = br#"{"in":1,"str":{"pre":0,"str":"P"}}
{"in":2,"str":{"pre":0,"str":"wrap"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":2,"forallE":{"name":0,"type":1,"body":1,"binderInfo":"default"}}
{"ie":3,"forallE":{"name":0,"type":2,"body":2,"binderInfo":"default"}}
{"axiom":{"name":2,"levelParams":[],"type":3,"isUnsafe":false}}
"#;
            let mut sess = ImporterSession::new();
            sess.ingest_ndjson(seed, &CheckOptions::default())
                .expect("seed env");
            let mut env = sess.env;
            let p_name = leanker::syntax::intern_dotted_name(&mut env.names, "P");
            let wrap_name = leanker::syntax::intern_dotted_name(&mut env.names, "wrap");
            let p_const = mk_const(&mut env.exprs, &env.levels, p_name, &[]);
            let p_to_p = mk_pi(&mut env.exprs, 0, BinderInfo::Default, p_const, p_const);
            let wrap_c = mk_const(&mut env.exprs, &env.levels, wrap_name, &[]);

            let b0 = mk_bvar(&mut env.exprs, 0);
            let mut cur = mk_lam(&mut env.exprs, 0, BinderInfo::Default, p_const, b0);
            for _ in 0..25_000 {
                let w1 = mk_app(&mut env.exprs, wrap_c, cur);
                let w2 = mk_app(&mut env.exprs, w1, b0);
                cur = mk_lam(&mut env.exprs, 0, BinderInfo::Default, p_const, w2);
            }

            let id_fn = mk_lam(&mut env.exprs, 0, BinderInfo::Default, p_const, b0);
            let mut chain_a = id_fn;
            let mut chain_b = id_fn;
            for _ in 0..25_000 {
                chain_a = mk_app(&mut env.exprs, wrap_c, chain_a);
                chain_b = mk_app(&mut env.exprs, wrap_c, chain_b);
            }

            env.seal_shared();
            let mut tc = TypeChecker::new(&env);
            let inferred = tc
                .infer_type(cur)
                .expect("50k deep infer_type on 512 KiB stack");
            assert!(tc.is_def_eq(inferred, p_to_p).expect("def_eq p_to_p"));
            assert!(
                tc.is_def_eq(chain_a, chain_b)
                    .expect("25k rigid congr on 512 KiB stack")
            );
        })
        .expect("spawn 512 KiB thread");
    handle
        .join()
        .expect("512 KiB thread must not overflow stack");
}

#[test]
fn s0_syntax_nat_free_functions_preserve_canonical_karatsuba_and_alloc_bounds() {
    use leanker::syntax::{
        NatLit, nat_add, nat_bitwise, nat_div_rem, nat_from_u32_limbs, nat_gcd, nat_mul, nat_pow,
        nat_pred, nat_shl, nat_shr, nat_sub, nat_succ, parse_decimal_nat,
    };

    assert_eq!(nat_from_u32_limbs(&[0, 0, 0, 0]), NatLit::ZERO);
    assert_eq!(nat_from_u32_limbs(&[7, 0, 0, 0]), NatLit::from_u64(7));

    let u64_max = NatLit::from_u64(u64::MAX);
    let two_64 = nat_succ(&u64_max);
    assert_eq!(nat_pred(&two_64), Some(u64_max.clone()));
    assert_eq!(nat_pred(&NatLit::ZERO), None);
    assert_eq!(
        nat_div_rem(&two_64, &NatLit::ZERO),
        (NatLit::ZERO, two_64.clone())
    );

    // Cross the 32-limb (2,048-bit) Karatsuba threshold and verify exact Knuth-D inversion.
    let big_a = nat_add(
        &nat_shl(
            &NatLit::from_u64(0x9E37_79B9_7F4A_7C15),
            &NatLit::from_u64(2300),
        )
        .unwrap(),
        &parse_decimal_nat("1234567890123456789012345678901234567890123456789").unwrap(),
    );
    let big_b = nat_add(
        &nat_shl(
            &NatLit::from_u64(0xD1B5_4A32_D192_ED03),
            &NatLit::from_u64(2117),
        )
        .unwrap(),
        &NatLit::from_u64(99_999_989),
    );
    let prod = nat_mul(&big_a, &big_b);
    let rem_seed = NatLit::from_u64(42_424_242);
    let dividend = nat_add(&prod, &rem_seed);
    let (q, r) = nat_div_rem(&dividend, &big_b);
    assert_eq!(q, big_a);
    assert_eq!(r, rem_seed);
    assert_eq!(nat_sub(&dividend, &rem_seed), prod);
    assert_eq!(
        nat_sub(&NatLit::from_u64(5), &NatLit::from_u64(9)),
        NatLit::ZERO
    );

    // Bitwise & shift round-trip + Euclidean GCD + anti-OOM MAX_ALLOC_BITS guard.
    assert_eq!(
        nat_shr(
            &nat_shl(&big_a, &NatLit::from_u64(73)).unwrap(),
            &NatLit::from_u64(73)
        ),
        big_a
    );
    let xored = nat_bitwise(&big_a, &big_b, |x, y| x ^ y);
    assert_eq!(nat_bitwise(&xored, &big_b, |x, y| x ^ y), big_a);
    assert_eq!(
        nat_gcd(&NatLit::from_u64(1071), &NatLit::from_u64(462)),
        NatLit::from_u64(21)
    );
    assert!(nat_pow(&NatLit::from_u64(2), &NatLit::from_u64(1 << 27)).is_none());
    assert!(nat_shl(&NatLit::ONE, &NatLit::from_u64((1 << 26) + 1)).is_none());
}
