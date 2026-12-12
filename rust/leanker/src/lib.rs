// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! `leanker`: Invisible-bedrock Lean 4 formal verification kernel built on
//! `stria` (64B SIMD `InternTable`/`FlatMap`),
//! `flexser` (zero-staging SIMD NDJSON + 8B-aligned columnar `.leanker` frames),
//! `rayon` (work-stealing parallel runtime), and `tessera-order` (stable radix ordering).

mod audit;
pub mod driver;
pub mod env;
pub mod expr;
pub mod import;
pub mod induct;
pub mod io;
pub mod lang;
pub mod level;
pub mod nat;
pub mod olean;
pub mod perf;
pub mod solve;
pub mod tc;

pub use audit::ClaimSet;
pub use env::{
    ConstantInfo, DeclKind, DeclSigMeta, EnvMark, Environment, KernelError, NameArena, NameData,
    ParamMeta, QuotKind, RecRule, Reducibility, Safety,
};
pub use expr::{BankSlice, BinderInfo, ExprArena, ExprId, ExprKind, FVarId};
pub use import::{
    CheckOptions, CheckReport, ImporterSession, LEANKER_MAGIC, check_bytes_auto,
    check_leanker_frame, check_ndjson, check_ndjson_reader, pack_ndjson_to_leanker,
};
pub use level::{LevelArena, LevelData, LevelId, NameId};
pub use nat::NatLit;
pub use olean::{check_olean_bytes, check_olean_paths, check_path_auto};
pub use perf::{ArenaStats, DeclHotspot, NamespaceHotspot, PerfReport, StageTimings, TcCounters};
pub use tc::{ScopedTcSession, TypeChecker, WorkerTcSession};

#[cfg(test)]
mod tests {
    use super::*;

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
                let p_name = env.names.parse_dotted("P");
                let wrap_name = env.names.parse_dotted("wrap");
                let p_const = env.exprs.mk_const(&env.levels, p_name, &[]);
                let p_to_p = env.exprs.mk_pi(0, BinderInfo::Default, p_const, p_const);
                let wrap_c = env.exprs.mk_const(&env.levels, wrap_name, &[]);

                let b0 = env.exprs.mk_bvar(0);
                let mut cur = env.exprs.mk_lam(0, BinderInfo::Default, p_const, b0);
                for _ in 0..25_000 {
                    let w1 = env.exprs.mk_app(wrap_c, cur);
                    let w2 = env.exprs.mk_app(w1, b0);
                    cur = env.exprs.mk_lam(0, BinderInfo::Default, p_const, w2);
                }

                let id_fn = env.exprs.mk_lam(0, BinderInfo::Default, p_const, b0);
                let mut chain_a = id_fn;
                let mut chain_b = id_fn;
                for _ in 0..25_000 {
                    chain_a = env.exprs.mk_app(wrap_c, chain_a);
                    chain_b = env.exprs.mk_app(wrap_c, chain_b);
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
}
