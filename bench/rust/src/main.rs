// SPDX-License-Identifier: BSD-2-Clause

//! `benchkit.ipc.v1` benchmark worker for `leanker` (`kernel_ndjson_verify`,
//! `kernel_def_eq_whnf`).

mod benchkit_sdk;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::hint::black_box;

use benchkit_sdk::{CaseDef, Kernel, VerifyResult, run_cli};
use leanker::{CheckOptions, Environment, ExprId, TypeChecker, check_ndjson, check_ndjson_reader};

fn build_ndjson_fixture(num_decls: usize) -> Vec<u8> {
    let mut s = String::from(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"u\"}}\n\
         {\"il\":1,\"param\":1}\n\
         {\"il\":2,\"succ\":1}\n\
         {\"ie\":0,\"sort\":2}\n\
         {\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\
         {\"ie\":1,\"bvar\":0}\n\
         {\"ie\":2,\"forallE\":{\"name\":2,\"type\":0,\"body\":0,\"binderInfo\":\"default\"}}\n\
         {\"ie\":3,\"lam\":{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
    );
    let mut next_ie = 4usize;
    for i in 0..num_decls {
        let nm = 3 + i;
        let _ = writeln!(s, "{{\"in\":{nm},\"str\":{{\"pre\":0,\"str\":\"d_{i}\"}}}}");
        if i == 0 {
            let _ = writeln!(
                s,
                "{{\"def\":{{\"name\":{nm},\"levelParams\":[1],\"type\":2,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{nm}]}}}}"
            );
        } else {
            let prev_nm = nm - 1;
            let c_ie = next_ie;
            let app_ie = next_ie + 1;
            let lam_ie = next_ie + 2;
            next_ie += 3;
            let _ = writeln!(
                s,
                "{{\"ie\":{c_ie},\"const\":{{\"name\":{prev_nm},\"us\":[1]}}}}"
            );
            let _ = writeln!(s, "{{\"ie\":{app_ie},\"app\":{{\"fn\":{c_ie},\"arg\":1}}}}");
            let _ = writeln!(
                s,
                "{{\"ie\":{lam_ie},\"lam\":{{\"name\":2,\"type\":0,\"body\":{app_ie},\"binderInfo\":\"default\"}}}}"
            );
            let _ = writeln!(
                s,
                "{{\"def\":{{\"name\":{nm},\"levelParams\":[1],\"type\":2,\"value\":{lam_ie},\"hints\":{{\"regular\":{i}}},\"safety\":\"safe\",\"all\":[{nm}]}}}}"
            );
        }
    }
    s.into_bytes()
}

struct NdjsonVerifyKernel {
    use_reader: bool,
    payload: Vec<u8>,
    last_consts: usize,
}

impl Kernel for NdjsonVerifyKernel {
    fn run_batch(&mut self, batch: usize) {
        let opts = CheckOptions {
            jobs: 1,
            ..CheckOptions::default()
        };
        for _ in 0..batch {
            let rep = if self.use_reader {
                check_ndjson_reader(std::io::Cursor::new(black_box(&self.payload)), &opts)
                    .expect("ndjson reader verify")
            } else {
                check_ndjson(black_box(&self.payload), &opts).expect("ndjson verify")
            };
            self.last_consts = black_box(rep.constants);
        }
    }

    fn verify(&mut self, batch: usize) -> VerifyResult {
        self.run_batch(batch.max(1));
        let ok = self.last_consts >= 32;
        VerifyResult {
            ok,
            digest: self.last_consts as u64,
            aux: BTreeMap::new(),
            peak_extra_bytes: None,
            error: if ok {
                String::new()
            } else {
                "unexpected constant count".to_owned()
            },
        }
    }
}

struct DefEqWhnfKernel {
    env: Environment,
    pairs: Vec<(ExprId, ExprId)>,
    last_ok: u64,
}

impl DefEqWhnfKernel {
    fn new(depth: usize) -> Self {
        let bytes = build_ndjson_fixture(depth.max(4));
        let mut sess = leanker::ImporterSession::new();
        sess.ingest_ndjson(
            &bytes,
            &CheckOptions {
                jobs: 1,
                ..CheckOptions::default()
            },
        )
        .expect("seed whnf env");
        let mut env = sess.env;
        let sort1 = env.exprs.mk_sort(&env.levels, leanker::syntax::LEVEL_ONE);
        let mut pairs = Vec::with_capacity(depth);
        for i in 0..depth {
            let nm = leanker::syntax::intern_dotted_name(
                &mut env.names,
                &format!("d_{}", i % depth.max(4)),
            );
            let f = env
                .exprs
                .mk_const(&env.levels, nm, &[leanker::syntax::LEVEL_ONE]);
            let lhs = env.exprs.mk_app(f, sort1);
            pairs.push((lhs, sort1));
        }
        env.seal_shared();
        Self {
            env,
            pairs,
            last_ok: 0,
        }
    }
}

impl Kernel for DefEqWhnfKernel {
    fn run_batch(&mut self, batch: usize) {
        for _ in 0..batch {
            let mut tc = TypeChecker::new(&self.env);
            let mut acc = 0u64;
            for &(a, b) in &self.pairs {
                if tc.is_def_eq(black_box(a), black_box(b)).expect("def_eq") {
                    acc += 1;
                }
            }
            self.last_ok = black_box(acc);
        }
    }

    fn verify(&mut self, batch: usize) -> VerifyResult {
        self.run_batch(batch.max(1));
        let ok = self.last_ok == self.pairs.len() as u64;
        VerifyResult {
            ok,
            digest: self.last_ok,
            aux: BTreeMap::new(),
            peak_extra_bytes: None,
            error: String::new(),
        }
    }
}

fn main() {
    let cases = vec![
        CaseDef {
            id: "kernel_ndjson_verify/scale=decls_32@serial".to_owned(),
            operation: "kernel_ndjson_verify".to_owned(),
            axes: BTreeMap::from([("scale".to_owned(), "decls_32".to_owned())]),
            work_units: 32,
            unit: "items".to_owned(),
            columns: vec!["leanker/serial".to_owned(), "reader/serial".to_owned()],
            prepare: Box::new(|impl_id, _seed| {
                Ok(Box::new(NdjsonVerifyKernel {
                    use_reader: impl_id.starts_with("reader"),
                    payload: build_ndjson_fixture(32),
                    last_consts: 0,
                }))
            }),
        },
        CaseDef {
            id: "kernel_def_eq_whnf/scale=depth_32@serial".to_owned(),
            operation: "kernel_def_eq_whnf".to_owned(),
            axes: BTreeMap::from([("scale".to_owned(), "depth_32".to_owned())]),
            work_units: 32,
            unit: "ops".to_owned(),
            columns: vec!["leanker/serial".to_owned()],
            prepare: Box::new(|_impl_id, _seed| Ok(Box::new(DefEqWhnfKernel::new(32)))),
        },
    ];
    std::process::exit(run_cli(&cases, "rustc", "-C opt-level=3"));
}
