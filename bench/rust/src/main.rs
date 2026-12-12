// SPDX-License-Identifier: BSD-2-Clause

//! End-to-end latency for a fresh, axiom-free Lean export.

mod benchkit_sdk;

use bench_kernel::{CheckOptions, CheckReport, check_ndjson, check_ndjson_reader};
use benchkit_sdk::{CaseDef, Kernel, VerifyResult, black_box};
use std::fmt::Write;

// ∀ P : Prop, P → P, with proof fun P h => h.
const IDENTITY: &str = r#"{"ie":0,"sort":0}
{"bvar":0,"ie":1}
{"bvar":1,"ie":2}
{"forallE":{"binderInfo":"default","body":2,"name":0,"type":1},"ie":3}
{"forallE":{"binderInfo":"default","body":3,"name":0,"type":0},"ie":4}
{"ie":5,"lam":{"binderInfo":"default","body":1,"name":0,"type":1}}
{"ie":6,"lam":{"binderInfo":"default","body":5,"name":0,"type":0}}
"#;

struct Proofs {
    reader: bool,
    expected_decls: usize,
    input: String,
    options: CheckOptions,
    last: Option<CheckReport>,
}

impl Kernel for Proofs {
    fn run_batch(&mut self, batch: usize) {
        for _ in 0..batch {
            let input = black_box(self.input.as_bytes());
            let report = if self.reader {
                check_ndjson_reader(input, &self.options)
            } else {
                check_ndjson(input, &self.options)
            };
            self.last = Some(black_box(report.expect("valid identity proofs")));
        }
    }

    fn verify(&mut self, _: usize) -> VerifyResult {
        let report = self.last.as_ref().expect("missing check report");
        let count = self.expected_decls;
        let ok =
            report.declarations == count && report.constants == count && report.axioms.is_empty();
        VerifyResult {
            ok,
            digest: (report.declarations as u64) << 32 | report.constants as u64,
            aux: Default::default(),
            peak_extra_bytes: None,
            error: if ok {
                String::new()
            } else {
                format!("unexpected report {report:?}")
            },
        }
    }
}

fn case(first: usize, width: usize) -> CaseDef {
    let range = format!("{first}-{}", first + width - 1);
    CaseDef {
        id: format!("check_ndjson/{range}@serial"),
        operation: "check_ndjson".into(),
        axes: [("declarations".into(), range)].into(),
        work_units: 1,
        unit: "calls".into(),
        columns: vec!["leanker/serial".into(), "reader/serial".into()],
        prepare: Box::new(move |column, seed| {
            let reader = match column {
                "leanker/serial" => false,
                "reader/serial" => true,
                _ => return Err(format!("unknown column {column}")),
            };
            let count = first + (seed % width as u64) as usize;
            let mut input = IDENTITY.to_owned();
            let mut names = Vec::with_capacity(count);
            for i in 1..=count {
                let name = format!("prop_{seed:016x}_{i}");
                writeln!(input, r#"{{"in":{i},"str":{{"pre":0,"str":"{name}"}}}}"#).unwrap();
                // Every theorem after the first must resolve its predecessor.
                let value = 5 + i;
                if i > 1 {
                    let prev = i - 1;
                    writeln!(
                        input,
                        r#"{{"ie":{value},"const":{{"name":{prev},"us":[]}}}}"#
                    )
                    .unwrap();
                }
                writeln!(
                    input,
                    r#"{{"thm":{{"levelParams":[],"name":{i},"type":4,"value":{value}}}}}"#
                )
                .unwrap();
                names.push(name);
            }
            Ok(Box::new(Proofs {
                reader,
                expected_decls: count,
                input,
                last: None,
                options: CheckOptions {
                    jobs: 1,
                    allowed_axioms: Some(vec![]),
                    required_constants: names,
                },
            }))
        }),
    }
}

fn cone_case(first: usize, width: usize) -> CaseDef {
    let range = format!("{first}-{}", first + width - 1);
    CaseDef {
        id: format!("check_ndjson_cone/{range}@serial"),
        operation: "check_ndjson_cone".into(),
        axes: [("declarations".into(), range)].into(),
        work_units: 1,
        unit: "calls".into(),
        columns: vec!["leanker/serial".into(), "reader/serial".into()],
        prepare: Box::new(move |column, seed| {
            let reader = match column {
                "leanker/serial" => false,
                "reader/serial" => true,
                _ => return Err(format!("unknown column {column}")),
            };
            let count = first + (seed % width as u64) as usize;
            let mut input = IDENTITY.to_owned();
            writeln!(input, r#"{{"ie":7,"app":{{"fn":6,"arg":4}}}}"#).unwrap();
            let mut next_ie = 8usize;
            let cone_tip = 8usize.min(count);
            let mut target_name = String::new();
            for i in 1..=count {
                let name = format!("cone_{seed:016x}_{i}");
                if i == cone_tip {
                    target_name.clone_from(&name);
                }
                writeln!(input, r#"{{"in":{i},"str":{{"pre":0,"str":"{name}"}}}}"#).unwrap();
                let mut cur = if i == 1 || i == cone_tip + 1 {
                    6usize
                } else {
                    let prev = i - 1;
                    let cid = next_ie;
                    next_ie += 1;
                    writeln!(input, r#"{{"ie":{cid},"const":{{"name":{prev},"us":[]}}}}"#).unwrap();
                    cid
                };
                for _ in 0..8 {
                    let aid = next_ie;
                    next_ie += 1;
                    writeln!(input, r#"{{"ie":{aid},"app":{{"fn":7,"arg":{cur}}}}}"#).unwrap();
                    cur = aid;
                }
                writeln!(
                    input,
                    r#"{{"thm":{{"levelParams":[],"name":{i},"type":4,"value":{cur}}}}}"#
                )
                .unwrap();
            }
            Ok(Box::new(Proofs {
                reader,
                expected_decls: count,
                input,
                last: None,
                options: CheckOptions {
                    jobs: 1,
                    allowed_axioms: Some(vec![]),
                    required_constants: vec![target_name],
                },
            }))
        }),
    }
}

fn main() {
    std::process::exit(benchkit_sdk::run_cli(
        &[case(1, 8), case(257, 256), cone_case(257, 256)],
        "rustc",
        "release",
    ));
}
