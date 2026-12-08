// SPDX-License-Identifier: BSD-2-Clause

use leanker::{CheckOptions, check_ndjson};

const BENCH_EXPORT: &[u8] = br#"{"in":1,"str":{"pre":0,"str":"u"}}
{"il":1,"param":1}
{"ie":0,"sort":1}
{"il":2,"succ":1}
{"ie":1,"sort":2}
{"in":2,"str":{"pre":0,"str":"x"}}
{"bvar":0,"ie":2}
{"forallE":{"binderInfo":"default","body":1,"name":2,"type":1},"ie":3}
{"ie":4,"lam":{"binderInfo":"default","body":2,"name":2,"type":1}}
{"in":3,"str":{"pre":0,"str":"idSort"}}
{"def":{"all":[3],"hints":"abbrev","levelParams":[1],"name":3,"safety":"safe","type":3,"value":4}}
"#;

fn main() {
    let opts = CheckOptions {
        jobs: 1,
        ..CheckOptions::default()
    };
    let rep = check_ndjson(BENCH_EXPORT, &opts).expect("bench check");
    println!("{{\"ok\":true,\"constants\":{}}}", rep.constants);
}
