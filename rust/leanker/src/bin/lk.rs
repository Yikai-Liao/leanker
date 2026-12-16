// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! `lk` CLI: Python-to-Lean-4 compiler, `.olean`/NDJSON lifter, and `comparator.json` auditor.

use std::env;
use std::process::ExitCode;

use leanker::driver::run_json_cmd;

fn usage() -> &'static str {
    "Usage:
  lk json '<json_request>'
  lk verify [--foundation <ndjson>] [--challenge <ndjson> --comparator <json>] <module.py...>"
}

fn esc(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            _ => o.push(c),
        }
    }
    o.push('"');
    o
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(cmd) = args.first().map(String::as_str) else {
        eprintln!("{}", usage());
        return ExitCode::from(2);
    };
    match cmd {
        "json" => {
            let Some(payload) = args.get(1) else {
                eprintln!("error: missing JSON argument\n{}", usage());
                return ExitCode::from(2);
            };
            let out = run_json_cmd(payload);
            println!("{out}");
            if out.contains("\"ok\":true") {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        "verify" | "check" | "audit" => {
            let mut foundation = None;
            let mut challenge = None;
            let mut comparator = None;
            let mut sources = Vec::new();
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--foundation" => {
                        i += 1;
                        foundation = args.get(i).cloned();
                    }
                    "--challenge" => {
                        i += 1;
                        challenge = args.get(i).cloned();
                    }
                    "--comparator" => {
                        i += 1;
                        comparator = args.get(i).cloned();
                    }
                    p => sources.push(esc(p)),
                }
                i += 1;
            }
            let mut fields = vec![
                format!(
                    "\"cmd\":{:?}",
                    if cmd == "check" { "check" } else { "verify" }
                ),
                format!("\"sources\":[{}]", sources.join(",")),
            ];
            if let Some(f) = foundation {
                fields.push(format!("\"foundation_ndjson\":{}", esc(&f)));
            }
            if let Some(c) = challenge {
                fields.push(format!("\"challenge_ndjson\":{}", esc(&c)));
            }
            if let Some(cp) = comparator {
                fields.push(format!("\"comparator_json\":{}", esc(&cp)));
            }
            let req = format!("{{{}}}", fields.join(","));
            let out = run_json_cmd(&req);
            println!("{out}");
            if out.contains("\"ok\":true") {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        _ => {
            eprintln!("{}", usage());
            ExitCode::from(2)
        }
    }
}
