// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! `lk` CLI: Python-to-Lean-4 compiler, `.olean`/NDJSON lifter, and `comparator.json` auditor.

use std::env;
use std::process::ExitCode;

use leanker::driver::run_json_cmd;

fn usage() -> &'static str {
    "Usage:
  lk json '<json_request>'
  lk check|verify [--jobs N] [--require A,B] [--allow-axioms C,D] [--olean-root DIR] <source...>
  lk audit --against <spec> [--require A,B] [--allow-axioms C,D] [--jobs N] [--olean-root DIR] <candidate...>"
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
        "--version" | "-V" => {
            println!("lk {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        "--help" | "-h" | "help" => {
            println!("{}", usage());
            ExitCode::SUCCESS
        }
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
            let mut against = None;
            let mut comparator = None;
            let (mut jobs, mut require, mut allowed, mut roots) =
                (1usize, Vec::new(), Vec::new(), Vec::new());
            let mut sources = Vec::new();
            let mut i = 1;
            while i < args.len() {
                match args[i].as_str() {
                    "--against" => {
                        i += 1;
                        against = args.get(i).cloned();
                    }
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
                    "--jobs" => {
                        i += 1;
                        jobs = args.get(i).and_then(|v| v.parse().ok()).unwrap_or(1);
                    }
                    "--require" => {
                        i += 1;
                        require = args
                            .get(i)
                            .map(|s| s.split(',').map(str::to_owned).collect())
                            .unwrap_or_default();
                    }
                    "--allow-axioms" => {
                        i += 1;
                        allowed = args
                            .get(i)
                            .map(|s| s.split(',').map(str::to_owned).collect())
                            .unwrap_or_default();
                    }
                    "--olean-root" => {
                        i += 1;
                        roots.push(args.get(i).cloned().unwrap_or_default());
                    }
                    p => sources.push(esc(p)),
                }
                i += 1;
            }
            let mut fields = vec![
                format!(
                    "\"cmd\":{:?}",
                    if cmd == "audit" {
                        "audit_claims"
                    } else if cmd == "check" {
                        "check"
                    } else {
                        "verify"
                    }
                ),
                format!("\"sources\":[{}]", sources.join(",")),
            ];
            if let Some(f) = foundation {
                fields.push(format!("\"foundation_ndjson\":{}", esc(&f)));
            }
            if let Some(c) = challenge {
                fields.push(format!("\"challenge_ndjson\":{}", esc(&c)));
            }
            if cmd == "audit" {
                let Some(reference) = against else {
                    eprintln!("error: audit requires --against <spec>");
                    return ExitCode::from(2);
                };
                if sources.is_empty() {
                    eprintln!("error: audit requires at least one candidate");
                    return ExitCode::from(2);
                }
                fields.push(format!("\"against\":{}", esc(&reference)));
            }
            if let Some(cp) = comparator {
                fields.push(format!("\"comparator_json\":{}", esc(&cp)));
            }
            if cmd == "audit" {
                fields.push(format!("\"candidate\":[{}]", sources.join(",")));
            }
            fields.push(format!("\"jobs\":{jobs}"));
            if !require.is_empty() {
                fields.push(format!(
                    "\"require\":[{}]",
                    require.iter().map(|s| esc(s)).collect::<Vec<_>>().join(",")
                ));
            }
            if !allowed.is_empty() {
                fields.push(format!(
                    "\"allowed_axioms\":[{}]",
                    allowed.iter().map(|s| esc(s)).collect::<Vec<_>>().join(",")
                ));
            }
            if !roots.is_empty() {
                fields.push(format!(
                    "\"olean_roots\":[{}]",
                    roots.iter().map(|s| esc(s)).collect::<Vec<_>>().join(",")
                ));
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
