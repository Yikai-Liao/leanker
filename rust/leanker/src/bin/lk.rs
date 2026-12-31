// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! `lk` CLI for kernel checking and independent claim audits.

use std::process::ExitCode;

use leanker::driver::run_json_cmd;

const USAGE: &str = "Usage:
  lk json '<json_request>'
  lk check|verify [--jobs N] [--require A,B] [--allow-axioms C,D] [--olean-root DIR] <artifact...>
  lk audit --against <reference> [--require A,B] [--allow-axioms C,D] [--jobs N] [--olean-root DIR] <candidate...>

Artifacts: .olean, .leanker, .ndjson";

fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn request(cmd: &str, args: &[String]) -> Result<String, String> {
    if cmd == "json" {
        return match args {
            [payload] => Ok(payload.clone()),
            _ => Err("json requires exactly one request argument".into()),
        };
    }
    let mut fields = vec![format!(
        "\"cmd\":{}",
        quote(match cmd {
            "audit" | "audit_claims" => "audit_claims",
            "check" | "verify" => cmd,
            _ => return Err(format!("unknown command {cmd}")),
        })
    )];
    let audit = matches!(cmd, "audit" | "audit_claims");
    let mut against = None;
    let mut roots = Vec::new();
    let mut paths = Vec::new();
    let mut flags = std::collections::HashSet::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        if !arg.starts_with('-') {
            paths.push(quote(arg));
            continue;
        }
        let key = match arg.as_str() {
            "--against" if audit => "against",
            "--jobs" => "jobs",
            "--require" => "require",
            "--allow-axioms" => "allowed_axioms",
            "--olean-root" => "olean_roots",
            _ => return Err(format!("unknown flag {arg}")),
        };
        let value = args
            .next()
            .filter(|v| !v.starts_with('-') && !v.is_empty())
            .ok_or_else(|| format!("missing value for {arg}"))?;
        if key != "olean_roots" && !flags.insert(key) {
            return Err(format!("duplicate flag {arg}"));
        }
        match key {
            "against" => against = Some(quote(value)),
            "jobs" => {
                let jobs = value
                    .parse::<usize>()
                    .map_err(|_| "--jobs requires an integer")?;
                fields.push(format!("\"jobs\":{jobs}"));
            }
            "olean_roots" => roots.push(quote(value)),
            _ => {
                if value.split(',').any(str::is_empty) {
                    return Err(format!("empty name in {arg}"));
                }
                let names = value.split(',').map(quote).collect::<Vec<_>>().join(",");
                fields.push(format!("\"{key}\":[{names}]"));
            }
        }
    }
    if paths.is_empty() {
        return Err("at least one artifact is required".into());
    }
    if audit {
        let against = against.ok_or("audit requires --against <reference>")?;
        fields.push(format!("\"against\":{against}"));
    }
    let key = if audit { "candidate" } else { "sources" };
    fields.push(format!("\"{key}\":[{}]", paths.join(",")));
    fields.push(format!("\"olean_roots\":[{}]", roots.join(",")));
    Ok(format!("{{{}}}", fields.join(",")))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [arg] if matches!(arg.as_str(), "--version" | "-V") => {
            println!("lk {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        [arg] if matches!(arg.as_str(), "--help" | "-h" | "help") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        [cmd, rest @ ..] => match request(cmd, rest) {
            Ok(request) => {
                let out = run_json_cmd(&request);
                println!("{out}");
                if out.starts_with("{\"ok\":true,") || out == "{\"ok\":true}" {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                }
            }
            Err(err) => {
                eprintln!("error: {err}\n{USAGE}");
                ExitCode::from(2)
            }
        },
        [] => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}
