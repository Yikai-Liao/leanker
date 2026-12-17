// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! `leanker` CLI: Lean 4 formal verification kernel (`check`, `audit`, `pack`, `serve`).

use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use leanker::{CheckOptions, ClaimSet, ImporterSession, check_path_auto, pack_ndjson_to_leanker};

fn usage() -> &'static str {
    "Usage:
  leanker check [--jobs N] [--json] [--profile] [--profile-top N] [--olean-root DIR] [--allow-axioms A,B] [--require C,D] <file...>
  leanker audit --against <reference> --require C,D [--jobs N] [--json] [--olean-root DIR] [--allow-axioms A,B] <file...>
  leanker pack  [--jobs N] <input.ndjson> <output.leanker>
  leanker serve [--jobs N] [base.ndjson|base.leanker]"
}

fn policy_names(raw: &str) -> Option<Vec<String>> {
    raw.split(',')
        .map(|item| {
            let name = item.trim();
            if name.starts_with('-') || name.split('.').any(str::is_empty) {
                None
            } else {
                Some(name.to_owned())
            }
        })
        .collect()
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CliMode {
    Check,
    Audit,
}

fn cmd_check(args: &[String], mode: CliMode) -> ExitCode {
    let mut reference: Option<PathBuf> = None;
    let mut opts = CheckOptions::default();
    let mut json_out = false;
    let mut olean_roots: Vec<PathBuf> = Vec::new();
    let mut files = Vec::new();
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--jobs" | "-j" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                    eprintln!("error: invalid --jobs value\n{}", usage());
                    return ExitCode::from(2);
                };
                opts.jobs = v;
            }
            "--json" => json_out = true,
            "--profile" => opts.profile = true,
            "--profile-top" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                    eprintln!("error: invalid --profile-top value\n{}", usage());
                    return ExitCode::from(2);
                };
                opts.profile = true;
                opts.profile_top = v;
            }
            "--against" if mode == CliMode::Audit && reference.is_none() => {
                i += 1;
                let Some(v) = args.get(i).filter(|s| !s.starts_with('-')) else {
                    eprintln!("error: missing --against file");
                    return ExitCode::from(2);
                };
                reference = Some(PathBuf::from(v));
            }
            "--olean-root" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: missing --olean-root argument\n{}", usage());
                    return ExitCode::from(2);
                };
                olean_roots.extend(env::split_paths(v));
            }
            "--allow-axioms" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: missing --allow-axioms argument");
                    return ExitCode::from(2);
                };
                if opts.allowed_axioms.is_some() {
                    eprintln!("error: repeated --allow-axioms");
                    return ExitCode::from(2);
                }
                opts.allowed_axioms = if v.is_empty() {
                    Some(Vec::new())
                } else {
                    policy_names(v)
                };
                if opts.allowed_axioms.is_none() {
                    eprintln!("error: invalid axiom name");
                    return ExitCode::from(2);
                }
            }
            "--require" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: missing --require argument");
                    return ExitCode::from(2);
                };
                let Some(names) = policy_names(v) else {
                    eprintln!("error: invalid required name");
                    return ExitCode::from(2);
                };
                opts.required_constants.extend(names);
            }
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown option `{flag}`\n{}", usage());
                return ExitCode::from(2);
            }
            path => files.push(path.to_owned()),
        }
        i += 1;
    }

    if files.is_empty() {
        eprintln!("error: no input files provided\n{}", usage());
        return ExitCode::from(2);
    }
    if mode == CliMode::Check && files.len() == 1 {
        opts.exit_after_check = true;
    }

    let claims = if mode == CliMode::Audit {
        let Some(ref path) = reference.filter(|_| !opts.required_constants.is_empty()) else {
            eprintln!("error: audit requires --against and --require");
            return ExitCode::from(2);
        };
        match ClaimSet::from_path(path, &olean_roots, &opts) {
            Ok(c) => Some(c),
            Err(error) => {
                if json_out {
                    println!(
                        "{{\"mode\":\"audit\",\"ok\":false,\"error\":{},\"results\":[]}}",
                        json_escape(&format!("invalid reference: {error}"))
                    );
                } else {
                    eprintln!("invalid reference: {error}");
                }
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    let mut all_ok = true;
    let mut json_entries = Vec::with_capacity(files.len());

    for path in &files {
        let t0 = Instant::now();
        let result = match &claims {
            Some(c) => c.check_path(Path::new(path), &olean_roots),
            None => check_path_auto(Path::new(path), &olean_roots, &opts),
        };
        match result {
            Ok(rep) => {
                let ms = t0.elapsed().as_secs_f64() * 1000.0;
                if json_out {
                    let axs = rep
                        .axioms
                        .iter()
                        .map(|a| json_escape(a))
                        .collect::<Vec<_>>()
                        .join(",");
                    let prof_field = match &rep.profile {
                        Some(p) => format!(",\"profile\":{}", p.to_json()),
                        None => String::new(),
                    };
                    json_entries.push(format!(
                        "{{\"file\":{},\"ok\":true,\"constants\":{},\"declarations\":{},\"axioms\":[{axs}],\"elapsedMs\":{ms:.3}{prof_field}}}",
                        json_escape(path),
                        rep.constants,
                        rep.declarations
                    ));
                } else {
                    println!(
                        "{} {path} ({} decls, {} consts, {} axioms, {ms:.2} ms)",
                        if mode == CliMode::Audit {
                            "AUDITED"
                        } else {
                            "OK"
                        },
                        rep.declarations,
                        rep.constants,
                        rep.axioms.len()
                    );
                    if let Some(ref p) = rep.profile {
                        print!("{}", p.format_human());
                    }
                }
            }
            Err(ke) => {
                all_ok = false;
                let ms = t0.elapsed().as_secs_f64() * 1000.0;
                let msg = ke.to_string();
                if json_out {
                    json_entries.push(format!(
                        "{{\"file\":{},\"ok\":false,\"elapsedMs\":{ms:.3},\"error\":{}}}",
                        json_escape(path),
                        json_escape(&msg)
                    ));
                } else {
                    eprintln!("FAIL {path} ({ms:.2} ms): {msg}");
                }
            }
        }
    }

    if json_out {
        println!(
            "{{\"mode\":\"{}\",\"ok\":{},\"results\":[{}]}}",
            if mode == CliMode::Audit {
                "audit"
            } else {
                "check"
            },
            if all_ok { "true" } else { "false" },
            json_entries.join(",")
        );
    }

    if opts.exit_after_check {
        let _ = io::stdout().flush();
        let _ = io::stderr().flush();
        std::process::exit(if all_ok { 0 } else { 1 });
    }
    if all_ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn cmd_pack(args: &[String]) -> ExitCode {
    let mut opts = CheckOptions::default();
    let mut pos = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--jobs" | "-j" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                    eprintln!("error: invalid --jobs value");
                    return ExitCode::from(2);
                };
                opts.jobs = v;
            }
            p => pos.push(p.to_owned()),
        }
        i += 1;
    }
    if pos.len() != 2 {
        eprintln!(
            "error: pack expects <input.ndjson> <output.leanker>\n{}",
            usage()
        );
        return ExitCode::from(2);
    }
    let input = match fs::read(&pos[0]) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error reading {}: {e}", pos[0]);
            return ExitCode::from(1);
        }
    };
    let frame = match pack_ndjson_to_leanker(&input, &opts) {
        Ok(f) => f,
        Err(ke) => {
            eprintln!("FAIL {}: {ke}", pos[0]);
            return ExitCode::from(1);
        }
    };
    if let Err(e) = fs::write(&pos[1], &frame) {
        eprintln!("error writing {}: {e}", pos[1]);
        return ExitCode::from(1);
    }
    println!("PACKED {} -> {} ({} bytes)", pos[0], pos[1], frame.len());
    ExitCode::SUCCESS
}

fn cmd_serve(args: &[String]) -> ExitCode {
    let mut opts = CheckOptions::default();
    let mut base_path: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--jobs" | "-j" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                    eprintln!("error: invalid --jobs value");
                    return ExitCode::from(2);
                };
                opts.jobs = v;
            }
            p if !p.starts_with('-') && base_path.is_none() => base_path = Some(p.to_owned()),
            p => {
                eprintln!("error: invalid serve argument {p}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let mut base_session = if let Some(bp) = base_path {
        let bytes = match fs::read(&bp) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("error reading base {bp}: {e}");
                return ExitCode::from(1);
            }
        };
        match ImporterSession::from_base(&bytes, &opts) {
            Ok(session) => session,
            Err(ke) => {
                eprintln!("base verification failed: {ke}");
                return ExitCode::from(1);
            }
        }
    } else {
        ImporterSession::new()
    };

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    for line_res in stdin.lock().lines() {
        let line = match line_res {
            Ok(l) => l,
            Err(error) => {
                eprintln!("error reading request: {error}");
                return ExitCode::from(1);
            }
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed == "QUIT" {
            break;
        }
        let t0 = Instant::now();
        let standalone = trimmed.strip_prefix("CHECK ");
        let res = if let Some(path) = standalone {
            check_path_auto(Path::new(path.trim()), &[], &opts)
        } else {
            base_session.ingest_ndjson(trimmed.as_bytes(), &opts)
        };
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        match res {
            Ok(rep) => {
                let _ = writeln!(
                    stdout,
                    "{{\"ok\":true,\"constants\":{},\"declarations\":{},\"elapsedMs\":{ms:.3}}}",
                    rep.constants, rep.declarations
                );
            }
            Err(ke) => {
                let _ = writeln!(
                    stdout,
                    "{{\"ok\":false,\"elapsedMs\":{ms:.3},\"error\":{}}}",
                    json_escape(&ke.to_string())
                );
            }
        }
        let _ = stdout.flush();
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    run_cli()
}

fn run_cli() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(cmd) = args.first().map(String::as_str) else {
        eprintln!("{}", usage());
        return ExitCode::from(2);
    };
    match cmd {
        "--version" | "-V" => {
            println!("leanker {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        "check" => cmd_check(&args[1..], CliMode::Check),
        "audit" => cmd_check(&args[1..], CliMode::Audit),
        "pack" => cmd_pack(&args[1..]),
        "serve" => cmd_serve(&args[1..]),
        "--help" | "-h" | "help" => {
            println!("{}", usage());
            ExitCode::SUCCESS
        }
        other
            if other.starts_with('-')
                || other.ends_with(".ndjson")
                || other.ends_with(".leanker")
                || other.ends_with(".olean")
                || other.ends_with(".olean.private")
                || Path::new(other).exists() =>
        {
            cmd_check(&args, CliMode::Check)
        }
        other => {
            eprintln!("error: unknown command `{other}`\n{}", usage());
            ExitCode::from(2)
        }
    }
}
