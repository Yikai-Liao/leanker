// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! `leanker` CLI: Lean 4 formal verification kernel (`check`, `pack`, `serve`).

use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use leanker::{
    CheckOptions, ImporterSession, LEANKER_MAGIC, check_bytes_auto, check_path_auto,
    pack_ndjson_to_leanker,
};

fn usage() -> &'static str {
    "Usage:
  leanker check [--jobs N] [--json] [--profile] [--profile-top N] [--olean-root DIR] [--allow-axioms A,B] [--require C,D] <file...>
  leanker pack  [--jobs N] <input.ndjson> <output.leanker>
  leanker serve [--jobs N] [base.ndjson|base.leanker]"
}

fn split_csv(raw: &str) -> Vec<String> {
    if raw.trim().is_empty() {
        return Vec::new();
    }
    raw.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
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

fn cmd_check(args: &[String]) -> ExitCode {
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
                opts.allowed_axioms = Some(split_csv(v));
            }
            "--require" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: missing --require argument");
                    return ExitCode::from(2);
                };
                opts.required_constants.extend(split_csv(v));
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
    if files.len() == 1 {
        opts.exit_after_check = true;
    }

    let mut all_ok = true;
    let mut json_entries = Vec::with_capacity(files.len());

    for path in &files {
        let t0 = Instant::now();
        match check_path_auto(Path::new(path), &olean_roots, &opts) {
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
                        "OK {path} ({} decls, {} consts, {} axioms, {ms:.2} ms)",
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
            "{{\"ok\":{},\"results\":[{}]}}",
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
            p => base_path = Some(p.to_owned()),
        }
        i += 1;
    }

    let mut base_session = ImporterSession::new();
    if let Some(ref bp) = base_path {
        let bytes = match fs::read(bp) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("error reading base {bp}: {e}");
                return ExitCode::from(1);
            }
        };
        if bytes.starts_with(&LEANKER_MAGIC) {
            if let Err(ke) = check_bytes_auto(&bytes, &opts) {
                eprintln!("base verification failed: {ke}");
                return ExitCode::from(1);
            }
        } else if let Err(ke) = base_session.ingest_ndjson(&bytes, &opts) {
            eprintln!("base verification failed: {ke}");
            return ExitCode::from(1);
        }
    }

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    for line_res in stdin.lock().lines() {
        let Ok(line) = line_res else { break };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed == "QUIT" {
            break;
        }
        let t0 = Instant::now();
        let res = if let Some(path) = trimmed.strip_prefix("CHECK ") {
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
        "check" => cmd_check(&args[1..]),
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
            cmd_check(&args)
        }
        other => {
            eprintln!("error: unknown command `{other}`\n{}", usage());
            ExitCode::from(2)
        }
    }
}
