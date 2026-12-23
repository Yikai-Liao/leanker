// SPDX-License-Identifier: BSD-2-Clause

//! Scanner and deferred-check regression tests.

use super::*;

#[test]
fn canonical_scanner_matches_cursor_and_falls_back() {
    let records: &[&[u8]] = &[
        br#"{"in":1,"str":{"pre":0,"str":"u"}}"#,
        r#"{"str":{"pre":1,"str":"名"},"in":2}"#.as_bytes(),
        br#"{"in":3,"num":{"i":18446744073709551615,"pre":2}}"#,
        br#"{"il":1,"param":1}"#,
        br#"{"succ":1,"il":2}"#,
        br#"{"il":3,"max":[1,2]}"#,
        br#"{"imax":[1,2],"il":4}"#,
        br#"{"ie":0,"sort":2}"#,
        br#"{"bvar":0,"ie":1}"#,
        br#"{"const":{"name":2,"us":[1,2]},"ie":2}"#,
        br#"{"app":{"arg":1,"fn":2},"ie":3}"#,
        br#"{"ie":4,"lam":{"binderInfo":"implicit","body":1,"name":1,"type":0}}"#,
        br#"{"forallE":{"binderInfo":"default","body":0,"name":1,"type":0},"ie":5}"#,
        br#"{"ie":6,"letE":{"body":1,"name":1,"nondep":false,"type":0,"value":2}}"#,
        br#"{"ie":7,"proj":{"idx":0,"struct":3,"typeName":2}}"#,
        br#"{"ie":8,"natVal":"18446744073709551615"}"#,
        br#"{"strVal":"plain","ie":9}"#,
    ];
    let mut direct = ImporterSession::new();
    let mut linewise = ImporterSession::new();
    let mut scratch = Vec::new();
    for &record in records {
        let mut words = Vec::new();
        let scanned = scan_line(record, 0, &mut words).unwrap();
        direct
            .apply_scanned(scanned, record, &words, &mut Vec::new(), &mut scratch)
            .unwrap();
        for_each_ndjson_line(record, &mut scratch, |_, c| {
            linewise.ingest_record(c, &mut Vec::new()).unwrap();
            Ok(())
        })
        .unwrap();
    }
    assert_eq!(
        (direct.name_map.identity_len, &direct.name_map.dense),
        (linewise.name_map.identity_len, &linewise.name_map.dense)
    );
    assert_eq!(
        (direct.level_map.identity_len, &direct.level_map.dense),
        (linewise.level_map.identity_len, &linewise.level_map.dense)
    );
    assert_eq!(
        (direct.expr_map.identity_len, &direct.expr_map.dense),
        (linewise.expr_map.identity_len, &linewise.expr_map.dense)
    );
    for &record in records {
        for end in 0..record.len() {
            assert!(scan_line(&record[..end], 0, &mut Vec::new()).is_none());
        }
        let mut trailing = record.to_vec();
        trailing.push(b' ');
        assert!(scan_line(&trailing, 0, &mut Vec::new()).is_none());
    }
    for record in [
        br#"{"ie":1,"bvar":01}"#.as_slice(),
        br#"{"ie":1,"natVal":"18446744073709551616"}"#,
        br#"{"ie":1,"strVal":"a\nb"}"#,
        br#"{"in":1,"str":{"str":"u","pre":0}}"#,
        br#"{"il":1,"bvar":0}"#,
        b"{\"ie\":1,\"strVal\":\"\xff\"}",
        b"{\"ie\":1,\"strVal\":\"\x01\"}",
    ] {
        assert!(scan_line(record, 0, &mut Vec::new()).is_none());
    }
}

#[test]
fn arena_corpus_scanner_and_ordered_pipeline() {
    let Ok(root) = std::env::var("LEANKER_ARENA_TESTS") else {
        return;
    };
    let mut count = 0;
    for (directory, valid) in [("good", true), ("bad", false)] {
        let mut paths: Vec<_> = std::fs::read_dir(std::path::Path::new(&root).join(directory))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect();
        paths.sort();
        for path in paths {
            if !path.is_file()
                || path.metadata().unwrap().len() >= 20_000_000
                || matches!(
                    path.file_name().unwrap().to_str(),
                    Some("init.ndjson" | "challenge.ndjson")
                )
            {
                continue;
            }
            let data = std::fs::read(&path).unwrap();
            let opts = CheckOptions {
                jobs: 2,
                ..CheckOptions::default()
            };
            let checked = check_ndjson(&data, &opts);
            assert_eq!(checked.is_ok(), valid, "{}: {checked:?}", path.display());
            let streamed =
                check_ndjson_reader_sized(std::io::Cursor::new(&data), data.len() as u64, &opts);
            assert_eq!(streamed.is_ok(), valid, "{}: {streamed:?}", path.display());
            count += 1;
        }
    }
    assert!(count > 0);
    eprintln!("verified {count} small/medium arena files through buffer and reader entry points");
    let mut data = br#"{"ie":0,"sort":0}"#.to_vec();
    data.push(b'\n');
    while data.len() < 2 * SCAN_CHUNK {
        data.extend_from_slice(b" \n");
    }
    let opts = CheckOptions {
        jobs: 6,
        ..CheckOptions::default()
    };
    assert!(check_ndjson(&data, &opts).is_ok());
    data.extend_from_slice(br#"{"ie":0,"sort":0}"#);
    let error = check_ndjson(&data, &opts).unwrap_err();
    assert_eq!(error.message, "duplicate export expr id 0");
    let chunk = ScannedChunk::scan(vec![b'\n'; SCAN_CHUNK]);
    assert!(
        chunk.bytes.capacity()
            + chunk.lines.capacity() * std::mem::size_of::<ScannedLine>()
            + chunk.words.capacity() * 4
            < 8 * 1024 * 1024
    );
}

#[test]
fn ndjson_weights_and_scratch_survive_record_boundaries() {
    let data = br#"{"in":1,"str":{"pre":0,"str":"u"}}
{"il":1,"param":1}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"in":2,"str":{"pre":0,"str":"A"}}
{"axiom":{"name":2,"levelParams":[1],"type":1}}
{"in":3,"str":{"pre":0,"str":"P"}}
{"axiom":{"name":3,"levelParams":[],"type":0}}
{"in":4,"str":{"pre":0,"str":"id"}}
{"in":5,"str":{"pre":0,"str":"x"}}
{"il":2,"succ":0}
{"ie":2,"sort":2}
{"ie":3,"bvar":0}
{"ie":4,"forallE":{"name":5,"binderInfo":"default","type":2,"body":2}}
{"ie":5,"lam":{"name":5,"binderInfo":"default","type":2,"body":3}}
{"def":{"name":4,"levelParams":[],"type":4,"value":5,"all":[4],"safety":"safe","hints":"abbrev"}}
{"ie":6,"const":{"name":2,"us":[0]}}
{"ie":7,"const":{"name":3,"us":[]}}
{"in":6,"str":{"pre":0,"str":"p"}}
{"axiom":{"name":6,"levelParams":[],"type":7}}
{"ie":8,"const":{"name":6,"us":[]}}
{"in":7,"str":{"pre":0,"str":"t"}}
{"thm":{"name":7,"levelParams":[],"type":7,"value":8,"all":[7]}}
{"in":8,"str":{"pre":0,"str":"o"}}
{"opaque":{"name":8,"levelParams":[],"type":7,"value":8,"all":[],"isUnsafe":false}}
"#;
    let mut s = ImporterSession::new();
    let mut deferred = Vec::new();
    let mut scratch = Vec::new();
    for_each_ndjson_line(data, &mut scratch, |_, c| {
        s.ingest_record(c, &mut deferred).unwrap();
        Ok(())
    })
    .unwrap();
    assert_eq!(deferred.len(), 6);
    assert!(s.scratch_levels.is_empty());
    assert!(s.scratch_levels.capacity() >= 1);
    assert!(s.scratch_lparams.is_empty());
    assert!(s.scratch_lparams.capacity() >= 1);
    assert!(s.scratch_names.is_empty());
    assert!(s.scratch_names.capacity() >= 1);
    s.env.seal_shared();
    run_deferred_checks_from(&s.env, &deferred, 1, false, 0).unwrap();
}

#[test]
fn parallel_errors_follow_declaration_order_across_tiers() {
    let mut env = Environment::new();
    let zero = env.exprs.mk_sort(&env.levels, LEVEL_ZERO);
    let succ = intern_level_succ(&mut env.levels, LEVEL_ZERO);
    let one = env.exprs.mk_sort(&env.levels, succ);
    let ns = intern_name_str(&mut env.names, 0, "Errors");
    let deferred: Vec<_> = (0..420)
        .map(|i| DeferredBody {
            decl_index: i,
            order_ceiling: 0,
            name: intern_name_num(&mut env.names, ns, i as u64),
            task: DeferredTask::Body {
                ty: one,
                value: if i == 7 || i == 419 { one } else { zero },
                require_prop_ty: false,
            },
        })
        .collect();
    env.seal_shared();
    let serial = run_deferred_checks_from(&env, &deferred, 1, false, 0)
        .err()
        .unwrap();
    assert_eq!(serial.decl.as_deref(), Some("Errors.7"));
    for workers in [2, 3] {
        for profile in [false, true] {
            let parallel = run_deferred_checks_from(&env, &deferred, workers, profile, 3)
                .err()
                .unwrap();
            assert_eq!(parallel.decl, serial.decl);
            assert_eq!(parallel.message, serial.message);
        }
    }
}
