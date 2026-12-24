// SPDX-License-Identifier: BSD-2-Clause

//! Import frame implementation.

use crate::io::import::*;

pub(crate) fn resolved(
    c: &mut JsonCursor<'_, '_>,
    err: &mut Option<KernelError>,
    f: impl FnOnce(u64) -> Result<u32, KernelError>,
) -> flexser::Result<u32> {
    match f(c.read_u64()?) {
        Ok(v) => Ok(v),
        Err(e) => {
            *err = Some(e);
            Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
        }
    }
}

pub(crate) fn fail_ser<'de, 's>(
    c: &JsonCursor<'de, 's>,
    slot: &mut Option<KernelError>,
    err: KernelError,
) -> flexser::Result<()> {
    if slot.is_none() {
        *slot = Some(err);
    }
    Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
}

pub(crate) fn read_u64_pair(c: &mut JsonCursor<'_, '_>) -> flexser::Result<(u64, u64)> {
    let mut vals = Vec::with_capacity(2);
    c.read_array(|c2| {
        vals.push(c2.read_u64()?);
        Ok(())
    })?;
    if vals.len() != 2 {
        return Err(SerError::new(ErrorCode::InvalidSyntax, c.position()));
    }
    Ok((vals[0], vals[1]))
}

pub(crate) const SEC_RECORD_OFFSETS: u32 = 2;

/// Packs a verified `lean4export` NDJSON stream into an 8-byte aligned `.leanker`
/// columnar binary frame (`LNKR` v1) via `flexser::ColumnFrameWriter`.
pub fn pack_ndjson_to_leanker(ndjson: &[u8], opts: &CheckOptions) -> Result<Vec<u8>, KernelError> {
    let mut session = ImporterSession::new();
    let _ = session.ingest_ndjson(ndjson, opts)?;
    let workers = resolve_worker_count(opts.jobs);
    let chunks = split_ndjson_chunks(ndjson, workers * 4);

    let chunk_parts: Vec<(Vec<u8>, Vec<u32>)> = chunks
        .par_iter()
        .map(|&window| {
            let mut local_bytes = Vec::with_capacity(window.len());
            let mut local_lens = Vec::new();
            for raw_line in window.split(|&b| b == b'\n') {
                let line = raw_line.strip_suffix(b"\r").unwrap_or(raw_line);
                if line.is_empty() || line.iter().all(|b| matches!(b, b' ' | b'\t')) {
                    continue;
                }
                local_bytes.extend_from_slice(line);
                local_bytes.push(b'\n');
                local_lens.push((line.len() + 1) as u32);
            }
            (local_bytes, local_lens)
        })
        .collect();

    let total_bytes: usize = chunk_parts.iter().map(|(b, _)| b.len()).sum();
    let total_recs: usize = chunk_parts.iter().map(|(_, l)| l.len()).sum();
    let _ = u32::try_from(total_bytes)
        .map_err(|_| kerr("leanker frame exceeds 4 GiB section limit"))?;
    let mut payload = Vec::with_capacity(total_bytes);
    let mut offsets = Vec::with_capacity(total_recs + 1);
    for (b, lens) in chunk_parts {
        let base = payload.len() as u32;
        let mut cursor = base;
        for len in lens {
            offsets.push(cursor);
            cursor += len;
        }
        payload.extend_from_slice(&b);
    }
    offsets.push(payload.len() as u32);

    let mut writer = ColumnFrameWriter::new();
    writer.add_bytes_section(SEC_PAYLOAD, total_recs as u32, payload);
    writer.add_u32_column(SEC_RECORD_OFFSETS, &offsets);
    Ok(writer.finish(LEANKER_MAGIC, LEANKER_VERSION))
}

/// Verifies a raw `lean4export` NDJSON stream in a fresh kernel environment.
pub fn check_ndjson(ndjson: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    let est = (ndjson.len() / 56).clamp(64, 64_000_000);
    let mut session = ImporterSession::with_capacities(est, est * 2);
    session.ingest_ndjson_mode(ndjson, opts, true)
}

/// Streams and verifies a `lean4export` NDJSON [`std::io::BufRead`] line by line,
/// releasing export ID lookup tables before sealing and parallel proof verification.
#[inline]
pub fn check_ndjson_reader(
    reader: impl std::io::BufRead,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    check_ndjson_reader_sized(reader, 0, opts)
}

#[cfg(unix)]
impl ImporterSession {
    pub(crate) fn ingest_file_parallel(
        &mut self,
        file: &std::fs::File,
        file_len: usize,
        scanners: usize,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(u64, u64), KernelError> {
        use std::sync::Condvar;
        let t_start = Instant::now();
        self.env.exprs.set_bulk_import(true);
        let num_chunks = file_len.div_ceil(SCAN_CHUNK);
        let max_ahead = (scanners * 4).max(8);
        pub(crate) struct Pipe {
            slots: Vec<Option<ScannedChunk>>,
            free: Vec<ScannedChunk>,
            consumed: usize,
            closed: bool,
            err: Option<KernelError>,
        }
        let pipe = Mutex::new(Pipe {
            slots: (0..num_chunks).map(|_| None).collect(),
            free: Vec::with_capacity(max_ahead + scanners),
            consumed: 0,
            closed: false,
            err: None,
        });
        let (cv_ready, cv_space) = (Condvar::new(), Condvar::new());
        let next_idx = AtomicUsize::new(0);
        let mut scratch = Vec::with_capacity(256);

        std::thread::scope(|scope| {
            let (pipe_ref, ready_ref, space_ref, next_ref) =
                (&pipe, &cv_ready, &cv_space, &next_idx);
            for _ in 0..scanners {
                scope.spawn(move || {
                    loop {
                        let k = next_ref.fetch_add(1, Ordering::Relaxed);
                        if k >= num_chunks {
                            break;
                        }
                        let mut chunk = {
                            let mut g = pipe_ref.lock().unwrap();
                            while k >= g.consumed + max_ahead && !g.closed {
                                g = space_ref.wait(g).unwrap();
                            }
                            if g.closed {
                                break;
                            }
                            g.free
                                .pop()
                                .unwrap_or_else(|| ScannedChunk::with_byte_cap(SCAN_CHUNK))
                        };
                        match chunk.read_and_scan_at(file, file_len, k) {
                            Ok(()) => {
                                pipe_ref.lock().unwrap().slots[k] = Some(chunk);
                                ready_ref.notify_all();
                            }
                            Err(e) => {
                                let mut g = pipe_ref.lock().unwrap();
                                if g.err.is_none() {
                                    g.err = Some(e);
                                }
                                g.closed = true;
                                ready_ref.notify_all();
                                space_ref.notify_all();
                                break;
                            }
                        }
                    }
                });
            }
            let mut res = Ok(());
            for k in 0..num_chunks {
                let chunk = {
                    let mut g = pipe.lock().unwrap();
                    loop {
                        if let Some(err) = g.err.take() {
                            g.closed = true;
                            cv_space.notify_all();
                            res = Err(err);
                            break None;
                        }
                        if let Some(c) = g.slots[k].take() {
                            g.consumed = k + 1;
                            cv_space.notify_all();
                            break Some(c);
                        }
                        g = cv_ready.wait(g).unwrap();
                    }
                };
                let Some(chunk) = chunk else { break };
                if let Err(e) = self.apply_chunk(&chunk, deferred, &mut scratch) {
                    let mut g = pipe.lock().unwrap();
                    g.closed = true;
                    cv_space.notify_all();
                    res = Err(e);
                    break;
                }
                if res.is_err() {
                    break;
                }
                pipe.lock().unwrap().free.push(chunk);
            }
            res
        })?;
        Ok((0, t_start.elapsed().as_nanos() as u64))
    }
}

/// Verifies a `lean4export` NDJSON [`std::fs::File`] using parallel positioned chunk reads on Unix.
pub fn check_ndjson_file(
    file: std::fs::File,
    file_len: u64,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    #[cfg(unix)]
    if file_len >= (2 * SCAN_CHUNK) as u64 {
        let workers = resolve_worker_count(opts.jobs).min(6);
        if workers > 1 {
            let t_total = Instant::now();
            let unique_cap = ((file_len / 50) as usize).clamp(4096, 64_000_000);
            let export_id_cap = ((file_len / 40) as usize).clamp(4096, 96_000_000);
            let mut session = ImporterSession::with_capacities(unique_cap, export_id_cap);
            session.track_profile = opts.profile;
            let mut deferred = Vec::new();
            let scanners = (workers - 1).clamp(1, 3);
            let (io_ns, ingest_ns) =
                session.ingest_file_parallel(&file, file_len as usize, scanners, &mut deferred)?;
            session.prepare_and_clear(&mut deferred, opts);
            let sub_ns = session.wf_ns.saturating_add(session.ind_serial_ns);
            let res = session.finish_checks_timed(
                &deferred,
                opts,
                io_ns,
                ingest_ns.saturating_sub(sub_ns),
                t_total,
            );
            if opts.exit_after_check {
                std::mem::forget((session, deferred));
            }
            return res;
        }
    }
    let reader = std::io::BufReader::with_capacity(
        (file_len as usize + 64).clamp(8192, 4 * 1024 * 1024),
        file,
    );
    check_ndjson_reader_sized(reader, file_len, opts)
}

/// Streams and verifies a `lean4export` NDJSON stream with an optional byte-size hint
/// to pre-size expression tables in a single allocation without doubling fragmentation.
pub fn check_ndjson_reader_sized(
    mut reader: impl std::io::BufRead,
    file_bytes_hint: u64,
    opts: &CheckOptions,
) -> Result<CheckReport, KernelError> {
    let t_total = Instant::now();
    let (unique_cap, export_id_cap) = if file_bytes_hint >= 64 * 1024 * 1024 {
        (
            ((file_bytes_hint / 50) as usize).min(64_000_000),
            ((file_bytes_hint / 40) as usize).min(96_000_000),
        )
    } else {
        (4096, 4096)
    };
    let mut session = ImporterSession::with_capacities(unique_cap, export_id_cap);
    session.track_profile = opts.profile;
    let mut deferred: Vec<DeferredBody> = Vec::new();
    let (io_ns, ingest_loop_ns) =
        session.ingest_stream(&mut reader, file_bytes_hint, opts, &mut deferred)?;
    session.prepare_and_clear(&mut deferred, opts);
    let sub_ns = session.wf_ns.saturating_add(session.ind_serial_ns);
    let parse_ns = ingest_loop_ns.saturating_sub(sub_ns);
    session.finish_checks_timed(&deferred, opts, io_ns, parse_ns, t_total)
}

/// Verifies a zero-copy `.leanker` binary columnar frame (`LNKR` v1).
pub(crate) fn frame_payload(frame: &[u8]) -> Result<&[u8], KernelError> {
    let reader = ColumnFrameReader::open(frame, LEANKER_MAGIC)
        .map_err(|e| kerr(format!("invalid .leanker columnar frame: {e}")))?;
    if reader.version() != LEANKER_VERSION {
        return Err(kerr(format!(
            "unsupported .leanker version {}",
            reader.version()
        )));
    }
    let payload = reader
        .section_by_tag(SEC_PAYLOAD)
        .map_err(|e| kerr(format!("missing .leanker payload section: {e}")))?;
    let offsets = reader
        .section_by_tag(SEC_RECORD_OFFSETS)
        .map_err(|e| kerr(format!("missing .leanker offsets section: {e}")))?;
    let count = payload.count as usize;
    let entries = offsets.count as usize;
    if reader.section_count() != 2
        || entries.checked_mul(4) != Some(offsets.bytes.len())
        || !matches!(entries.checked_sub(count), Some(0 | 1))
        || payload.bytes.len() > u32::MAX as usize
    {
        return Err(kerr("invalid .leanker record directory"));
    }
    let mut lines = payload.bytes.split_inclusive(|&byte| byte == b'\n');
    let mut start = 0u32;
    for index in 0..count {
        if offsets.read_u32(index) != Ok(start) {
            return Err(kerr("invalid .leanker record offset"));
        }
        let line = lines
            .next()
            .ok_or_else(|| kerr("missing .leanker record"))?;
        start += line.len() as u32;
    }
    if start as usize != payload.bytes.len()
        || (entries > count && offsets.read_u32(count) != Ok(start))
    {
        return Err(kerr("incomplete .leanker record directory"));
    }
    Ok(payload.bytes)
}

pub(crate) fn export_records(bytes: &[u8]) -> Result<&[u8], KernelError> {
    if bytes.starts_with(&LEANKER_MAGIC) {
        frame_payload(bytes)
    } else {
        Ok(bytes)
    }
}

pub(crate) fn load_bytes(
    bytes: &[u8],
    opts: &CheckOptions,
    syntax: Option<&Environment>,
) -> Result<VerifiedExport, KernelError> {
    if flexser::is_olean_bytes(bytes) {
        return crate::io::olean::load_olean_bytes(bytes, opts, syntax);
    }
    let records = export_records(bytes)?;
    let est = (records.len() / 56).clamp(64, 64_000_000);
    let mut session = ImporterSession::start(syntax, est, est * 2);
    if syntax.is_some() {
        session.env.exprs.set_bulk_import(false);
    }
    let report = session.ingest_ndjson_mode(records, opts, syntax.is_none())?;
    session.env.ensure_expr_intern_ready();
    Ok(VerifiedExport {
        env: session.env,
        report,
    })
}

/// Verifies an 8-byte aligned `.leanker` columnar binary frame (`LNKR` v1).
pub fn check_leanker_frame(frame: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    check_ndjson(frame_payload(frame)?, opts)
}

/// Auto-detects `.leanker` binary frames (`LNKR` magic), Lean 4 `.olean` images,
/// and `lean4export` NDJSON streams.
pub fn check_bytes_auto(bytes: &[u8], opts: &CheckOptions) -> Result<CheckReport, KernelError> {
    if bytes.starts_with(&LEANKER_MAGIC) {
        check_leanker_frame(bytes, opts)
    } else if flexser::is_olean_bytes(bytes) {
        crate::io::olean::check_olean_bytes(bytes, opts)
    } else {
        check_ndjson(bytes, opts)
    }
}
