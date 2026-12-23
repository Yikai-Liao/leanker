// SPDX-License-Identifier: BSD-2-Clause

//! Import chunk implementation.

use crate::io::import::*;

pub(crate) struct ScannedChunk {
    pub(crate) bytes: Vec<u8>,
    pub(crate) lines: Vec<ScannedLine>,
    pub(crate) words: Vec<u32>,
}
impl ScannedChunk {
    pub(crate) fn with_byte_cap(cap: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(cap + 65_600),
            lines: Vec::with_capacity(cap / 32 + 2),
            words: Vec::with_capacity(cap / 24 + 16),
        }
    }

    #[cfg(test)]
    pub(crate) fn scan(bytes: Vec<u8>) -> Self {
        let mut chunk = Self {
            lines: Vec::with_capacity(bytes.len() / 32 + 2),
            words: Vec::with_capacity(bytes.len() / 24 + 16),
            bytes,
        };
        chunk.scan_in();
        chunk
    }

    pub(crate) fn scan_in(&mut self) {
        self.scan_in_range(0, self.bytes.len());
    }

    pub(crate) fn scan_in_range_simd<S: Simd>(&mut self, simd: S, start: usize, limit: usize) {
        let mut pos = start;
        while pos < limit {
            while pos + 40 <= limit && &self.bytes[pos..pos + 14] == b"{\"app\":{\"arg\":" {
                let mut sc = ByteScanner {
                    bytes: &self.bytes[pos..],
                    len: limit - pos,
                    pos: 14,
                };
                let Some(arg) = sc.id() else { break };
                if sc.eat(b",\"fn\":").is_none() {
                    break;
                }
                let Some(func) = sc.id() else { break };
                if sc.eat(b"},\"ie\":").is_none() {
                    break;
                }
                let Some(ie) = sc.id() else { break };
                if sc.eat(b"}\n").is_none() {
                    break;
                }
                self.lines
                    .push(ScannedLine::new(ScanKind::App, 0, ie, arg, func, 0, 0));
                pos += sc.pos;
            }
            if pos >= limit {
                break;
            }
            let saved = self.words.len();
            if let Some((line, adv)) = scan_line_raw(
                simd,
                &self.bytes[pos..],
                limit - pos,
                pos as u32,
                &mut self.words,
            ) {
                self.lines.push(line);
                pos += adv;
                continue;
            }
            self.words.truncate(saved);
            let end = match find_nl_simd(simd, &self.bytes[pos..limit]) {
                Some(rel) => pos + rel,
                None => limit,
            };
            if let Some(last) = self
                .lines
                .last_mut()
                .filter(|l| matches!(l.kind, ScanKind::Fallback))
            {
                last.b = end as u32;
            } else {
                self.lines.push(ScannedLine::new(
                    ScanKind::Fallback,
                    0,
                    0,
                    pos as u32,
                    end as u32,
                    0,
                    0,
                ));
            }
            pos = (end + 1).min(limit);
        }
    }

    pub(crate) fn scan_in_range(&mut self, start: usize, limit: usize) {
        self.lines.clear();
        self.words.clear();
        if start >= limit {
            return;
        }
        let orig_len = self.bytes.len();
        if orig_len < limit + 64 {
            self.bytes.resize(limit + 64, 0);
        }
        dispatch!(Level::new(), simd => self.scan_in_range_simd(simd, start, limit));
        self.bytes.truncate(orig_len);
    }

    #[cfg(unix)]
    pub(crate) fn read_and_scan_at(
        &mut self,
        file: &std::fs::File,
        file_len: usize,
        chunk_idx: usize,
    ) -> Result<(), KernelError> {
        use std::os::unix::fs::FileExt;
        let s = chunk_idx * SCAN_CHUNK;
        let e = ((chunk_idx + 1) * SCAN_CHUNK).min(file_len);
        if s >= e {
            self.lines.clear();
            self.words.clear();
            return Ok(());
        }
        let read_base = if chunk_idx == 0 { 0 } else { s - 1 };
        let init_end = (e + 65_536).min(file_len);
        let init_len = init_end - read_base;
        self.bytes.resize(init_len, 0);
        let mut got = 0usize;
        while got < init_len {
            match file.read_at(&mut self.bytes[got..init_len], (read_base + got) as u64) {
                Ok(0) => break,
                Ok(n) => got += n,
                Err(er) if er.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(er) => {
                    return Err(kerr(format!("failed reading NDJSON: {er}")));
                }
            }
        }
        self.bytes.truncate(got);
        let first_rel = if chunk_idx == 0 {
            0
        } else {
            let win = (e - s).min(self.bytes.len());
            let Some(p) = find_nl(&self.bytes[..win]) else {
                self.lines.clear();
                self.words.clear();
                return Ok(());
            };
            p + 1
        };
        let tail_from = (e - 1 - read_base).min(self.bytes.len());
        loop {
            if let Some(p) = find_nl(&self.bytes[tail_from..]) {
                let limit_rel = tail_from + p + 1;
                self.scan_in_range(first_rel, limit_rel);
                return Ok(());
            }
            let cur_end = read_base + self.bytes.len();
            if cur_end >= file_len {
                let len = self.bytes.len();
                self.scan_in_range(first_rel, len);
                return Ok(());
            }
            let more_end = (cur_end + 262_144).min(file_len);
            let old_len = self.bytes.len();
            self.bytes.resize(old_len + (more_end - cur_end), 0);
            let mut g2 = old_len;
            while g2 < self.bytes.len() {
                match file.read_at(&mut self.bytes[g2..], (read_base + g2) as u64) {
                    Ok(0) => break,
                    Ok(n) => g2 += n,
                    Err(er) if er.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(er) => {
                        return Err(kerr(format!("failed reading NDJSON: {er}")));
                    }
                }
            }
            self.bytes.truncate(g2);
            if g2 == old_len {
                self.scan_in_range(first_rel, g2);
                return Ok(());
            }
        }
    }
}
