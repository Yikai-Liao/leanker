// SPDX-License-Identifier: BSD-2-Clause

//! Scanned operations over shared session state.

use crate::io::import::*;
impl ImporterSession {
    #[inline(never)]
    pub(crate) fn apply_scanned(
        &mut self,
        line: ScannedLine,
        bytes: &[u8],
        words: &[u32],
        deferred: &mut Vec<DeferredBody>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), KernelError> {
        use ScanKind::*;
        let ScannedLine {
            kind,
            aux,
            id,
            a,
            b,
            c,
            d,
        } = line;
        let name = |s: &Self, raw| s.resolve_name(u64::from(raw));
        let level = |s: &Self, raw| s.resolve_level(u64::from(raw));
        let expr = |s: &Self, raw| s.resolve_expr(u64::from(raw));
        let text = |start, end| std::str::from_utf8(&bytes[start as usize..end as usize]).unwrap();
        let pure_bulk = self.env.exprs.is_pure_bulk();
        let (eid, wf) = match kind {
            Fallback => {
                let mut inner = None;
                let result =
                    for_each_ndjson_line(&bytes[a as usize..b as usize], scratch, |_, cur| {
                        self.ingest_record(cur, deferred).map_err(|e| {
                            inner = Some(e);
                            SerError::new(ErrorCode::InvalidSyntax, cur.position())
                        })
                    });
                return result.map(|_| ()).map_err(|e| {
                    inner.unwrap_or_else(|| kerr(format!("malformed NDJSON export: {e}")))
                });
            }
            NameStr | NameNum => {
                if id == 0 {
                    return Err(kerr("cannot redefine anonymous name id 0"));
                }
                let pre = name(self, a)?;
                let n64 = u64::from(b) | (u64::from(c) << 32);
                let nid = if matches!(kind, NameStr) {
                    intern_name_str(&mut self.env.names, pre, text(b, c))
                } else {
                    intern_name_num(&mut self.env.names, pre, n64)
                };
                return if self.name_map.insert(u64::from(id), nid) {
                    Ok(())
                } else {
                    Err(kerr(format!("duplicate export name id {id}")))
                };
            }
            Succ | Max | IMax | Param => {
                if id == 0 {
                    return Err(kerr("cannot redefine zero level id 0"));
                }
                let lid = match kind {
                    Succ => {
                        let u = level(self, a)?;
                        intern_level_succ(&mut self.env.levels, u)
                    }
                    Param => {
                        let n = name(self, a)?;
                        if n == 0 {
                            return Err(kerr("anonymous universe parameter"));
                        }
                        intern_level_param(&mut self.env.levels, n)
                    }
                    _ => {
                        let (x, y) = (level(self, a)?, level(self, b)?);
                        if matches!(kind, Max) {
                            intern_level_max(&mut self.env.levels, x, y)
                        } else {
                            intern_level_imax(&mut self.env.levels, x, y)
                        }
                    }
                };
                return if self.level_map.insert(u64::from(id), lid) {
                    Ok(())
                } else {
                    Err(kerr(format!("duplicate export level id {id}")))
                };
            }
            Bvar => (
                if pure_bulk {
                    self.env.exprs.bulk_bvar(a)
                } else {
                    self.env.exprs.mk_bvar(a)
                },
                (0, 0),
            ),
            Sort => {
                let u = level(self, a)?;
                let wf = self.env.sort_wf(u);
                let e = if pure_bulk {
                    self.env
                        .exprs
                        .bulk_sort(level_has_param(&self.env.levels, u), u)
                } else {
                    self.env.exprs.mk_sort(&self.env.levels, u)
                };
                (e, wf)
            }
            App => {
                let (arg, func) = (expr(self, a)?, expr(self, b)?);
                let wf = self.wf_cache.node_pair(func, arg);
                let e = if pure_bulk {
                    self.env.exprs.bulk_app(func, arg)
                } else {
                    self.env.exprs.mk_app(func, arg)
                };
                (e, wf)
            }
            Const => {
                let n = name(self, a)?;
                match aux {
                    0 => {
                        let wf = self.env.const_wf(n, &[]);
                        let e = if pure_bulk {
                            self.env.exprs.bulk_const(false, n, &[])
                        } else {
                            self.env.exprs.mk_const(&self.env.levels, n, &[])
                        };
                        (e, wf)
                    }
                    1..=3 => {
                        let raw3 = [b, c, d];
                        let mut us = [0u32; 3];
                        let (cnt, mut hp) = (aux as usize, false);
                        for k in 0..cnt {
                            let u = level(self, raw3[k])?;
                            hp |= level_has_param(&self.env.levels, u);
                            us[k] = u;
                        }
                        let wf = self.env.const_wf(n, &us[..cnt]);
                        let e = if pure_bulk {
                            self.env.exprs.bulk_const(hp, n, &us[..cnt])
                        } else {
                            self.env.exprs.mk_const(&self.env.levels, n, &us[..cnt])
                        };
                        (e, wf)
                    }
                    _ => {
                        let (st, len) = (b as usize, c as usize);
                        let mut us = std::mem::take(&mut self.scratch_levels);
                        us.clear();
                        let mut hp = false;
                        for &raw in &words[st..st + len] {
                            let u = level(self, raw)?;
                            hp |= level_has_param(&self.env.levels, u);
                            us.push(u);
                        }
                        let wf = self.env.const_wf(n, &us);
                        let e = if pure_bulk {
                            self.env.exprs.bulk_const(hp, n, &us)
                        } else {
                            self.env.exprs.mk_const(&self.env.levels, n, &us)
                        };
                        self.scratch_levels = us;
                        (e, wf)
                    }
                }
            }
            Lam | Pi => {
                let (body, n, ty) = (expr(self, a)?, name(self, b)?, expr(self, c)?);
                let wf = self.wf_cache.node_pair(ty, body);
                let e = if pure_bulk {
                    let tag = if matches!(kind, Lam) {
                        crate::syntax::expr::TAG_LAM
                    } else {
                        crate::syntax::expr::TAG_PI
                    };
                    self.env.exprs.bulk_binder(tag, ty, body)
                } else {
                    let bi = match aux {
                        0 => BinderInfo::Default,
                        1 => BinderInfo::Implicit,
                        2 => BinderInfo::StrictImplicit,
                        _ => BinderInfo::InstImplicit,
                    };
                    if matches!(kind, Lam) {
                        self.env.exprs.mk_lam(n, bi, ty, body)
                    } else {
                        self.env.exprs.mk_pi(n, bi, ty, body)
                    }
                };
                (e, wf)
            }
            Let => {
                let (body, n, ty, val) = (
                    expr(self, a)?,
                    name(self, b)?,
                    expr(self, c)?,
                    expr(self, d)?,
                );
                let wf = self.wf_cache.node_triple(ty, val, body);
                let e = if pure_bulk {
                    self.env.exprs.bulk_let(ty, val, body)
                } else {
                    self.env.exprs.mk_let(n, ty, val, body)
                };
                (e, wf)
            }
            Proj => {
                let (st, n) = (expr(self, b)?, name(self, c)?);
                let wf = self.wf_cache.node_one(st);
                let e = if pure_bulk {
                    self.env.exprs.bulk_proj(n, a, st)
                } else {
                    self.env.exprs.mk_proj(n, a, st)
                };
                (e, wf)
            }
            Nat => (
                self.env
                    .exprs
                    .intern_nat(NatLit::Small(u64::from(a) | (u64::from(b) << 32))),
                self.env.nat_wf(),
            ),
            Str => (self.env.exprs.intern_str(text(a, b)), self.env.str_wf()),
            Decl(tag) => {
                let tail = &words[(a as usize).min(words.len())..];
                let mut decl = Declaration::new(
                    tag,
                    std::mem::take(&mut self.scratch_lparams),
                    std::mem::take(&mut self.scratch_names),
                );
                for &raw in &words[tail[0] as usize..(tail[0] + tail[1]) as usize] {
                    decl.all.push(name(self, raw)?);
                }
                for &raw in &words[tail[2] as usize..(tail[2] + tail[3]) as usize] {
                    decl.params.push(name(self, raw)?);
                }
                decl.name = Some(name(self, tail[4])?);
                decl.ty = Some(expr(self, tail[5])?);
                if tag != DeclTag::Axiom {
                    decl.value = Some(expr(self, tail[6])?);
                }
                decl.safety = match tail[7] {
                    0 => Safety::Safe,
                    1 => Safety::Partial,
                    _ => Safety::Unsafe,
                };
                decl.red = match tail[8] {
                    1 => Reducibility::Abbrev,
                    2 => Reducibility::Regular(tail[9]),
                    _ => Reducibility::Opaque,
                };
                self.admit_decl(decl, deferred)?;
                self.decl_count += 1;
                return Ok(());
            }
        };
        let here = deferred.len() as u32;
        if eid >= self.dep_rec.expr_start {
            let ds = self.compute_expr_dep(eid, here);
            self.wf_cache.put_dep(eid, wf, ds);
        } else {
            if (eid as usize) >= self.wf_cache.len() {
                self.wf_cache.put(eid, wf);
            }
            self.dep_rec.on_root(&self.wf_cache, eid, here);
        }
        if !self.expr_map.insert(u64::from(id), eid) {
            return Err(kerr(format!("duplicate export expr id {id}")));
        }
        Ok(())
    }

    pub(crate) fn apply_bytes(
        &mut self,
        bytes: &[u8],
        deferred: &mut Vec<DeferredBody>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), KernelError> {
        let mut chunk = ScannedChunk {
            bytes: bytes.to_vec(),
            lines: Vec::with_capacity(bytes.len() / 32),
            words: Vec::with_capacity(64),
        };
        chunk.scan_in();
        self.apply_chunk(&chunk, deferred, scratch)
    }

    pub(crate) fn ingest_stream(
        &mut self,
        mut reader: impl std::io::BufRead,
        bytes_hint: u64,
        opts: &CheckOptions,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(u64, u64), KernelError> {
        use std::io::Read;
        use std::sync::mpsc::{Receiver, SyncSender, sync_channel};
        if bytes_hint >= 65_536 || bytes_hint == 0 {
            self.env.exprs.set_bulk_import(true);
        }
        let workers = if bytes_hint >= SCAN_CHUNK as u64 {
            resolve_worker_count(opts.jobs).min(6)
        } else {
            1
        };
        let chunk_cap = if bytes_hint == 0 {
            256 * 1024
        } else {
            (bytes_hint as usize).min(SCAN_CHUNK)
        };
        let mut scratch = Vec::with_capacity(256);
        let mut io_ns = 0;
        let mut parse_ns = 0;
        pub(crate) type Task = (ScannedChunk, SyncSender<ScannedChunk>);
        let max_inflight = (workers + 2).max(4);
        let (send, receive) = sync_channel::<Task>(max_inflight);
        let (free_tx, free_rx) = sync_channel::<ScannedChunk>(max_inflight + 2);
        let receive = Mutex::new(receive);
        std::thread::scope(|scope| {
            let receive = &receive;
            if workers > 1 {
                for _ in 0..workers {
                    scope.spawn(move || {
                        while let Ok((mut chunk, result)) = receive.lock().unwrap().recv() {
                            chunk.scan_in();
                            let _ = result.send(chunk);
                        }
                    });
                }
            }
            let mut pending: std::collections::VecDeque<Receiver<ScannedChunk>> =
                std::collections::VecDeque::with_capacity(max_inflight);
            let mut eof = false;
            let result = (|| {
                while !eof || !pending.is_empty() {
                    while !eof && pending.len() < max_inflight {
                        let t = Instant::now();
                        let mut chunk = free_rx
                            .try_recv()
                            .unwrap_or_else(|_| ScannedChunk::with_byte_cap(chunk_cap));
                        chunk.bytes.clear();
                        reader
                            .by_ref()
                            .take(SCAN_CHUNK as u64)
                            .read_to_end(&mut chunk.bytes)
                            .and_then(|_| {
                                if chunk.bytes.last().is_some_and(|b| *b != b'\n') {
                                    reader.read_until(b'\n', &mut chunk.bytes)
                                } else {
                                    Ok(0)
                                }
                            })
                            .map_err(|e| kerr(format!("failed reading NDJSON stream: {e}")))?;
                        io_ns += t.elapsed().as_nanos() as u64;

                        eof = chunk.bytes.is_empty();
                        if !eof {
                            if workers > 1 {
                                let (done, ready) = sync_channel(1);
                                send.send((chunk, done)).unwrap();
                                pending.push_back(ready);
                                continue;
                            }
                            let t = Instant::now();
                            self.apply_bytes(&chunk.bytes, deferred, &mut scratch)?;
                            parse_ns += t.elapsed().as_nanos() as u64;
                            let _ = free_tx.try_send(chunk);
                        }
                    }
                    if let Some(ready) = pending.pop_front() {
                        let t = Instant::now();
                        let chunk = ready.recv().unwrap();
                        self.apply_chunk(&chunk, deferred, &mut scratch)?;
                        parse_ns += t.elapsed().as_nanos() as u64;
                        let _ = free_tx.try_send(chunk);
                    }
                }
                Ok((io_ns, parse_ns))
            })();
            drop(send);
            drop(pending);
            result
        })
    }
}
