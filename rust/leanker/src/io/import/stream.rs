// SPDX-License-Identifier: BSD-2-Clause

//! Stream operations over shared session state.

use crate::io::import::*;
impl ImporterSession {
    /// Streams and verifies an NDJSON buffer into `self.env` using `opts`.
    pub fn ingest_ndjson(
        &mut self,
        ndjson: &[u8],
        opts: &CheckOptions,
    ) -> Result<CheckReport, KernelError> {
        let mark = self.env.checkpoint();
        let prev_decls = self.decl_count;
        let saved_maps = (
            self.name_map.clone(),
            self.level_map.clone(),
            self.expr_map.clone(),
        );
        match self.ingest_ndjson_mode(ndjson, opts, false) {
            Ok(rep) => {
                self.env.commit_checkpoint();
                Ok(rep)
            }
            Err(e) => {
                self.env.rollback(&mark);
                self.env.commit_checkpoint();
                self.decl_count = prev_decls;
                (self.name_map, self.level_map, self.expr_map) = saved_maps;
                self.wf_cache = WfCache::new();
                self.env.sync_wf_cache(&mut self.wf_cache);
                Err(e)
            }
        }
    }

    pub(crate) fn ingest_ndjson_mode(
        &mut self,
        ndjson: &[u8],
        opts: &CheckOptions,
        oneshot: bool,
    ) -> Result<CheckReport, KernelError> {
        let t_total = Instant::now();
        self.track_profile = opts.profile;
        self.wf_ns = 0;
        self.ind_serial_ns = 0;
        self.env.sync_wf_cache(&mut self.wf_cache);
        if !oneshot {
            self.dep_rec = DepRecorder::default();
            self.dep_rec.expr_start = self.env.exprs.len() as u32;
        }
        if ndjson.len() >= 65_536 {
            self.env.exprs.set_bulk_import(true);
        }
        let mut deferred = Vec::new();
        if ndjson.len() < SCAN_CHUNK {
            self.apply_bytes(ndjson, &mut deferred, &mut Vec::with_capacity(256))?;
        } else {
            self.ingest_stream(
                std::io::Cursor::new(ndjson),
                ndjson.len() as u64,
                opts,
                &mut deferred,
            )?;
        }

        let ingest_total_ns = t_total.elapsed().as_nanos() as u64;
        if oneshot {
            self.prepare_and_clear(&mut deferred, opts);
        } else if deferred.len() >= 512 {
            reorder_deferred(&self.env, &mut deferred, &self.dep_rec);
        }
        let sub_ns = self.wf_ns.saturating_add(self.ind_serial_ns);
        let parse_ns = ingest_total_ns.saturating_sub(sub_ns);
        self.finish_checks_timed(&deferred, opts, 0, parse_ns, t_total)
    }
    pub(crate) fn apply_chunk(
        &mut self,
        chunk: &ScannedChunk,
        deferred: &mut Vec<DeferredBody>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), KernelError> {
        use ScanKind::*;
        for &line in &chunk.lines {
            let here = deferred.len() as u32;
            if self.env.exprs.is_pure_bulk()
                && let Some(exp_id) = self.expr_map.next_seq_id()
                && line.id == exp_id
            {
                let seq_entry: Option<(ExprId, (u32, u32), u32)> = match line.kind {
                    App if line.a < exp_id && line.b < exp_id => {
                        let (arg, func) =
                            (self.expr_map.map_seq(line.a), self.expr_map.map_seq(line.b));
                        let (fo, fp, fd) = self.wf_cache.get_raw(func);
                        let (ao, ap, ad) = self.wf_cache.get_raw(arg);
                        let ds = self.dep_rec.on_pair_sum(func, fd, arg, ad, here);
                        Some((
                            self.env.exprs.bulk_app(func, arg),
                            (fo.max(ao), fp | ap),
                            ds,
                        ))
                    }
                    Lam | Pi if self.binders.is_none() && line.a < exp_id && line.c < exp_id => {
                        if self.name_map.has_u32(line.b) {
                            let (body, ty) =
                                (self.expr_map.map_seq(line.a), self.expr_map.map_seq(line.c));
                            let (to, tp, td) = self.wf_cache.get_raw(ty);
                            let (bo, bp, bd) = self.wf_cache.get_raw(body);
                            let ds = self.dep_rec.on_pair_sum(ty, td, body, bd, here);
                            let tag = if matches!(line.kind, Lam) {
                                crate::syntax::expr::TAG_LAM
                            } else {
                                crate::syntax::expr::TAG_PI
                            };
                            Some((
                                self.env.exprs.bulk_binder(tag, ty, body),
                                (to.max(bo), tp | bp),
                                ds,
                            ))
                        } else {
                            None
                        }
                    }
                    Const if line.aux <= 3 => {
                        if let Some(n) = self.name_map.get_u32(line.a) {
                            if line.aux == 0 {
                                let wf = self.env.const_wf(n, &[]);
                                let ds = self.dep_rec.on_const(&self.env, n, here);
                                Some((self.env.exprs.bulk_const(false, n, &[]), wf, ds))
                            } else {
                                let raw3 = [line.b, line.c, line.d];
                                let cnt = line.aux as usize;
                                let (mut us, mut hp, mut ok) = ([0u32; 3], false, true);
                                for k in 0..cnt {
                                    if let Some(u) = self.level_map.get_u32(raw3[k]) {
                                        hp |= level_has_param(&self.env.levels, u);
                                        us[k] = u;
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                }
                                if ok {
                                    let wf = self.env.const_wf(n, &us[..cnt]);
                                    let ds = self.dep_rec.on_const(&self.env, n, here);
                                    Some((self.env.exprs.bulk_const(hp, n, &us[..cnt]), wf, ds))
                                } else {
                                    None
                                }
                            }
                        } else {
                            None
                        }
                    }
                    Bvar => Some((self.env.exprs.bulk_bvar(line.a), (0, 0), 0)),
                    Sort => self.level_map.get_u32(line.a).map(|u| {
                        let wf = self.env.sort_wf(u);
                        (
                            self.env
                                .exprs
                                .bulk_sort(level_has_param(&self.env.levels, u), u),
                            wf,
                            0,
                        )
                    }),
                    Proj if line.b < exp_id => self.name_map.get_u32(line.c).map(|n| {
                        let st = self.expr_map.map_seq(line.b);
                        let (so, sp, sd) = self.wf_cache.get_raw(st);
                        let ds = self.dep_rec.on_one_sum(st, sd, here);
                        (self.env.exprs.bulk_proj(n, line.a, st), (so, sp), ds)
                    }),
                    Let if line.a < exp_id && line.c < exp_id && line.d < exp_id => {
                        self.name_map.has_u32(line.b).then(|| {
                            let (body, ty, val) = (
                                self.expr_map.map_seq(line.a),
                                self.expr_map.map_seq(line.c),
                                self.expr_map.map_seq(line.d),
                            );
                            let (to, tp, td) = self.wf_cache.get_raw(ty);
                            let (vo, vp, vd) = self.wf_cache.get_raw(val);
                            let (bo, bp, bd) = self.wf_cache.get_raw(body);
                            let ds =
                                self.dep_rec
                                    .on_triple_sum((ty, td), (val, vd), (body, bd), here);
                            (
                                self.env.exprs.bulk_let(ty, val, body),
                                (to.max(vo).max(bo), tp | vp | bp),
                                ds,
                            )
                        })
                    }
                    _ => None,
                };
                if let Some((eid, wf, ds)) = seq_entry {
                    self.wf_cache.put_dep(eid, wf, ds);
                    let ok = self.expr_map.insert(u64::from(exp_id), eid);
                    debug_assert!(ok);
                    continue;
                }
            }
            self.apply_scanned(line, &chunk.bytes, &chunk.words, deferred, scratch)?;
        }
        Ok(())
    }
}
