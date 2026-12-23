// SPDX-License-Identifier: BSD-2-Clause

//! Record operations over shared session state.

use crate::io::import::*;
impl ImporterSession {
    pub(crate) fn ingest_record(
        &mut self,
        cur: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut rec_in: Option<u64> = None;
        let mut name_built: Option<NameId> = None;
        let mut name_num: Option<(u64, u64)> = None;
        let mut rec_il: Option<u64> = None;
        let mut lvl_succ: Option<u64> = None;
        let mut lvl_param: Option<u64> = None;
        let mut lvl_max: Option<(u64, u64)> = None;
        let mut lvl_imax: Option<(u64, u64)> = None;
        let mut rec_ie: Option<u64> = None;
        let mut expr_built: Option<ExprId> = None;
        let mut inner_err: Option<KernelError> = None;

        let ser_res = cur.read_object(|key, c| match key {
            "meta" => c.skip_value(),
            "in" => {
                rec_in = Some(c.read_u64()?);
                Ok(())
            }
            "str" => {
                let (mut pre, mut deferred_s, mut built) = (None, None::<String>, None);
                c.read_object(|k2, c2| match k2 {
                    "pre" => {
                        let p_raw = c2.read_u64()?;
                        pre = Some(p_raw);
                        if let Some(ds) = deferred_s.as_deref() {
                            let pid = match self.resolve_name(p_raw) {
                                Ok(p) => p,
                                Err(ke) => return fail_ser(c2, &mut inner_err, ke),
                            };
                            built = Some(intern_name_str(&mut self.env.names, pid, ds));
                        }
                        Ok(())
                    }
                    "str" => {
                        let js = c2.read_str()?;
                        if let Some(p_raw) = pre {
                            let pid = match self.resolve_name(p_raw) {
                                Ok(p) => p,
                                Err(ke) => return fail_ser(c2, &mut inner_err, ke),
                            };
                            built = Some(intern_name_str(&mut self.env.names, pid, js.as_str()));
                        } else {
                            deferred_s = Some(js.as_str().to_owned());
                        }
                        Ok(())
                    }
                    _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                })?;
                name_built = Some(
                    built.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                );
                Ok(())
            }
            "num" => {
                let mut pre = None;
                let mut num = None;
                c.read_object(|k2, c2| match k2 {
                    "pre" => {
                        pre = Some(c2.read_u64()?);
                        Ok(())
                    }
                    "i" => {
                        num = Some(c2.read_u64()?);
                        Ok(())
                    }
                    _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
                })?;
                name_num = Some((
                    pre.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                    num.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                ));
                Ok(())
            }
            "il" => {
                rec_il = Some(c.read_u64()?);
                Ok(())
            }
            "succ" => {
                lvl_succ = Some(c.read_u64()?);
                Ok(())
            }
            "param" => {
                lvl_param = Some(c.read_u64()?);
                Ok(())
            }
            "max" => {
                lvl_max = Some(read_u64_pair(c)?);
                Ok(())
            }
            "imax" => {
                lvl_imax = Some(read_u64_pair(c)?);
                Ok(())
            }
            "ie" => {
                rec_ie = Some(c.read_u64()?);
                Ok(())
            }
            "bvar" => {
                expr_built = Some(self.env.exprs.mk_bvar(c.read_u32()?));
                Ok(())
            }
            "sort" => {
                let raw_u = c.read_u64()?;
                match self.resolve_level(raw_u) {
                    Ok(u) => {
                        expr_built = Some(self.env.exprs.mk_sort(&self.env.levels, u));
                        Ok(())
                    }
                    Err(ke) => fail_ser(c, &mut inner_err, ke),
                }
            }
            "natVal" => {
                let s = c.read_str()?;
                match parse_decimal_nat(s.as_str()) {
                    Some(nl) => {
                        expr_built = Some(self.env.exprs.intern_nat(nl));
                        Ok(())
                    }
                    None => fail_ser(c, &mut inner_err, kerr("invalid natVal decimal string")),
                }
            }
            "strVal" => {
                let s = c.read_str()?;
                expr_built = Some(self.env.exprs.intern_str(s.as_str()));
                Ok(())
            }
            "const" => match self.parse_expr_const(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "app" => match self.parse_expr_app(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "lam" => match self.parse_expr_binder(c, false) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "forallE" => match self.parse_expr_binder(c, true) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "letE" => match self.parse_expr_let(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "proj" => match self.parse_expr_proj(c) {
                Ok(eid) => {
                    expr_built = Some(eid);
                    Ok(())
                }
                Err(ke) => fail_ser(c, &mut inner_err, ke),
            },
            "axiom" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| {
                s.ingest_decl(c2, DeclTag::Axiom, deferred)
            }),
            "opaque" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| {
                s.ingest_decl(c2, DeclTag::Opaque, deferred)
            }),
            "thm" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| {
                s.ingest_decl(c2, DeclTag::Thm, deferred)
            }),
            "def" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| {
                s.ingest_decl(c2, DeclTag::Def, deferred)
            }),
            "quot" => self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_quot(c2)),
            "inductive" => {
                self.wrap_decl_parse(c, &mut inner_err, |s, c2| s.ingest_inductive(c2, deferred))
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
        });

        if let Some(ke) = inner_err {
            return Err(ke);
        }
        if let Err(se) = ser_res {
            return Err(kerr(format!("JSON syntax error: {se}")));
        }

        if let Some(id) = rec_in {
            if id == 0 {
                return Err(kerr("cannot redefine anonymous name id 0"));
            }
            let nid = if let Some(built) = name_built {
                built
            } else if let Some((pre_raw, num)) = name_num {
                let pre = self.resolve_name(pre_raw)?;
                intern_name_num(&mut self.env.names, pre, num)
            } else {
                return Err(kerr("incomplete `in` record"));
            };
            if !self.name_map.insert(id, nid) {
                return Err(kerr(format!("duplicate export name id {id}")));
            }
        } else if let Some(id) = rec_il {
            if id == 0 {
                return Err(kerr("cannot redefine zero level id 0"));
            }
            let lid = if let Some(u_raw) = lvl_succ {
                let u = self.resolve_level(u_raw)?;
                intern_level_succ(&mut self.env.levels, u)
            } else if let Some(p_raw) = lvl_param {
                let p = self.resolve_name(p_raw)?;
                if p == 0 {
                    return Err(kerr("anonymous universe parameter"));
                }
                intern_level_param(&mut self.env.levels, p)
            } else if let Some((a_raw, b_raw)) = lvl_max {
                let a = self.resolve_level(a_raw)?;
                let b = self.resolve_level(b_raw)?;
                intern_level_max(&mut self.env.levels, a, b)
            } else if let Some((a_raw, b_raw)) = lvl_imax {
                let a = self.resolve_level(a_raw)?;
                let b = self.resolve_level(b_raw)?;
                intern_level_imax(&mut self.env.levels, a, b)
            } else {
                return Err(kerr("incomplete `il` record"));
            };
            if !self.level_map.insert(id, lid) {
                return Err(kerr(format!("duplicate export level id {id}")));
            }
        } else if let Some(id) = rec_ie {
            let eid = expr_built.ok_or_else(|| kerr("incomplete `ie` record"))?;
            self.env.record_expr_wf(&mut self.wf_cache, eid);
            let here = deferred.len() as u32;
            if eid >= self.dep_rec.expr_start {
                let ds = self.compute_expr_dep(eid, here);
                let wf = self.wf_cache.node_one(eid);
                self.wf_cache.put_dep(eid, wf, ds);
            } else {
                self.dep_rec.on_root(&self.wf_cache, eid, here);
            }
            if !self.expr_map.insert(id, eid) {
                return Err(kerr(format!("duplicate export expr id {id}")));
            }
        }
        Ok(())
    }
}
