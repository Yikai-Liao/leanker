// SPDX-License-Identifier: BSD-2-Clause

//! Declarations operations over shared session state.

use crate::io::import::*;
impl ImporterSession {
    pub(crate) fn wrap_decl_parse<'de, 's>(
        &mut self,
        c: &mut JsonCursor<'de, 's>,
        inner_err: &mut Option<KernelError>,
        f: impl FnOnce(&mut Self, &mut JsonCursor<'de, 's>) -> Result<(), KernelError>,
    ) -> flexser::Result<()> {
        match f(self, c) {
            Ok(()) => {
                self.decl_count += 1;
                Ok(())
            }
            Err(ke) => fail_ser(c, inner_err, ke),
        }
    }
    pub(crate) fn parse_expr_const(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
    ) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut us = std::mem::take(&mut self.scratch_levels);
        us.clear();
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => {
                name = Some(resolved(c2, &mut err, |raw| self.resolve_name(raw))?);
                Ok(())
            }
            "us" => c2.read_array(|c3| match self.resolve_level(c3.read_u64()?) {
                Ok(u) => {
                    us.push(u);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| kerr(se.to_string())))?;
        let n = name.ok_or_else(|| kerr("missing const.name"))?;
        let e = self.env.exprs.mk_const(&self.env.levels, n, &us);
        self.scratch_levels = us;
        Ok(e)
    }

    pub(crate) fn parse_expr_app(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
    ) -> Result<ExprId, KernelError> {
        let mut func = None;
        let mut arg = None;
        read_object!(self, c,
            "fn" => func: opt_expr,
            "arg" => arg: opt_expr,
        )?;
        Ok(self.env.exprs.mk_app(
            func.ok_or_else(|| kerr("missing app.fn"))?,
            arg.ok_or_else(|| kerr("missing app.arg"))?,
        ))
    }

    pub(crate) fn parse_expr_binder(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        is_pi: bool,
    ) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut ty = None;
        let mut body = None;
        let mut bi = BinderInfo::Default;
        read_object!(self, c,
            "name" => name: opt_name,
            "type" => ty: opt_expr,
            "body" => body: opt_expr,
            "binderInfo" => bi: binder,
        )?;
        let n = name.unwrap_or(0);
        let t = ty.ok_or_else(|| kerr("missing binder.type"))?;
        let b = body.ok_or_else(|| kerr("missing binder.body"))?;
        Ok(self.make_binder(is_pi, n, bi, t, b))
    }

    pub(super) fn make_binder(
        &mut self,
        is_pi: bool,
        n: NameId,
        bi: BinderInfo,
        ty: ExprId,
        body: ExprId,
    ) -> ExprId {
        let build = |exprs: &mut crate::ExprBank| {
            if is_pi {
                exprs.mk_pi(n, bi, ty, body)
            } else {
                exprs.mk_lam(n, bi, ty, body)
            }
        };
        match &mut self.binders {
            Some(binders) => binders.build(&mut self.env.exprs, n, bi, build),
            None => build(&mut self.env.exprs),
        }
    }

    pub(crate) fn parse_expr_let(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
    ) -> Result<ExprId, KernelError> {
        let mut name = None;
        let mut ty = None;
        let mut val = None;
        let mut body = None;
        let mut nondep = false;
        read_object!(self, c,
            "name" => name: opt_name,
            "type" => ty: opt_expr,
            "value" => val: opt_expr,
            "body" => body: opt_expr,
            "nondep" => nondep: bool,
        )?;
        let _ = nondep;
        Ok(self.env.exprs.mk_let(
            name.unwrap_or(0),
            ty.ok_or_else(|| kerr("missing letE.type"))?,
            val.ok_or_else(|| kerr("missing letE.value"))?,
            body.ok_or_else(|| kerr("missing letE.body"))?,
        ))
    }

    pub(crate) fn parse_expr_proj(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
    ) -> Result<ExprId, KernelError> {
        let mut sname = None;
        let mut idx = None;
        let mut s = None;
        read_object!(self, c,
            "typeName" => sname: opt_name,
            "idx" => idx: opt_u32,
            "struct" => s: opt_expr,
        )?;
        Ok(self.env.exprs.mk_proj(
            sname.ok_or_else(|| kerr("missing proj.typeName"))?,
            idx.ok_or_else(|| kerr("missing proj.idx"))?,
            s.ok_or_else(|| kerr("missing proj.struct"))?,
        ))
    }

    pub(crate) fn read_name_array(
        &self,
        c: &mut JsonCursor<'_, '_>,
        err: &mut Option<KernelError>,
    ) -> flexser::Result<Vec<NameId>> {
        let mut out = Vec::new();
        self.read_name_array_into(c, err, &mut out)?;
        Ok(out)
    }

    pub(crate) fn read_name_array_into(
        &self,
        c: &mut JsonCursor<'_, '_>,
        err: &mut Option<KernelError>,
        out: &mut Vec<NameId>,
    ) -> flexser::Result<()> {
        out.clear();
        c.read_array(|c2| match self.resolve_name(c2.read_u64()?) {
            Ok(n) => {
                out.push(n);
                Ok(())
            }
            Err(ke) => fail_ser(c2, err, ke),
        })
    }

    pub(crate) fn validate_decl_header(
        &self,
        name: NameId,
        lparams: &[NameId],
    ) -> Result<(), KernelError> {
        if name == 0 {
            return Err(kerr("anonymous declaration name"));
        }
        if lparams.contains(&0) || has_dup_names(lparams) {
            return Err(KernelError::new(
                Some(format_name(&self.env.names, name)),
                "invalid or duplicate universe parameters",
            ));
        }
        Ok(())
    }

    pub(crate) fn ingest_decl(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        tag: DeclTag,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut d = Declaration::new(
            tag,
            std::mem::take(&mut self.scratch_lparams),
            std::mem::take(&mut self.scratch_names),
        );
        let mut err = None;
        c.read_object(|k, c| {
            match k {
                "name" => d.name = Some(resolved(c, &mut err, |raw| self.resolve_name(raw))?),
                "type" => d.ty = Some(resolved(c, &mut err, |raw| self.resolve_expr(raw))?),
                "value" if tag != DeclTag::Axiom => {
                    d.value = Some(resolved(c, &mut err, |raw| self.resolve_expr(raw))?)
                }
                "levelParams" => self.read_name_array_into(c, &mut err, &mut d.params)?,
                "all" if tag != DeclTag::Axiom => {
                    self.read_name_array_into(c, &mut err, &mut d.all)?
                }
                "isUnsafe" if matches!(tag, DeclTag::Axiom | DeclTag::Opaque) => {
                    d.safety = if c.read_bool()? {
                        Safety::Unsafe
                    } else {
                        Safety::Safe
                    }
                }
                "safety" if tag == DeclTag::Def => {
                    d.safety = match c.read_str()?.as_str() {
                        "safe" => Safety::Safe,
                        "partial" => Safety::Partial,
                        "unsafe" => Safety::Unsafe,
                        _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
                    }
                }
                "hints" if tag == DeclTag::Def => {
                    d.red = if c.peek_ws()? == b'"' {
                        match c.read_str()?.as_str() {
                            "abbrev" => Reducibility::Abbrev,
                            "opaque" => Reducibility::Opaque,
                            _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
                        }
                    } else {
                        let mut h = None;
                        c.read_object(|k, c| match k {
                            "regular" => {
                                h = Some(c.read_u32()?);
                                Ok(())
                            }
                            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
                        })?;
                        Reducibility::Regular(
                            h.ok_or_else(|| SerError::new(ErrorCode::InvalidSyntax, c.position()))?,
                        )
                    };
                }
                _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
            }
            Ok(())
        })
        .map_err(|se| err.unwrap_or_else(|| kerr(se.to_string())))?;
        self.admit_decl(d, deferred)
    }

    pub(crate) fn compute_expr_dep(&mut self, eid: ExprId, here: u32) -> u32 {
        let ent = self.env.exprs.entry(eid);
        match ent.w0 & 0xF {
            3 => self.dep_rec.on_const(&self.env, ent.w1, here),
            4..=6 => self.dep_rec.on_pair(&self.wf_cache, ent.w1, ent.w2, here),
            7 => self
                .dep_rec
                .on_triple(&self.wf_cache, ent.w1, ent.w2, ent.w3, here),
            9 => self.dep_rec.on_str(&self.env, here),
            10 => self.dep_rec.on_one(&self.wf_cache, ent.w3, here),
            _ => 0,
        }
    }

    pub(crate) fn admit_decl(
        &mut self,
        d: Declaration,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let missing = |field| kerr(format!("missing {}.{field}", d.tag.label()));
        let n = d.name.ok_or_else(|| missing("name"))?;
        let t = d.ty.ok_or_else(|| missing("type"))?;
        let v = if d.tag == DeclTag::Axiom {
            0
        } else {
            d.value.ok_or_else(|| missing("value"))?
        };
        self.validate_decl_header(n, &d.params)?;
        let pre_ceiling = self.env.len() as u32;
        let ty_ceiling = if d.tag == DeclTag::Axiom {
            pre_ceiling
        } else {
            u32::MAX
        };
        self.check_wf_profiled(t, &d.params, d.safety, ty_ceiling, &[])
            .map_err(|e| KernelError::new(Some(format_name(&self.env.names, n)), e.message))?;
        let kind = match d.tag {
            DeclTag::Axiom => DeclKind::Axiom,
            DeclTag::Opaque => DeclKind::Opaque,
            DeclTag::Thm => DeclKind::Theorem,
            DeclTag::Def => DeclKind::Def {
                value: (d.safety == Safety::Safe).then_some(v),
                reducibility: if d.safety == Safety::Safe {
                    d.red
                } else {
                    Reducibility::Opaque
                },
            },
        };
        self.env.insert(ConstantInfo {
            name: n,
            level_params: d.params.clone(),
            ty: t,
            safety: d.safety,
            order_id: 0,
            kind,
        })?;
        let order_ceiling = if d.safety != Safety::Safe && d.tag != DeclTag::Axiom {
            self.env.len() as u32
        } else {
            pre_ceiling
        };
        let task = if d.tag == DeclTag::Axiom {
            DeferredTask::Axiom { ty: t }
        } else {
            let allowed_self = if d.safety != Safety::Safe {
                if d.all.is_empty() {
                    std::slice::from_ref(&n)
                } else {
                    &d.all
                }
            } else {
                &[]
            };
            self.check_wf_profiled(v, &d.params, d.safety, pre_ceiling, allowed_self)
                .map_err(|e| KernelError::new(Some(format_name(&self.env.names, n)), e.message))?;
            DeferredTask::Body {
                ty: t,
                value: v,
                require_prop_ty: d.tag == DeclTag::Thm,
            }
        };
        let here = deferred.len() as u32;
        self.dep_rec.on_root(&self.wf_cache, t, here);
        if d.tag != DeclTag::Axiom {
            self.dep_rec.on_root(&self.wf_cache, v, here);
        }
        deferred.push(DeferredBody {
            decl_index: self.decl_count,
            order_ceiling,
            name: n,
            task,
        });
        self.dep_rec.finish_deferred(
            pre_ceiling as usize,
            self.env.len(),
            self.env.exprs.len() as u32,
            here,
        );
        self.scratch_lparams = d.params;
        self.scratch_names = d.all;
        Ok(())
    }

    pub(crate) fn ingest_quot(&mut self, c: &mut JsonCursor<'_, '_>) -> Result<(), KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut kind_str = None;
        let mut err = None;
        c.read_object(|k, c2| match k {
            "name" => {
                name = Some(resolved(c2, &mut err, |raw| self.resolve_name(raw))?);
                Ok(())
            }
            "levelParams" => {
                lparams = self.read_name_array(c2, &mut err)?;
                Ok(())
            }
            "type" => {
                ty = Some(resolved(c2, &mut err, |raw| self.resolve_expr(raw))?);
                Ok(())
            }
            "kind" => {
                kind_str = Some(c2.read_str()?.as_str().to_owned());
                Ok(())
            }
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| kerr(se.to_string())))?;

        let n = name.ok_or_else(|| kerr("missing quot.name"))?;
        let t = ty.ok_or_else(|| kerr("missing quot.type"))?;
        let ks = kind_str.ok_or_else(|| kerr("missing quot.kind"))?;
        self.validate_decl_header(n, &lparams)?;
        let prev_c = self.env.len();
        check_and_add_quot(&mut self.env, n, lparams, t, &ks)?;
        self.env.sync_wf_cache(&mut self.wf_cache);
        let cur_u = self.dep_rec.unit_spans.len() as u32;
        self.dep_rec.finish_non_deferred(
            prev_c,
            self.env.len(),
            self.env.exprs.len() as u32,
            cur_u,
        );
        Ok(())
    }

    pub(crate) fn ingest_inductive(
        &mut self,
        c: &mut JsonCursor<'_, '_>,
        deferred: &mut Vec<DeferredBody>,
    ) -> Result<(), KernelError> {
        let mut types = Vec::new();
        let mut ctors = Vec::new();
        let mut recs = Vec::new();
        let mut err = None;

        c.read_object(|k, c2| match k {
            "types" => c2.read_array(|c3| match self.parse_raw_ind_type(c3) {
                Ok(t) => {
                    types.push(t);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            "ctors" => c2.read_array(|c3| match self.parse_raw_ctor(c3) {
                Ok(ct) => {
                    ctors.push(ct);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            "recs" => c2.read_array(|c3| match self.parse_raw_rec(c3) {
                Ok(rc) => {
                    recs.push(rc);
                    Ok(())
                }
                Err(ke) => fail_ser(c3, &mut err, ke),
            }),
            _ => Err(SerError::new(ErrorCode::InvalidSyntax, c2.position())),
        })
        .map_err(|se| err.unwrap_or_else(|| kerr(se.to_string())))?;

        let t0 = if self.track_profile {
            Some(Instant::now())
        } else {
            None
        };
        let here = deferred.len() as u32;
        for it in &types {
            self.dep_rec.on_root(&self.wf_cache, it.ty, here);
        }
        for ct in &ctors {
            self.dep_rec.on_root(&self.wf_cache, ct.ty, here);
        }
        for rc in &recs {
            self.dep_rec.on_root(&self.wf_cache, rc.ty, here);
            for rl in &rc.rules {
                self.dep_rec.on_root(&self.wf_cache, rl.rhs, here);
            }
        }
        let first_name = types.first().map_or(0, |t| t.name);
        let prev_c = self.env.len();
        // An eager checker can recycle the entire overlay. Seal live syntax
        // on owned imports, but never move a rollback checkpoint's base.
        if self.env.exprs.has_base() && self.env.sealed_watermark.is_none() {
            self.env.exprs.seal_shared();
        }
        let maybe_def =
            try_admit_inductive_deferred(&mut self.env, types, ctors, recs, &mut self.wf_cache)?;
        if let Some(st) = t0 {
            self.ind_serial_ns += st.elapsed().as_nanos() as u64;
        }
        if let Some(d_ind) = maybe_def {
            deferred.push(DeferredBody {
                decl_index: self.decl_count,
                order_ceiling: d_ind.order_ceiling,
                name: first_name,
                task: DeferredTask::Inductive(Box::new(d_ind)),
            });
            self.dep_rec
                .finish_deferred(prev_c, self.env.len(), self.env.exprs.len() as u32, here);
        } else if prev_c < self.env.len() {
            deferred.push(DeferredBody {
                decl_index: self.decl_count,
                order_ceiling: prev_c as u32,
                name: first_name,
                task: DeferredTask::Done,
            });
            self.dep_rec
                .finish_deferred(prev_c, self.env.len(), self.env.exprs.len() as u32, here);
        } else {
            self.dep_rec.finish_non_deferred(
                prev_c,
                self.env.len(),
                self.env.exprs.len() as u32,
                here,
            );
        }
        Ok(())
    }

    pub(crate) fn parse_raw_ind_type(
        &self,
        c: &mut JsonCursor<'_, '_>,
    ) -> Result<RawIndType, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut num_params = 0u32;
        let mut num_indices = 0u32;
        let mut all = Vec::new();
        let mut ctors = Vec::new();
        let mut num_nested = 0u32;
        let mut is_rec = false;
        let mut is_reflexive = false;
        let mut unsafe_decl = false;
        read_object!(self, c,
            "name" => name: opt_name,
            "levelParams" => lparams: names,
            "type" => ty: opt_expr,
            "numParams" => num_params: u32,
            "numIndices" => num_indices: u32,
            "all" => all: names,
            "ctors" => ctors: names,
            "numNested" => num_nested: u32,
            "isRec" => is_rec: bool,
            "isReflexive" => is_reflexive: bool,
            "isUnsafe" => unsafe_decl: bool,
        )?;

        let n = name.ok_or_else(|| kerr("missing indType.name"))?;
        let t = ty.ok_or_else(|| kerr("missing indType.type"))?;
        self.validate_decl_header(n, &lparams)?;
        Ok(RawIndType {
            name: n,
            level_params: lparams,
            ty: t,
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_reflexive,
            unsafe_decl,
        })
    }

    pub(crate) fn parse_raw_ctor(
        &self,
        c: &mut JsonCursor<'_, '_>,
    ) -> Result<RawCtor, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut induct = None;
        let mut cidx = 0u32;
        let mut num_params = 0u32;
        let mut num_fields = 0u32;
        let mut unsafe_decl = false;
        read_object!(self, c,
            "name" => name: opt_name,
            "levelParams" => lparams: names,
            "type" => ty: opt_expr,
            "induct" => induct: opt_name,
            "cidx" => cidx: u32,
            "numParams" => num_params: u32,
            "numFields" => num_fields: u32,
            "isUnsafe" => unsafe_decl: bool,
        )?;

        let n = name.ok_or_else(|| kerr("missing ctor.name"))?;
        let t = ty.ok_or_else(|| kerr("missing ctor.type"))?;
        let ind = induct.ok_or_else(|| kerr("missing ctor.induct"))?;
        self.validate_decl_header(n, &lparams)?;
        Ok(RawCtor {
            name: n,
            level_params: lparams,
            ty: t,
            induct: ind,
            cidx,
            num_params,
            num_fields,
            unsafe_decl,
        })
    }

    pub(crate) fn parse_raw_rec(&self, c: &mut JsonCursor<'_, '_>) -> Result<RawRec, KernelError> {
        let mut name = None;
        let mut lparams = Vec::new();
        let mut ty = None;
        let mut all = Vec::new();
        let mut num_params = 0u32;
        let mut num_indices = 0u32;
        let mut num_motives = 0u32;
        let mut num_minors = 0u32;
        let mut rules = Vec::new();
        let mut k_flag = false;
        let mut unsafe_decl = false;
        read_object!(self, c,
            "name" => name: opt_name,
            "levelParams" => lparams: names,
            "type" => ty: opt_expr,
            "all" => all: names,
            "numParams" => num_params: u32,
            "numIndices" => num_indices: u32,
            "numMotives" => num_motives: u32,
            "numMinors" => num_minors: u32,
            "rules" => rules: rules,
            "k" => k_flag: bool,
            "isUnsafe" => unsafe_decl: bool,
        )?;

        let n = name.ok_or_else(|| kerr("missing rec.name"))?;
        let t = ty.ok_or_else(|| kerr("missing rec.type"))?;
        self.validate_decl_header(n, &lparams)?;
        Ok(RawRec {
            name: n,
            level_params: lparams,
            ty: t,
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k: k_flag,
            unsafe_decl,
        })
    }

    pub(crate) fn parse_rec_rule(
        &self,
        c: &mut JsonCursor<'_, '_>,
    ) -> Result<RecRule, KernelError> {
        let mut ctor = None;
        let mut nfields = 0u32;
        let mut rhs = None;
        read_object!(self, c,
            "ctor" => ctor: opt_name,
            "nfields" => nfields: u32,
            "rhs" => rhs: opt_expr,
        )?;
        Ok(RecRule {
            ctor: ctor.ok_or_else(|| kerr("missing rule.ctor"))?,
            nfields,
            rhs: rhs.ok_or_else(|| kerr("missing rule.rhs"))?,
        })
    }
}
