// SPDX-License-Identifier: BSD-2-Clause

//! Olean backend implementation.

use crate::io::olean::*;

pub(crate) struct ModBackend<'a, 'm> {
    pub(crate) label: &'a str,
    pub(crate) arch: &'a OleanArchive<'m>,
    pub(crate) env: &'a mut Environment,
    pub(crate) caches: &'a mut ModuleDecodeCaches,
}

impl<'a, 'm> ModBackend<'a, 'm> {
    pub(crate) fn name(&mut self, ptr: u64) -> Result<NameId, KernelError> {
        intern_name_mut(
            self.label,
            self.arch,
            &mut self.env.names,
            &mut self.caches.names,
            ptr,
        )
    }

    pub(crate) fn name_list(&mut self, list_ptr: u64) -> Result<Vec<NameId>, KernelError> {
        let mut ptrs = Vec::new();
        self.arch
            .for_each_list(list_ptr, |np| {
                ptrs.push(np);
                Ok(())
            })
            .map_err(|e| ser_err(self.label, e))?;
        ptrs.into_iter().map(|np| self.name(np)).collect()
    }
    pub(crate) fn expr(&mut self, ptr: u64) -> Result<ExprId, KernelError> {
        decode_expr_dag(self, ptr)
    }
}

impl OleanDecodeBackend for ModBackend<'_, '_> {
    type Levels<'a>
        = &'a mut LevelBank
    where
        Self: 'a;
    fn label(&self) -> &str {
        self.label
    }
    fn arch(&self) -> &OleanArchive<'_> {
        self.arch
    }
    fn arenas_mut(&mut self) -> (Self::Levels<'_>, &mut ExprBank) {
        (&mut self.env.levels, &mut self.env.exprs)
    }
    fn level_cached(&self, key: u64) -> Option<LevelId> {
        self.caches.levels.get(&key).copied()
    }
    fn cache_level(&mut self, key: u64, id: LevelId) {
        self.caches.levels.insert(key, id);
    }
    fn expr_cached(&self, key: u64) -> Option<ExprId> {
        self.caches.exprs.get(&key).copied()
    }
    fn cache_expr(&mut self, key: u64, id: ExprId) {
        self.caches.exprs.insert(key, id);
    }
    fn binder(
        &mut self,
        name_ptr: u64,
        bi: BinderInfo,
        build: impl FnOnce(&mut ExprBank) -> ExprId,
    ) -> Result<ExprId, KernelError> {
        let Some(binders) = &mut self.caches.binders else {
            return Ok(build(&mut self.env.exprs));
        };
        let name = intern_name_mut(
            self.label,
            self.arch,
            &mut self.env.names,
            &mut self.caches.names,
            name_ptr,
        )?;
        Ok(binders.build(&mut self.env.exprs, name, bi, build))
    }
    fn resolve_level_param(&mut self, name_ptr: u64) -> Result<NameId, KernelError> {
        let pid = self.name(name_ptr)?;
        if pid == ANON_NAME {
            return Err(kerr("anonymous universe parameter in .olean"));
        }
        Ok(pid)
    }
    fn check_nat_lit(&self) -> Result<(), KernelError> {
        Ok(())
    }
    fn check_str_lit(&self) -> Result<(), KernelError> {
        Ok(())
    }
    fn resolve_const(&mut self, name_ptr: u64, _num_levels: usize) -> Result<NameId, KernelError> {
        self.name(name_ptr)
    }
    fn resolve_proj_struct(&mut self, name_ptr: u64) -> Result<NameId, KernelError> {
        self.name(name_ptr)
    }
}

pub(crate) struct WorkerWfBackend<'a, 'env, 'm> {
    pub(crate) label: &'a str,
    pub(crate) mod_idx: u32,
    pub(crate) arch: &'a OleanArchive<'m>,
    pub(crate) env: &'env Environment,
    pub(crate) tc: &'a mut TypeChecker<'env>,
    pub(crate) scratch: &'a mut WorkerDecodeScratch,
    pub(crate) level_params: &'a [NameId],
    pub(crate) caller_safety: Safety,
    pub(crate) wf_ceiling: u32,
    pub(crate) allowed_self: &'a [NameId],
}

impl OleanDecodeBackend for WorkerWfBackend<'_, '_, '_> {
    type Levels<'a>
        = (&'a LevelBank, &'a mut LevelScratch)
    where
        Self: 'a;
    fn label(&self) -> &str {
        self.label
    }
    fn arch(&self) -> &OleanArchive<'_> {
        self.arch
    }
    fn arenas_mut(&mut self) -> (Self::Levels<'_>, &mut ExprBank) {
        let (exprs, levels) = self.tc.arenas_mut();
        (levels, exprs)
    }
    fn level_cached(&self, key: u64) -> Option<LevelId> {
        self.scratch.levels.get(&key).copied()
    }
    fn cache_level(&mut self, key: u64, id: LevelId) {
        self.scratch.levels.insert(key, id);
    }
    fn expr_cached(&self, key: u64) -> Option<ExprId> {
        self.scratch.exprs.get(&key).copied()
    }
    fn cache_expr(&mut self, key: u64, id: ExprId) {
        self.scratch.exprs.insert(key, id);
    }
    fn resolve_level_param(&mut self, name_ptr: u64) -> Result<NameId, KernelError> {
        let Some(pid) = lookup_name_readonly(
            self.label,
            self.mod_idx,
            self.arch,
            &self.env.names,
            &mut self.scratch.names,
            name_ptr,
        )?
        else {
            return Err(kerr("undeclared universe parameter in .olean body"));
        };
        if pid == ANON_NAME || !self.level_params.contains(&pid) {
            return Err(kerr("undeclared universe parameter in .olean body"));
        }
        Ok(pid)
    }
    fn check_nat_lit(&self) -> Result<(), KernelError> {
        if !self.env.nat_verified {
            return Err(kerr("Nat literal used before valid Nat type"));
        }
        Ok(())
    }
    fn check_str_lit(&self) -> Result<(), KernelError> {
        if !self.env.nat_verified || !self.env.contains(self.env.wk.string_ty) {
            return Err(kerr("String literal used before String/Nat types"));
        }
        Ok(())
    }
    fn resolve_const(&mut self, name_ptr: u64, num_levels: usize) -> Result<NameId, KernelError> {
        let Some(cname) = lookup_name_readonly(
            self.label,
            self.mod_idx,
            self.arch,
            &self.env.names,
            &mut self.scratch.names,
            name_ptr,
        )?
        else {
            let raw = self
                .arch
                .format_name(name_ptr)
                .unwrap_or_else(|_| "<unknown>".to_owned());
            return Err(kerr(format!("unknown constant `{raw}`")));
        };
        let fail_c = |msg: String| Err(kerr(msg));
        let Some(info) = self.env.get(cname) else {
            return fail_c(format!(
                "unknown constant `{}`",
                format_name(&self.env.names, cname)
            ));
        };
        if info.order_id >= self.wf_ceiling && !self.allowed_self.contains(&cname) {
            return fail_c(format!(
                "forward reference to constant `{}`",
                format_name(&self.env.names, cname)
            ));
        }
        if self.caller_safety == Safety::Safe && info.safety == Safety::Partial {
            return fail_c(format!(
                "safe declaration references partial constant `{}`",
                format_name(&self.env.names, cname)
            ));
        }
        if self.caller_safety != Safety::Unsafe && info.safety == Safety::Unsafe {
            return fail_c(format!(
                "non-unsafe declaration references unsafe constant `{}`",
                format_name(&self.env.names, cname)
            ));
        }
        if num_levels != info.level_params.len() {
            return fail_c(format!(
                "universe level arity mismatch on `{}`: expected {}, got {num_levels}",
                format_name(&self.env.names, cname),
                info.level_params.len(),
            ));
        }
        Ok(cname)
    }
    fn resolve_proj_struct(&mut self, name_ptr: u64) -> Result<NameId, KernelError> {
        lookup_name_readonly(
            self.label,
            self.mod_idx,
            self.arch,
            &self.env.names,
            &mut self.scratch.names,
            name_ptr,
        )?
        .ok_or_else(|| {
            let raw = self
                .arch
                .format_name(name_ptr)
                .unwrap_or_else(|_| "<unknown>".to_owned());
            kerr(format!("unknown projection structure `{raw}`"))
        })
    }
}
