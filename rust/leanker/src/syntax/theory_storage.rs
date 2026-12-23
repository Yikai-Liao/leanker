// SPDX-License-Identifier: BSD-2-Clause

//! Environment construction, transactions, declaration lookup, and admission.

use std::sync::Arc;
use stria::{FlatMap, FlatSet};

use crate::expr::ExprArena;
use crate::syntax::{
    LevelBank, NameBank, NameId, format_name, merge_level_scratch, rewind_levels, rewind_names,
    sync_level_scratch_base,
};

use crate::syntax::theory::{
    CachedTcHolder, ConstantInfo, DeclKind, DeclSigMeta, EnvMark, Environment, KernelError,
};

impl Environment {
    /// Creates an empty [`Environment`].
    pub fn new() -> Self {
        Self::with_expr_capacity(1024)
    }

    /// Creates an empty [`Environment`] pre-sized for `expr_cap` expression nodes.
    pub fn with_expr_capacity(expr_cap: usize) -> Self {
        let mut names = NameBank::with_capacity((expr_cap / 16).max(512));
        let wk = WellKnownNames::new(&mut names);
        let ccap = (expr_cap / 64).max(256);
        Self {
            names,
            levels: LevelBank::new(),
            exprs: ExprArena::with_node_capacity(expr_cap),
            wk,
            const_vec: Vec::with_capacity(ccap),
            const_idx: vec![u32::MAX; (ccap * 4).max(1024)],
            sigs: FlatMap::new(),
            axioms_used: FlatSet::new(),
            nat_verified: false,
            nat_verified_at: u32::MAX,
            bool_verified: false,
            quot_initialized: false,
            sealed_watermark: None,
            sealed_plans: None,
            tc_saved: CachedTcHolder(None),
        }
    }

    pub(crate) fn for_import(syntax: Option<&Self>, expr_cap: usize) -> Self {
        match syntax {
            Some(base) => {
                let mut exprs = base.exprs.clone();
                exprs.ensure_interned_for_fork();
                Self {
                    names: base.names.clone(),
                    levels: base.levels.clone(),
                    exprs,
                    wk: base.wk,
                    const_vec: Vec::with_capacity(256),
                    const_idx: vec![u32::MAX; base.names.len().max(1024)],
                    sigs: FlatMap::new(),
                    axioms_used: FlatSet::new(),
                    nat_verified: false,
                    nat_verified_at: u32::MAX,
                    bool_verified: false,
                    quot_initialized: false,
                    sealed_watermark: None,
                    sealed_plans: None,
                    tc_saved: CachedTcHolder(None),
                }
            }
            None => Self::with_expr_capacity(expr_cap),
        }
    }

    pub(crate) fn declarations(&self) -> impl Iterator<Item = &ConstantInfo> {
        self.const_vec.iter()
    }

    pub(crate) fn axiom_ids(&self) -> impl Iterator<Item = NameId> + '_ {
        self.axioms_used.iter().copied()
    }

    pub(crate) fn ensure_expr_intern_ready(&mut self) {
        self.exprs.ensure_interned_for_fork();
    }

    pub(crate) fn invalidate_tc_cache(&mut self) {
        self.tc_saved.0 = None;
        self.sealed_plans = None;
    }

    pub(crate) fn remove_constant(&mut self, name: NameId) {
        if let Some(&pos) = self.const_idx.get(name as usize)
            && pos != u32::MAX
        {
            self.const_idx[name as usize] = u32::MAX;
            let _ = self.const_vec.remove(pos as usize);
            for i in (pos as usize)..self.const_vec.len() {
                let nm = self.const_vec[i].name;
                self.const_idx[nm as usize] = i as u32;
            }
            self.tc_saved.0 = None;
            self.sealed_plans = None;
        }
        let _ = self.sigs.remove(&name);
        let _ = self.axioms_used.remove(&name);
    }

    /// Seals shared arenas for zero-copy parallel worker sessions.
    pub fn seal_shared(&mut self) {
        self.tc_saved.0 = None;
        self.exprs.seal_shared();
        self.sealed_plans = Some(Arc::new(self.build_sealed_plans()));
    }

    pub(crate) fn pin_order_ceiling(&self) -> u32 {
        let mut pin = if self.nat_verified_at != u32::MAX {
            self.nat_verified_at
        } else {
            0
        };
        let w = &self.wk;
        for nm in [
            w.nat,
            w.nat_zero,
            w.nat_succ,
            w.bool_ty,
            w.bool_false,
            w.bool_true,
            w.string_ty,
            w.string_mk,
            w.string_of_list,
            w.char_ty,
            w.char_of_nat,
            w.list_ty,
            w.list_nil,
            w.list_cons,
        ] {
            if let Some(i) = self.get(nm) {
                pin = pin.max(i.order_id + 1);
            }
        }
        pin
    }

    /// Captures a single-owner [`EnvMark`] watermark for O(|delta|) rollback.
    pub fn checkpoint(&mut self) -> EnvMark {
        if let Some((sc, sn)) = self.sealed_watermark {
            assert!(
                self.const_vec.len() == sc
                    && self.names.len() == sn
                    && self.exprs.overlay_is_empty(),
                "nested checkpoint with dirty overlay is forbidden; rollback first"
            );
        }
        self.seal_shared();
        self.sealed_watermark = Some((self.const_vec.len(), self.names.len()));
        EnvMark {
            names_mark: self.names.mark(),
            const_log_len: self.const_vec.len(),
            base_expr_nodes: self.exprs.base_len(),
            level_mark: self.levels.mark(),
            nat_verified: self.nat_verified,
            bool_verified: self.bool_verified,
            quot_initialized: self.quot_initialized,
        }
    }

    pub(crate) fn commit_checkpoint(&mut self) {
        self.sealed_watermark = None;
    }

    /// Rolls the environment back to `mark`.
    pub fn rollback(&mut self, mark: &EnvMark) {
        self.rollback_with(mark, |_| {});
    }

    /// Rolls the environment back to `mark`, invoking `on_remove` for each delta `NameId`.
    pub fn rollback_with(&mut self, mark: &EnvMark, mut on_remove: impl FnMut(NameId)) {
        assert_eq!(self.exprs.base_len(), mark.base_expr_nodes);
        if mark.const_log_len < self.const_vec.len() {
            for info in self.const_vec.drain(mark.const_log_len..).rev() {
                let name = info.name;
                if let Some(slot) = self.const_idx.get_mut(name as usize) {
                    *slot = u32::MAX;
                }
                let _ = self.sigs.remove(&name);
                let _ = self.axioms_used.remove(&name);
                on_remove(name);
            }
        }
        rewind_names(&mut self.names, mark.names_mark);
        self.const_idx.truncate(self.names.len());
        rewind_levels(&mut self.levels, mark.level_mark);
        self.exprs.reset_worker_overlay();
        self.nat_verified = mark.nat_verified;
        if !self.nat_verified {
            self.nat_verified_at = u32::MAX;
        }
        self.bool_verified = mark.bool_verified;
        self.quot_initialized = mark.quot_initialized;
        self.sealed_plans = None;
        if let Some(ref mut s) = self.tc_saved.0 {
            s.reset_all(&self.levels);
        }
    }

    /// Attaches surface binder signature metadata for constant `name`.
    pub fn set_sig_meta(&mut self, name: NameId, meta: DeclSigMeta) {
        if !meta.params.is_empty() || !meta.val_binders.is_empty() {
            self.sigs.insert(name, meta);
        }
    }

    /// Looks up surface binder signature metadata for constant `name`.
    pub fn get_sig_meta(&self, name: NameId) -> Option<&DeclSigMeta> {
        self.sigs.get(&name)
    }

    /// Runs a single-threaded typechecker pass inside a transient expression overlay when sealed.
    pub fn with_transient_tc<R>(
        &mut self,
        f: impl FnOnce(&mut crate::check::checker::TypeChecker<'_>) -> R,
    ) -> R {
        if !self.exprs.has_base() {
            return self.with_tc(f);
        }
        let lmark = self.levels.mark();
        let scope = self.exprs.begin_transient_scope();
        let res = self.with_tc(f);
        let discarded = self.exprs.end_transient_scope(scope);
        let grew_levels = self.levels.len() > lmark.nodes_len() as usize;
        if discarded {
            rewind_levels(&mut self.levels, lmark);
        }
        if (discarded || grew_levels)
            && let Some(ref mut s) = self.tc_saved.0
        {
            s.reset_all(&self.levels);
        }
        res
    }

    /// Runs a single-threaded typechecker pass reusing persistent closed-term caches.
    pub fn with_tc<R>(
        &mut self,
        f: impl FnOnce(&mut crate::check::checker::TypeChecker<'_>) -> R,
    ) -> R {
        self.with_scoped_tc(|s| f(&mut s.tc))
    }

    /// Runs a persistent local-context [`crate::check::checker::ScopedTcSession`].
    pub fn with_scoped_tc<R>(
        &mut self,
        f: impl FnOnce(&mut crate::check::checker::ScopedTcSession<'_>) -> R,
    ) -> R {
        let exprs = std::mem::replace(&mut self.exprs, ExprArena::empty_placeholder());
        let mut saved = self
            .tc_saved
            .0
            .take()
            .map(|b| *b)
            .unwrap_or_else(|| SavedTcState::new(&self.levels));
        if sync_level_scratch_base(&self.levels, &mut saved.level_scratch) {
            saved.reset_all(&self.levels);
        }
        let ceil = self.const_vec.len() as u32;
        let mut sess = crate::check::checker::ScopedTcSession::from_saved(self, exprs, saved, ceil);
        let res = f(&mut sess);
        let (exprs, mut saved) = sess.into_parts();
        merge_level_scratch(&mut self.levels, &mut saved.level_scratch);
        self.exprs = exprs;
        self.tc_saved.0 = Some(Box::new(saved));
        res
    }

    /// Number of admitted constants in the environment.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.const_vec.len()
    }

    /// Returns `true` when no constants have been admitted.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.const_vec.is_empty()
    }

    /// Looks up a constant by [`NameId`].
    #[inline(always)]
    pub fn get(&self, name: NameId) -> Option<&ConstantInfo> {
        let idx = *self.const_idx.get(name as usize)?;
        (idx != u32::MAX).then(|| &self.const_vec[idx as usize])
    }

    /// Looks up a constant visible strictly before `order_ceiling`.
    #[inline(always)]
    pub fn get_visible(&self, name: NameId, order_ceiling: u32) -> Option<&ConstantInfo> {
        self.get(name).filter(|info| info.order_id < order_ceiling)
    }

    /// Returns `true` if `name` is already declared.
    #[inline(always)]
    pub fn contains(&self, name: NameId) -> bool {
        self.const_idx
            .get(name as usize)
            .is_some_and(|&i| i != u32::MAX)
    }

    /// Sorted list of axiom names present in the environment.
    pub fn axiom_names(&self) -> Vec<String> {
        let mut out: Vec<String> = self
            .axioms_used
            .iter()
            .map(|&n| format_name(&self.names, n))
            .collect();
        out.sort();
        out
    }

    /// Inserts a newly verified [`ConstantInfo`], rejecting duplicate declarations.
    pub(crate) fn insert(&mut self, mut info: ConstantInfo) -> Result<(), KernelError> {
        if self.contains(info.name) {
            return Err(KernelError::new(
                Some(format_name(&self.names, info.name)),
                "duplicate declaration name",
            ));
        }
        let idx = self.const_vec.len() as u32;
        info.order_id = idx;
        if matches!(info.kind, DeclKind::Axiom) {
            self.axioms_used.insert(info.name);
        }
        let is_quot = matches!(info.kind, DeclKind::Quot(_));
        let name = info.name;
        if (name as usize) >= self.const_idx.len() {
            self.const_idx
                .resize((name as usize + 1).next_power_of_two(), u32::MAX);
        }
        self.const_idx[name as usize] = idx;
        self.const_vec.push(info);
        let wk = self.wk;
        if is_quot
            || [
                wk.string_of_list,
                wk.string_mk,
                wk.list_cons,
                wk.list_nil,
                wk.char_ty,
                wk.char_of_nat,
            ]
            .contains(&name)
        {
            self.tc_saved.0 = None;
        }
        if name == wk.nat_succ || name == wk.nat {
            let prev = self.nat_verified;
            self.refresh_nat_verified();
            if self.nat_verified != prev {
                self.tc_saved.0 = None;
            }
        }
        if name == wk.bool_true || name == wk.bool_ty {
            let prev = self.bool_verified;
            self.refresh_bool_verified();
            if self.bool_verified != prev {
                self.tc_saved.0 = None;
            }
        }
        Ok(())
    }
}

use crate::check::state::SavedTcState;

use crate::syntax::theory::WellKnownNames;
