// SPDX-License-Identifier: BSD-2-Clause

//! Olean cone implementation.

use crate::io::olean::*;

pub(crate) enum RawNameNode {
    Str(u32, String),
    Num(u32, u64),
}

pub(crate) struct PublicModSummary {
    pub(crate) imports: Vec<(String, PathBuf)>,
    pub(crate) nodes: Vec<RawNameNode>,
    pub(crate) const_locals: Vec<u32>,
}

// A pending export has no public file yet. Index and activate its bytes
// through the same cone as on-disk roots, including importAll companions.
pub(super) enum ConeSource<'a> {
    File(PathBuf),
    Emitted(&'a [u8]),
}

impl ConeSource<'_> {
    fn summary(&self, label: &str) -> Result<PublicModSummary, KernelError> {
        match self {
            Self::File(path) => {
                let bytes = fs::read(path)
                    .map_err(|e| kerr(format!("failed reading `{}`: {e}", path.display())))?;
                public_summary(label, &bytes)
            }
            Self::Emitted(bytes) => public_summary(label, bytes),
        }
    }

    fn bundle(&self) -> Result<Vec<Vec<u8>>, KernelError> {
        match self {
            Self::File(path) => read_olean_bundle(path),
            Self::Emitted(bytes) => Ok(vec![bytes.to_vec()]),
        }
    }
}

pub(super) fn public_summary(label: &str, bytes: &[u8]) -> Result<PublicModSummary, KernelError> {
    let arch = OleanArchive::open_single(bytes).map_err(|e| ser_err(label, e))?;
    let n_imp = arch.imports_len().map_err(|e| ser_err(label, e))?;
    let mut imports = Vec::with_capacity(n_imp);
    for i in 0..n_imp {
        let imp = arch.import_at(i).map_err(|e| ser_err(label, e))?;
        if !imp.runtime_only {
            imports.push(module_rel_path(label, &arch, imp.module_name_ptr)?);
        }
    }
    let n_consts = arch.constants_len().map_err(|e| ser_err(label, e))?;
    let mut key_to_local: FlatMap<u64, u32> = FlatMap::with_capacity(n_consts * 2);
    let mut nodes: Vec<RawNameNode> = Vec::with_capacity(n_consts * 2);
    let mut const_locals: Vec<u32> = Vec::with_capacity(n_consts);
    let mut chain: Vec<(u64, Result<&str, u64>)> = Vec::new();

    for i in 0..n_consts {
        let entry = arch.constant_at(i).map_err(|e| ser_err(label, e))?;
        let mut cur_ptr = entry.name_ptr;
        let mut base_id = 0u32;
        chain.clear();
        loop {
            let key = arch.node_key(cur_ptr).map_err(|e| ser_err(label, e))?;
            if let Some(&lid) = key_to_local.get(&key) {
                base_id = lid;
                break;
            }
            match arch
                .read_name_step(cur_ptr)
                .map_err(|e| ser_err(label, e))?
            {
                OleanNameStep::Anon => {
                    key_to_local.insert(key, 0);
                    break;
                }
                OleanNameStep::Str(pre, s) => {
                    chain.push((key, Ok(s)));
                    cur_ptr = pre;
                }
                OleanNameStep::Num(pre, n) => {
                    let v = n
                        .to_u64()
                        .ok_or_else(|| kerr(format!("oversized >64-bit Name.num in `{label}`")))?;
                    chain.push((key, Err(v)));
                    cur_ptr = pre;
                }
            }
            if chain.len() > 4096 {
                return Err(kerr(format!("cyclic Name chain in `{label}`")));
            }
        }
        for &(key, seg) in chain.iter().rev() {
            let node = match seg {
                Ok(s) => RawNameNode::Str(base_id, s.to_owned()),
                Err(v) => RawNameNode::Num(base_id, v),
            };
            nodes.push(node);
            base_id = nodes.len() as u32;
            key_to_local.insert(key, base_id);
        }
        const_locals.push(base_id);
    }
    Ok(PublicModSummary {
        imports,
        nodes,
        const_locals,
    })
}

impl PublicModSummary {
    pub(super) fn providers<'a>(
        &'a self,
        names: &mut NameBank,
    ) -> impl Iterator<Item = NameId> + use<'a> {
        let mut mapped = Vec::with_capacity(self.nodes.len() + 1);
        mapped.push(ANON_NAME);
        for node in &self.nodes {
            let nid = match *node {
                RawNameNode::Str(p, ref s) => intern_name_str(names, mapped[p as usize], s),
                RawNameNode::Num(p, v) => intern_name_num(names, mapped[p as usize], v),
            };
            mapped.push(nid);
        }
        self.const_locals
            .iter()
            .map(move |&loc| mapped[loc as usize])
    }
}

pub(crate) struct ConeGroup {
    pub(crate) members: Vec<NameId>,
    pub(crate) peer_names: Vec<NameId>,
    pub(crate) expr_ptrs: Vec<u64>,
    pub(crate) is_quot: bool,
}

pub(crate) struct ActiveConeModule {
    pub(crate) parts: Vec<Vec<u8>>,
    pub(crate) is_root: bool,
    pub(crate) name_cache: FlatMap<u64, NameId>,
    pub(crate) visited_expr_keys: HashSet<u64>,
    pub(crate) const_to_group: FlatMap<NameId, u32>,
    pub(crate) groups: Vec<ConeGroup>,
    pub(crate) group_expanded: Vec<bool>,
}

pub(crate) struct ConeModuleSlot<'a> {
    source: ConeSource<'a>,
    pub(crate) label: String,
    pub(crate) imports: Vec<usize>,
    pub(crate) public_indexed: bool,
    pub(crate) private_indexed: bool,
    pub(crate) active: Option<ActiveConeModule>,
}

pub(crate) struct ConeBuilder<'a> {
    pub(crate) env: Environment,
    pub(crate) roots: Vec<PathBuf>,
    pub(crate) slots: Vec<ConeModuleSlot<'a>>,
    pub(crate) path_to_mid: HashMap<PathBuf, usize>,
    pub(crate) name_to_mid: HashMap<String, usize>,
    pub(crate) first_provider: FlatMap<NameId, u32>,
    pub(crate) extra_providers: HashMap<NameId, Vec<u32>>,
    pub(crate) ancestors_cache: HashMap<usize, HashSet<usize>>,
}

impl<'a> ConeBuilder<'a> {
    pub(super) fn register_slot(&mut self, source: ConeSource<'a>, label: String) -> usize {
        let mid = self.slots.len();
        if let ConeSource::File(path) = &source {
            if let Some(&existing) = self
                .path_to_mid
                .get(path)
                .or_else(|| self.name_to_mid.get(&label))
            {
                return existing;
            }
            self.path_to_mid.insert(path.clone(), mid);
        }
        self.name_to_mid.insert(label.clone(), mid);
        self.slots.push(ConeModuleSlot {
            source,
            label,
            imports: Vec::new(),
            public_indexed: false,
            private_indexed: false,
            active: None,
        });
        mid
    }

    pub(crate) fn resolve_import_slot(
        &mut self,
        req_by: &str,
        imp_name: String,
        rel_path: &Path,
    ) -> Result<usize, KernelError> {
        if let Some(&mid) = self.name_to_mid.get(&imp_name) {
            return Ok(mid);
        }
        let Some(found) = self
            .roots
            .iter()
            .map(|r| r.join(rel_path))
            .find(|cand| cand.is_file())
        else {
            return Err(kerr(format!(
                "cannot locate imported module `{imp_name}` (`{}`) required by `{req_by}`; pass --olean-root <DIR> or set LEAN_PATH",
                rel_path.display()
            )));
        };
        let canon = fs::canonicalize(&found).unwrap_or(found);
        Ok(self.register_slot(ConeSource::File(canon), imp_name))
    }
    pub(crate) fn record_provider(&mut self, nid: NameId, mid: u32) {
        if let Some(&first) = self.first_provider.get(&nid) {
            if first != mid {
                let list = self.extra_providers.entry(nid).or_default();
                if !list.contains(&mid) {
                    list.push(mid);
                }
            }
        } else {
            self.first_provider.insert(nid, mid);
        }
    }

    pub(crate) fn ensure_public_indexed(
        &mut self,
        seeds: Vec<usize>,
        workers: usize,
        rt: &ThreadPool,
    ) -> Result<(), KernelError> {
        let mut wave: Vec<usize> = Vec::new();
        for mid in seeds {
            if !self.slots[mid].public_indexed {
                self.slots[mid].public_indexed = true;
                wave.push(mid);
            }
        }
        while !wave.is_empty() {
            let tasks: Vec<_> = wave
                .iter()
                .map(|&m| (m, &self.slots[m].label, &self.slots[m].source))
                .collect();
            let mut results: Vec<(usize, PublicModSummary)> = Vec::with_capacity(tasks.len());
            if workers <= 1 || tasks.len() < 4 {
                for (m, label, source) in &tasks {
                    results.push((*m, source.summary(label)?));
                }
            } else {
                let out_mu: Mutex<Vec<(usize, PublicModSummary)>> =
                    Mutex::new(Vec::with_capacity(tasks.len()));
                let err_mu: Mutex<Option<KernelError>> = Mutex::new(None);
                let chunk_sz = (tasks.len() / (workers * 4)).clamp(1, 32);
                let chunks: Vec<_> = tasks.chunks(chunk_sz).collect();
                let _ = rt.install(|| {
                    chunks.par_iter().try_for_each(|chunk| {
                        let mut local = Vec::with_capacity(chunk.len());
                        for (m, label, source) in *chunk {
                            match source.summary(label) {
                                Ok(sum) => local.push((*m, sum)),
                                Err(ke) => {
                                    let mut g = err_mu.lock().expect("err");
                                    if g.is_none() {
                                        *g = Some(ke);
                                    }
                                    return Err(());
                                }
                            }
                        }
                        out_mu.lock().expect("out").extend(local);
                        Ok::<(), ()>(())
                    })
                });
                if let Some(ke) = err_mu.into_inner().expect("err") {
                    return Err(ke);
                }
                results = out_mu.into_inner().expect("out");
                tessera_order::sort_by_key(&mut results, |(m, _)| *m);
            }

            let mut next_wave = Vec::new();
            for (mid, sum) in results {
                for name in sum.providers(&mut self.env.names) {
                    self.record_provider(name, mid as u32);
                }
                let req_by = self.slots[mid].label.clone();
                for (imp_name, rel_path) in sum.imports {
                    let imp_mid = self.resolve_import_slot(&req_by, imp_name, &rel_path)?;
                    if !self.slots[mid].imports.contains(&imp_mid) {
                        self.slots[mid].imports.push(imp_mid);
                    }
                    if !self.slots[imp_mid].public_indexed {
                        self.slots[imp_mid].public_indexed = true;
                        next_wave.push(imp_mid);
                    }
                }
            }
            wave = next_wave;
        }
        Ok(())
    }

    pub(crate) fn index_private_bundle(
        &mut self,
        mid: usize,
        parts: &[Vec<u8>],
    ) -> Result<(), KernelError> {
        if self.slots[mid].private_indexed {
            return Ok(());
        }
        self.slots[mid].private_indexed = true;
        let label = self.slots[mid].label.clone();
        let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
        let n_consts = arch.constants_len().map_err(|e| ser_err(&label, e))?;
        let mut ncache = FlatMap::with_capacity(n_consts * 2);
        let mut names_out = Vec::with_capacity(n_consts);
        for i in 0..n_consts {
            let entry = arch.constant_at(i).map_err(|e| ser_err(&label, e))?;
            let cn = intern_name_mut(
                &label,
                &arch,
                &mut self.env.names,
                &mut ncache,
                entry.name_ptr,
            )?;
            names_out.push(cn);
        }
        for cn in names_out {
            self.record_provider(cn, mid as u32);
        }
        Ok(())
    }

    pub(crate) fn activate_module(
        &mut self,
        mid: usize,
        is_root: bool,
        workers: usize,
        rt: &ThreadPool,
    ) -> Result<(), KernelError> {
        if let Some(ref mut act) = self.slots[mid].active {
            if is_root {
                act.is_root = true;
            }
            return Ok(());
        }
        let label = self.slots[mid].label.clone();
        let parts = self.slots[mid].source.bundle()?;
        let raw_imports: Vec<(String, PathBuf, bool)> = {
            let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
            let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
            let n_imp = arch.imports_len().map_err(|e| ser_err(&label, e))?;
            let mut list = Vec::with_capacity(n_imp);
            for i in 0..n_imp {
                let imp = arch.import_at(i).map_err(|e| ser_err(&label, e))?;
                if !imp.runtime_only {
                    let (imn, rel) = module_rel_path(&label, &arch, imp.module_name_ptr)?;
                    list.push((imn, rel, imp.import_all));
                }
            }
            list
        };

        let mut new_public = Vec::new();
        let mut import_alls = Vec::new();
        let mut imports_changed = false;
        for (imn, rel, imp_all) in raw_imports {
            let imp_mid = self.resolve_import_slot(&label, imn, &rel)?;
            if !self.slots[mid].imports.contains(&imp_mid) {
                self.slots[mid].imports.push(imp_mid);
                imports_changed = true;
            }
            if !self.slots[imp_mid].public_indexed {
                new_public.push(imp_mid);
            }
            if imp_all {
                import_alls.push(imp_mid);
            }
        }
        if imports_changed {
            self.ancestors_cache.remove(&mid);
        }
        if !new_public.is_empty() {
            self.ensure_public_indexed(new_public, workers, rt)?;
        }
        for ia_mid in import_alls {
            if !self.slots[ia_mid].private_indexed {
                let p = self.slots[ia_mid].source.bundle()?;
                self.index_private_bundle(ia_mid, &p)?;
            }
        }

        let (name_cache, const_to_group, groups, provider_names) = {
            let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
            let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
            let n_consts = arch.constants_len().map_err(|e| ser_err(&label, e))?;
            let mut ncache = FlatMap::with_capacity(n_consts * 2);
            let mut ind_leader: FlatMap<NameId, u32> = FlatMap::new();
            let mut c2g: FlatMap<NameId, u32> = FlatMap::with_capacity(n_consts);
            let mut groups: Vec<ConeGroup> = Vec::with_capacity(n_consts);
            let mut raw_entries = Vec::with_capacity(n_consts);
            let mut pnames = Vec::with_capacity(n_consts);

            let read_nlist = |lp: u64,
                              names: &mut NameBank,
                              nc: &mut FlatMap<u64, NameId>|
             -> Result<Vec<NameId>, KernelError> {
                let mut ptrs = Vec::new();
                arch.for_each_list(lp, |np| {
                    ptrs.push(np);
                    Ok(())
                })
                .map_err(|e| ser_err(&label, e))?;
                ptrs.into_iter()
                    .map(|np| intern_name_mut(&label, &arch, names, nc, np))
                    .collect()
            };

            for i in 0..n_consts {
                let entry = arch.constant_at(i).map_err(|e| ser_err(&label, e))?;
                let cname = intern_name_mut(
                    &label,
                    &arch,
                    &mut self.env.names,
                    &mut ncache,
                    entry.name_ptr,
                )?;
                pnames.push(cname);
                if let OleanConstKind::Inductive { all_list_ptr, .. } = entry.kind {
                    let all = read_nlist(all_list_ptr, &mut self.env.names, &mut ncache)?;
                    if all.is_empty() {
                        return Err(KernelError::new(
                            Some(format_name(&self.env.names, cname)),
                            "empty `all` list on .olean inductive",
                        ));
                    }
                    let leader = all[0];
                    let gid = if let Some(&ex) = ind_leader.get(&leader) {
                        ex
                    } else {
                        let id = groups.len() as u32;
                        for &m in &all {
                            ind_leader.insert(m, id);
                            c2g.insert(m, id);
                        }
                        groups.push(ConeGroup {
                            members: Vec::new(),
                            peer_names: Vec::new(),
                            expr_ptrs: Vec::new(),
                            is_quot: false,
                        });
                        id
                    };
                    groups[gid as usize].members.push(cname);
                    groups[gid as usize].expr_ptrs.push(entry.type_ptr);
                }
                raw_entries.push((cname, entry));
            }

            for (cname, entry) in raw_entries {
                match entry.kind {
                    OleanConstKind::Inductive { .. } => {}
                    OleanConstKind::Constructor {
                        induct_name_ptr, ..
                    } => {
                        let ind_name = intern_name_mut(
                            &label,
                            &arch,
                            &mut self.env.names,
                            &mut ncache,
                            induct_name_ptr,
                        )?;
                        let Some(&gid) = ind_leader.get(&ind_name) else {
                            return Err(KernelError::new(
                                Some(format_name(&self.env.names, cname)),
                                "orphan constructor in .olean module",
                            ));
                        };
                        c2g.insert(cname, gid);
                        groups[gid as usize].members.push(cname);
                        groups[gid as usize].expr_ptrs.push(entry.type_ptr);
                    }
                    OleanConstKind::Recursor {
                        all_list_ptr,
                        rules_list_ptr,
                        ..
                    } => {
                        let all = read_nlist(all_list_ptr, &mut self.env.names, &mut ncache)?;
                        let Some(&gid) = all.first().and_then(|l| ind_leader.get(l)) else {
                            return Err(KernelError::new(
                                Some(format_name(&self.env.names, cname)),
                                "orphan recursor in .olean module",
                            ));
                        };
                        c2g.insert(cname, gid);
                        groups[gid as usize].members.push(cname);
                        groups[gid as usize].expr_ptrs.push(entry.type_ptr);
                        let mut rps = Vec::new();
                        arch.for_each_list(rules_list_ptr, |rp| {
                            rps.push(rp);
                            Ok(())
                        })
                        .map_err(|e| ser_err(&label, e))?;
                        for rp in rps {
                            let rr = arch.read_rec_rule(rp).map_err(|e| ser_err(&label, e))?;
                            groups[gid as usize].expr_ptrs.push(rr.rhs_expr_ptr);
                        }
                    }
                    OleanConstKind::Axiom { .. } => {
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: Vec::new(),
                            expr_ptrs: vec![entry.type_ptr],
                            is_quot: false,
                        });
                    }
                    OleanConstKind::Quot { .. } => {
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: Vec::new(),
                            expr_ptrs: vec![entry.type_ptr],
                            is_quot: true,
                        });
                    }
                    OleanConstKind::Theorem { value_ptr, .. } => {
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: Vec::new(),
                            expr_ptrs: vec![entry.type_ptr, value_ptr],
                            is_quot: false,
                        });
                    }
                    OleanConstKind::Opaque {
                        value_ptr,
                        is_unsafe: uflag,
                        all_list_ptr,
                    } => {
                        let peers = if uflag {
                            read_nlist(all_list_ptr, &mut self.env.names, &mut ncache)?
                        } else {
                            Vec::new()
                        };
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: peers,
                            expr_ptrs: vec![entry.type_ptr, value_ptr],
                            is_quot: false,
                        });
                    }
                    OleanConstKind::Def {
                        value_ptr,
                        safety,
                        all_list_ptr,
                        ..
                    } => {
                        let peers = if safety != OleanSafety::Safe {
                            read_nlist(all_list_ptr, &mut self.env.names, &mut ncache)?
                        } else {
                            Vec::new()
                        };
                        let gid = groups.len() as u32;
                        c2g.insert(cname, gid);
                        groups.push(ConeGroup {
                            members: vec![cname],
                            peer_names: peers,
                            expr_ptrs: vec![entry.type_ptr, value_ptr],
                            is_quot: false,
                        });
                    }
                }
            }
            (ncache, c2g, groups, pnames)
        };

        self.slots[mid].private_indexed = true;
        for cn in provider_names {
            self.record_provider(cn, mid as u32);
        }
        let ng = groups.len();
        self.slots[mid].active = Some(ActiveConeModule {
            parts,
            is_root,
            name_cache,
            visited_expr_keys: HashSet::new(),
            const_to_group,
            groups,
            group_expanded: vec![false; ng],
        });
        Ok(())
    }

    pub(crate) fn ancestors_of(&mut self, start_mid: usize) -> &HashSet<usize> {
        if !self.ancestors_cache.contains_key(&start_mid) {
            let mut vis = HashSet::new();
            let mut q = VecDeque::new();
            for &imp in &self.slots[start_mid].imports {
                if vis.insert(imp) {
                    q.push_back(imp);
                }
            }
            while let Some(cur) = q.pop_front() {
                for &imp in &self.slots[cur].imports {
                    if vis.insert(imp) {
                        q.push_back(imp);
                    }
                }
            }
            self.ancestors_cache.insert(start_mid, vis);
        }
        self.ancestors_cache.get(&start_mid).expect("cached")
    }

    pub(crate) fn resolve_provider(&mut self, cname: NameId, from_mid: usize) -> Option<usize> {
        if let Some(ref act) = self.slots[from_mid].active
            && act.const_to_group.contains_key(&cname)
        {
            return Some(from_mid);
        }
        let p0 = *self.first_provider.get(&cname)? as usize;
        let Some(extras) = self.extra_providers.get(&cname).cloned() else {
            return Some(p0);
        };
        let anc = self.ancestors_of(from_mid).clone();
        let mut best_active: Option<usize> = None;
        let mut best_any: Option<usize> = None;
        for cand in std::iter::once(p0).chain(extras.into_iter().map(|x| x as usize)) {
            if anc.contains(&cand) {
                if self.slots[cand].active.is_some() && best_active.is_none_or(|b| cand < b) {
                    best_active = Some(cand);
                }
                if best_any.is_none_or(|b| cand < b) {
                    best_any = Some(cand);
                }
            }
        }
        Some(best_active.or(best_any).unwrap_or(p0))
    }

    pub(crate) fn request_const(
        &mut self,
        cname: NameId,
        from_mid: usize,
        worklist: &mut VecDeque<(usize, u32)>,
        workers: usize,
        rt: &ThreadPool,
    ) -> Result<(), KernelError> {
        let Some(target_mid) = self.resolve_provider(cname, from_mid) else {
            return Ok(());
        };
        self.activate_module(target_mid, false, workers, rt)?;
        let act = self.slots[target_mid].active.as_mut().expect("activated");
        if let Some(&gid) = act.const_to_group.get(&cname)
            && !act.group_expanded[gid as usize]
        {
            act.group_expanded[gid as usize] = true;
            worklist.push_back((target_mid, gid));
        }
        Ok(())
    }
}
