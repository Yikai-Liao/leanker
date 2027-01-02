// SPDX-License-Identifier: BSD-2-Clause

//! Retain the exact bodies admitted by the existing importers, only on the export path.

use super::{
    CheckedModule, DeferredValue, LoadedModule, ModBackend, ModuleDecodeCaches, bundle_companions,
    bundle_parts, dfs_load_module, discover_olean_roots, discover_olean_roots_at,
    import_candidates, import_relative_path, infer_module_name_from_roots, kerr,
    normalize_base_olean, public_providers, ser_err, validate_olean_path, verify_modules,
};
use crate::io::import::{CheckOptions, DeferredTask, ImporterSession, export_records};
use crate::syntax::theory::{DeclKind, WfCache};
use crate::syntax::{format_name, intern_dotted_name, lookup_policy_name};
use crate::{Environment, KernelError, NameId};
use flexser::{CompactedRegionSet, OleanArchive};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

// Source ancestors help locate inputs but must not outrank the output's
// ancestors when simulating replay with the caller's search path.
#[derive(Default)]
pub(super) struct ImportRoots {
    pub(super) extra: Vec<PathBuf>,
    pub(super) resolved: Vec<PathBuf>,
}

impl ImportRoots {
    pub(super) fn new(sources: &[PathBuf], extra: &[PathBuf]) -> Self {
        Self {
            extra: extra.to_vec(),
            resolved: discover_olean_roots(sources, extra),
        }
    }
}

#[derive(Default)]
pub(super) struct Imports {
    pub(super) direct: Vec<NameId>,
    providers: HashMap<String, PathBuf>,
    pub(super) roots: ImportRoots,
    pub(super) replay: CheckOptions,
    pub(super) inputs: HashSet<PathBuf>,
    pub(super) public: HashSet<NameId>,
}

impl Imports {
    fn new(
        env: &mut Environment,
        direct: Vec<NameId>,
        modules: &[LoadedModule],
        providers: HashMap<String, PathBuf>,
        paths: HashSet<PathBuf>,
        roots: ImportRoots,
        opts: &CheckOptions,
    ) -> Result<Self, KernelError> {
        let labels = direct.iter().map(|&n| format_name(&env.names, n)).collect();
        let public = public_providers(env, modules, &providers, labels)?;
        Ok(Self {
            direct,
            providers,
            roots,
            replay: replay_options(opts),
            inputs: input_paths(paths)?,
            public,
        })
    }

    // Check the first provider replay will see, including the not-yet-written output.
    pub(super) fn destination_roots(&self, dest: &Path) -> Result<Vec<PathBuf>, KernelError> {
        if self.providers.is_empty() {
            return Ok(Vec::new());
        }
        let roots = discover_olean_roots_at([dest.to_path_buf()], &self.roots.extra);
        let output_label = infer_module_name_from_roots(dest, &roots);
        let [server, private] = bundle_companions(dest);
        let output = [dest, &server, &private];
        let mut probe = DirAliasProbe::new(dest.parent());
        for (name, checked) in &self.providers {
            let shadow = || {
                kerr(format!(
                    "unsupported_format: output would shadow imported module {name}"
                ))
            };
            // Replay registers the output's label before searching the filesystem.
            if output_label.as_ref() == Some(name) {
                return Err(shadow());
            }
            let rel = import_relative_path(name)?;
            let mut resolved = None;
            for candidate in import_candidates(&roots, &rel) {
                if same_entry(&mut probe, &candidate, dest)? {
                    return Err(shadow());
                }
                check_import_link(&mut probe, &candidate, &output)?;
                if candidate.is_file() {
                    resolved = Some(fs::canonicalize(&candidate).map_err(|e| {
                        kerr(format!("missing_import: {}: {e}", candidate.display()))
                    })?);
                    break;
                }
            }
            let actual = resolved.ok_or_else(|| {
                kerr(format!(
                    "missing_import: cannot locate imported module {name} from output {}",
                    dest.display()
                ))
            })?;
            if actual == dest {
                return Err(shadow());
            }
            if &actual != checked {
                return Err(kerr(format!(
                    "unsupported_format: import provider mismatch for {name}: checked {}, but output resolves to {}",
                    checked.display(),
                    actual.display()
                )));
            }
            // bundle_parts omits a dangling server and any private part behind
            // it. Publication must not change which parts the reader opens.
            for part in bundle_companions(&normalize_base_olean(checked)) {
                check_import_link(&mut probe, &part, &output)?;
            }
        }
        Ok(roots)
    }
}

// Ask the destination directory's actual filesystem whether two distinct
// filenames map to the same entry (covering APFS NFC/NFD normalization,
// HFS+, NTFS case/short names, and case-folded mounts without hand-rolled tables).
struct DirAliasProbe {
    parent: Option<PathBuf>,
    dir: Option<PathBuf>,
}

impl DirAliasProbe {
    fn new(parent: Option<&Path>) -> Self {
        Self {
            parent: parent.map(Path::to_path_buf),
            dir: None,
        }
    }

    fn ensure_dir(&mut self) -> Result<&Path, KernelError> {
        if self.dir.is_none() {
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let parent = self
                .parent
                .as_deref()
                .ok_or_else(|| kerr("engine_internal: missing output directory for alias probe"))?;
            let pid = std::process::id();
            let mut created = None;
            for _ in 0..1024 {
                let seq = NEXT.fetch_add(1, Ordering::Relaxed);
                let cand = parent.join(format!(".leanker-probe-{pid}-{seq}"));
                match fs::create_dir(&cand) {
                    Ok(()) => {
                        created = Some(cand);
                        break;
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        return Err(kerr(format!(
                            "engine_internal: creating alias probe directory: {e}"
                        )));
                    }
                }
            }
            self.dir = Some(created.ok_or_else(|| {
                kerr("engine_internal: unable to allocate alias probe directory")
            })?);
        }
        Ok(self.dir.as_deref().expect("probe dir initialized"))
    }

    fn aliases(
        &mut self,
        target_name: &std::ffi::OsStr,
        cand_name: &std::ffi::OsStr,
    ) -> Result<bool, KernelError> {
        let dir = self.ensure_dir()?;
        let target_path = dir.join(target_name);
        let cand_path = dir.join(cand_name);
        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&target_path)
            .map_err(|e| kerr(format!("engine_internal: creating alias probe file: {e}")))?;
        let res = match fs::symlink_metadata(&cand_path) {
            Ok(_) => Ok(true),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(kerr(format!(
                "engine_internal: probing filename alias: {e}"
            ))),
        };
        let _ = fs::remove_file(&target_path);
        res
    }
}

impl Drop for DirAliasProbe {
    fn drop(&mut self) {
        if let Some(dir) = self.dir.take() {
            let _ = fs::remove_dir_all(dir);
        }
    }
}

fn same_name_ci(a: &std::ffi::OsStr, b: &std::ffi::OsStr) -> bool {
    a == b
        || a.to_str()
            .zip(b.to_str())
            .is_some_and(|(a, b)| a.to_lowercase() == b.to_lowercase())
}

// Match canon against an ancestor of dest by path prefix or, on Unix,
// by directory identity (dev, ino) so Linux bind mounts and firmlinks align.
fn strip_same_dir<'a>(dest: &'a Path, canon: &Path) -> Option<Vec<&'a std::ffi::OsStr>> {
    if let Ok(rel) = dest.strip_prefix(canon) {
        return Some(rel.components().map(|c| c.as_os_str()).collect());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let target = fs::metadata(canon).ok()?;
        let (dev, ino) = (target.dev(), target.ino());
        let mut tail = Vec::new();
        let mut cur = dest;
        while let Some(name) = cur.file_name() {
            tail.push(name);
            let Some(parent) = cur.parent() else {
                break;
            };
            if fs::metadata(parent).is_ok_and(|meta| meta.dev() == dev && meta.ino() == ino) {
                tail.reverse();
                return Some(tail);
            }
            cur = parent;
        }
    }
    None
}

// The destination has a canonical parent, but the file may not exist yet.
// Combine portable case-insensitive matching with an OS-exact directory probe
// so case-only, Unicode-normalization, and bind-mount aliases reject before write.
fn same_entry(
    probe: &mut DirAliasProbe,
    candidate: &Path,
    dest: &Path,
) -> Result<bool, KernelError> {
    let Some(file_name) = candidate.file_name() else {
        return Ok(false);
    };
    let mut tail = vec![file_name];
    let mut cur = candidate.parent();
    while let Some(dir) = cur {
        if let Ok(canon) = fs::canonicalize(dir) {
            let Some(dest_parts) = strip_same_dir(dest, &canon) else {
                return Ok(false);
            };
            if dest_parts.len() != tail.len() {
                return Ok(false);
            }
            if dest_parts
                .iter()
                .zip(tail.iter().rev())
                .all(|(a, b)| same_name_ci(a, b))
            {
                return Ok(true);
            }
            if dest_parts.len() == 1 {
                return probe.aliases(dest_parts[0], tail[0]);
            }
            return Ok(false);
        }
        let Some(name) = dir.file_name() else {
            return Ok(false);
        };
        tail.push(name);
        cur = dir.parent();
    }
    Ok(false)
}

// Follow the final symlinks one at a time: canonicalize cannot resolve a
// missing target and would skip an existing link about to be replaced.
fn check_import_link(
    probe: &mut DirAliasProbe,
    path: &Path,
    output: &[&Path],
) -> Result<(), KernelError> {
    let inspect = |e| {
        kerr(format!(
            "engine_internal: inspecting {}: {e}",
            path.display()
        ))
    };
    let mut current = path.to_path_buf();
    for _ in 0..64 {
        match fs::symlink_metadata(&current) {
            Ok(meta) if meta.is_symlink() => {}
            Ok(_) => return Ok(()),
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                ) =>
            {
                return Ok(());
            }
            Err(e) => return Err(inspect(e)),
        }
        let link = fs::read_link(&current).map_err(inspect)?;
        current = current.with_file_name(link);
        for target in output {
            if same_entry(probe, &current, target)? {
                return Err(kerr(format!(
                    "unsupported_format: unresolved import link {} points into output bundle {}",
                    path.display(),
                    target.display()
                )));
            }
        }
    }
    Err(kerr(format!(
        "unsupported_format: too many import links at {}",
        path.display()
    )))
}

fn replay_options(opts: &CheckOptions) -> CheckOptions {
    CheckOptions {
        jobs: opts.jobs,
        allowed_axioms: opts.allowed_axioms.clone(),
        required_constants: opts.required_constants.clone(),
        ..Default::default()
    }
}

// Bind the emitted import list to the environment it actually supplied.
pub(super) fn verified_base(
    imports: &[String],
    roots: ImportRoots,
    opts: &CheckOptions,
) -> Result<CheckedModule, KernelError> {
    let mut direct = HashSet::new();
    let mut visited = HashSet::new();
    let mut providers = HashMap::new();
    let mut modules = Vec::new();
    for name in imports {
        if !direct.insert(name) {
            return Err(kerr(format!("unsupported_format: duplicate import {name}")));
        }
        let rel = import_relative_path(name)?;
        let path = import_candidates(&roots.resolved, &rel)
            .find(|p| p.is_file())
            .ok_or_else(|| {
                kerr(format!(
                    "missing_import: cannot locate imported module {name}"
                ))
            })?;
        dfs_load_module(
            &path,
            Some(name.clone()),
            &roots.resolved,
            &mut HashSet::new(),
            &mut visited,
            &mut providers,
            &mut modules,
        )?;
    }
    let mut caches = ModuleDecodeCaches::for_export();
    let (mut verified, _, _) =
        verify_modules(Environment::new(), &modules, opts, Some(&mut caches))?;
    let direct = imports
        .iter()
        .map(|s| intern_dotted_name(&mut verified.env.names, s))
        .collect();
    let imports = Imports::new(
        &mut verified.env,
        direct,
        &modules,
        providers,
        visited,
        roots,
        opts,
    )?;
    CheckedModule::from_checked(
        verified.env,
        None,
        imports,
        HashMap::new(),
        caches.binders.unwrap(),
    )
}

fn input_paths(paths: HashSet<PathBuf>) -> Result<HashSet<PathBuf>, KernelError> {
    paths
        .iter()
        .flat_map(|p| bundle_parts(p))
        .map(|part| {
            fs::canonicalize(&part)
                .map_err(|e| kerr(format!("missing_import: {}: {e}", part.display())))
        })
        .collect()
}

pub(super) fn ndjson(
    bytes: &[u8],
    opts: &CheckOptions,
    base: Option<CheckedModule>,
    syntax: Option<&Environment>,
) -> Result<CheckedModule, KernelError> {
    let records = export_records(bytes)?;
    check_mutual_lists(records)?;
    let est = (records.len() / 56).clamp(64, 64_000_000);
    let mut reader = ImporterSession::start(syntax.filter(|_| base.is_none()), est, est * 2);
    let mut imports = if let Some(base) = base {
        let (env, imports, binders) = base.into_base();
        reader.binders = Some(binders);
        reader.env = env;
        // WF summaries are indexed by expression ID and belong to one environment.
        reader.wf_cache = WfCache::new();
        reader.env.sync_wf_cache(&mut reader.wf_cache);
        reader.dep_rec.expr_start = reader.env.exprs.len() as u32;
        imports
    } else {
        reader.binders = Some(Default::default());
        Imports::default()
    };
    imports.replay = replay_options(opts);
    let start_order = reader.env.len() as u32;
    let t_total = Instant::now();
    let mut deferred = Vec::new();
    let (io_ns, parse_ns) = reader.ingest_stream(
        Cursor::new(records),
        records.len() as u64,
        opts,
        &mut deferred,
    )?;
    // Do not use prepare_and_clear: a required constant must not prune unchecked bodies.
    let opts = CheckOptions {
        exit_after_check: false,
        ..opts.clone()
    };
    reader.clear_tables();
    reader.finish_checks_timed(&deferred, &opts, io_ns, parse_ns, t_total)?;
    reader.env.ensure_expr_intern_ready();
    let bodies = deferred
        .into_iter()
        .filter_map(|d| match d.task {
            DeferredTask::Body { value, .. }
                if !reader.env.get(d.name).is_some_and(|decl| {
                    matches!(decl.kind, DeclKind::Def { value: Some(_), .. })
                }) =>
            {
                Some((d.name, value))
            }
            _ => None,
        })
        .collect();
    CheckedModule::from_checked(
        reader.env,
        Some(start_order),
        imports,
        bodies,
        reader.binders.unwrap(),
    )
}

// The streaming importer discards declaration groups once WF checks finish.
// Reject groups we cannot reproduce rather than rewriting them as singletons.
fn check_mutual_lists(records: &[u8]) -> Result<(), KernelError> {
    let mut unsupported = false;
    flexser::for_each_ndjson_line(records, &mut Vec::new(), |_, line| {
        line.read_object(|tag, value| {
            if !matches!(tag, "def" | "opaque" | "thm") {
                return value.skip_value();
            }
            let mut name = None;
            let mut member = None;
            value.read_object(|key, field| {
                match key {
                    "name" => name = Some(field.read_u64()?),
                    "all" => field.read_array(|item| {
                        unsupported |= member.replace(item.read_u64()?).is_some();
                        Ok(())
                    })?,
                    _ => field.skip_value()?,
                }
                Ok(())
            })?;
            unsupported |= member.is_some() && member != name;
            Ok(())
        })
    })
    .map_err(|e| kerr(format!("unsupported_format: malformed NDJSON export: {e}")))?;
    if unsupported {
        return Err(kerr(
            "unsupported_format: mutual declaration list cannot be exported",
        ));
    }
    Ok(())
}

pub(super) fn load(
    path: &Path,
    roots: &[PathBuf],
    opts: &CheckOptions,
    imports: Option<&[String]>,
    syntax: Option<&Environment>,
) -> Result<CheckedModule, KernelError> {
    let suffix = path.to_string_lossy();
    if [".olean", ".olean.private", ".olean.server"]
        .iter()
        .any(|ext| suffix.ends_with(ext))
    {
        return binary(path, roots, opts, imports);
    }
    let bytes =
        fs::read(path).map_err(|e| kerr(format!("missing_import: {}: {e}", path.display())))?;
    let imports = imports.unwrap_or_default();
    let base = if imports.is_empty() {
        None
    } else {
        let roots = ImportRoots::new(&[path.to_path_buf()], roots);
        let base_opts = CheckOptions {
            required_constants: Vec::new(),
            ..opts.clone()
        };
        Some(verified_base(imports, roots, &base_opts)?)
    };
    let mut module = ndjson(&bytes, opts, base, syntax)?;
    module.record_source(path)?;
    Ok(module)
}

fn binary(
    path: &Path,
    roots: &[PathBuf],
    opts: &CheckOptions,
    imports: Option<&[String]>,
) -> Result<CheckedModule, KernelError> {
    validate_olean_path(path)?;
    let path = normalize_base_olean(path);
    let roots = ImportRoots::new(std::slice::from_ref(&path), roots);
    let mut modules = Vec::new();
    let mut visited = HashSet::new();
    let mut providers = HashMap::new();
    dfs_load_module(
        &path,
        None,
        &roots.resolved,
        &mut HashSet::new(),
        &mut visited,
        &mut providers,
        &mut modules,
    )?;
    let last = modules
        .last()
        .ok_or_else(|| kerr("unsupported_format: empty module cone"))?;
    let root_idx = modules.len() - 1;
    let label = &last.label;
    let refs: Vec<_> = last.parts.iter().map(Vec::as_slice).collect();
    let root = OleanArchive::open_parts(&refs).map_err(|e| ser_err(label, e))?;
    if !default_import_flags(&root, refs.last().unwrap()).map_err(|e| ser_err(label, e))? {
        return Err(kerr(
            "unsupported_format: non-default import flags cannot be exported",
        ));
    }
    let mut env = Environment::new();
    let mut direct = Vec::new();
    let mut names = stria::FlatMap::new();
    for i in 0..root.imports_len().map_err(|e| ser_err(label, e))? {
        let import = root.import_at(i).map_err(|e| ser_err(label, e))?;
        if import.runtime_only || import.import_all {
            return Err(kerr(
                "unsupported_format: non-default import flags cannot be exported",
            ));
        }
        direct.push(super::intern_name_mut(
            label,
            &root,
            &mut env.names,
            &mut names,
            import.module_name_ptr,
        )?);
    }
    // A dotted string denotes only Name.str components, including decimal text.
    if imports.is_some_and(|names| {
        !names
            .iter()
            .map(|s| lookup_policy_name(&env.names, s))
            .eq(direct.iter().copied().map(Some))
    }) {
        return Err(kerr(
            "unsupported_format: cannot change the imports of a binary input",
        ));
    }
    let mut caches = ModuleDecodeCaches::for_export();
    let (verified, start_order, deferred) = verify_modules(env, &modules, opts, Some(&mut caches))?;
    let mut env = verified.env;
    let mut bodies = HashMap::new();
    let mut decoder = ModBackend {
        label,
        arch: &root,
        env: &mut env,
        caches: &mut caches,
    };
    // Do not select by name from the input inventory: duplicate imported theorems
    // may have been skipped by admission. The deferred tasks identify the checked bytes.
    for d in deferred
        .into_iter()
        .filter(|d| d.mod_idx as usize == root_idx)
    {
        if let DeferredValue::Lazy {
            value_ptr,
            allowed_self,
            ..
        } = d.payload
        {
            if !allowed_self.is_empty() && allowed_self != [d.name] {
                return Err(kerr(
                    "unsupported_format: mutual partial or unsafe declarations",
                ));
            }
            bodies.insert(d.name, decoder.expr(value_ptr)?);
        }
    }
    let imports = Imports::new(
        &mut env,
        direct,
        &modules[..root_idx],
        providers,
        visited,
        roots,
        opts,
    )?;
    CheckedModule::from_checked(
        env,
        Some(start_order),
        imports,
        bodies,
        caches.binders.unwrap(),
    )
}

// flexser exposes importAll but not isExported or isMeta. Inspect all three
// scalars through the validated region set before writing a default Import.
fn default_import_flags(root: &OleanArchive<'_>, part: &[u8]) -> flexser::Result<bool> {
    let regions = root.regions();
    let offset = root.header().root_slot_offset;
    let slot = CompactedRegionSet::ctor_slot;
    let root_ptr = slot(&part[offset..], 0)?;
    let (_, _, fields, _) = regions.read_ctor(regions.resolve_ptr(root_ptr)?)?;
    let (len, entries) = regions.read_array(regions.resolve_ptr(slot(fields, 0)?)?)?;
    for i in 0..len {
        let loc = regions.resolve_ptr(slot(entries, i)?)?;
        let (_, _, _, flags) = regions.read_ctor(loc)?;
        if !flags.starts_with(&[0, 1, 0]) {
            return Ok(false);
        }
    }
    Ok(true)
}
