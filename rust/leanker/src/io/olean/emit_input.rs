// SPDX-License-Identifier: BSD-2-Clause

//! Retain the exact bodies admitted by the existing importers, only on the export path.

use super::{
    CheckedModule, DeferredValue, ModBackend, ModuleDecodeCaches, bundle_parts, dfs_load_module,
    discover_olean_roots, import_relative_path, kerr, module_rel_path, normalize_base_olean,
    ser_err, validate_olean_path, verify_loaded_modules, verify_modules,
};
use crate::io::import::{CheckOptions, DeferredTask, ImporterSession, export_records};
use crate::syntax::theory::{DeclKind, WfCache};
use crate::{Environment, KernelError};
use flexser::{CompactedRegionSet, OleanArchive};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::time::Instant;

// Bind the emitted import list to the environment it actually supplied.
pub(super) fn verified_base(
    imports: &[String],
    roots: &[PathBuf],
    opts: &CheckOptions,
) -> Result<CheckedModule, KernelError> {
    let mut direct = HashSet::new();
    let mut visited = HashSet::new();
    let mut names = HashSet::new();
    let mut modules = Vec::new();
    for name in imports {
        if !direct.insert(name) {
            return Err(kerr(format!("unsupported_format: duplicate import {name}")));
        }
        let rel = import_relative_path(name)?;
        let path = roots
            .iter()
            .map(|root| root.join(&rel))
            .find(|p| p.is_file())
            .ok_or_else(|| {
                kerr(format!(
                    "missing_import: cannot locate imported module {name}"
                ))
            })?;
        dfs_load_module(
            &path,
            Some(name.clone()),
            roots,
            &mut HashSet::new(),
            &mut visited,
            &mut names,
            &mut modules,
        )?;
    }
    let verified = verify_loaded_modules(&modules, opts, None)?;
    CheckedModule::from_checked(
        verified.env,
        None,
        imports.to_vec(),
        HashMap::new(),
        input_paths(visited)?,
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
    let (imports, inputs) = if let Some(base) = base {
        let (env, imports, inputs) = base.into_base();
        reader.env = env;
        // WF summaries are indexed by expression ID and belong to one environment.
        reader.wf_cache = WfCache::new();
        reader.env.sync_wf_cache(&mut reader.wf_cache);
        reader.dep_rec.expr_start = reader.env.exprs.len() as u32;
        (imports, inputs)
    } else {
        (Vec::new(), HashSet::new())
    };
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
    CheckedModule::from_checked(reader.env, Some(start_order), imports, bodies, inputs)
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
        let roots = discover_olean_roots(&[path.to_path_buf()], roots);
        let base_opts = CheckOptions {
            required_constants: Vec::new(),
            ..opts.clone()
        };
        Some(verified_base(imports, &roots, &base_opts)?)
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
    let roots = discover_olean_roots(std::slice::from_ref(&path), roots);
    let mut modules = Vec::new();
    let mut visited = HashSet::new();
    dfs_load_module(
        &path,
        None,
        &roots,
        &mut HashSet::new(),
        &mut visited,
        &mut HashSet::new(),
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
    let mut declared_imports = Vec::new();
    for i in 0..root.imports_len().map_err(|e| ser_err(label, e))? {
        let import = root.import_at(i).map_err(|e| ser_err(label, e))?;
        if import.runtime_only || import.import_all {
            return Err(kerr(
                "unsupported_format: non-default import flags cannot be exported",
            ));
        }
        declared_imports.push(module_rel_path(label, &root, import.module_name_ptr)?.0);
    }
    if imports.is_some_and(|names| names != declared_imports) {
        return Err(kerr(
            "unsupported_format: cannot change the imports of a binary input",
        ));
    }

    let (verified, start_order, deferred) = verify_modules(Environment::new(), &modules, opts)?;
    let mut env = verified.env;
    let mut bodies = HashMap::new();
    let mut caches = ModuleDecodeCaches::default();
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
    CheckedModule::from_checked(
        env,
        Some(start_order),
        declared_imports,
        bodies,
        input_paths(visited)?,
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
