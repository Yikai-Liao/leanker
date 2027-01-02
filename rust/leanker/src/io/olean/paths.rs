// SPDX-License-Identifier: BSD-2-Clause

//! Olean paths implementation.

use crate::io::olean::*;

fn requested_bundle(path: &Path) -> (PathBuf, usize) {
    let Some(ext) = path.extension() else {
        return (path.to_path_buf(), 1);
    };
    if ext == "server" || ext == "private" {
        let base = path.with_extension("");
        if base.extension().is_some_and(|ext| ext == "olean") {
            return (base, if ext == "server" { 2 } else { 3 });
        }
    }
    (path.to_path_buf(), 1)
}

fn sibling_part(base_olean: &Path, suffix: &str) -> PathBuf {
    let mut os = base_olean.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

pub(super) fn bundle_companions(base: &Path) -> [PathBuf; 2] {
    [
        sibling_part(base, ".server"),
        sibling_part(base, ".private"),
    ]
}

pub(super) fn bundle_parts(path: &Path) -> Vec<PathBuf> {
    let (base, required) = requested_bundle(path);
    let [server, private] = bundle_companions(&base);
    let mut parts = vec![base];
    if required >= 2 || server.is_file() {
        parts.push(server);
        if required >= 3 || private.is_file() {
            parts.push(private);
        }
    }
    parts
}

fn require_parts(path: &Path, parts: &[PathBuf]) -> Result<(), KernelError> {
    for part in std::iter::once(path).chain(parts.iter().map(PathBuf::as_path)) {
        if !part.is_file() {
            return Err(kerr(format!(
                "missing_import: expected file `{}`",
                part.display()
            )));
        }
    }
    Ok(())
}

/// Checks the caller's requested part and its required predecessors before normalization.
pub(crate) fn validate_olean_path(path: &Path) -> Result<(), KernelError> {
    let parts = bundle_parts(path);
    require_parts(path, &parts)?;
    let (base, required) = requested_bundle(path);
    if required > 1 {
        let canonical = fs::canonicalize(&base)
            .map_err(|e| kerr(format!("missing_import: {}: {e}", base.display())))?;
        // Import resolution follows the canonical public file. Do not accept an
        // explicit sibling that normalization would replace with another file.
        for (part, sibling) in parts[1..required].iter().zip(bundle_companions(&canonical)) {
            let requested = fs::canonicalize(part);
            if !sibling.is_file()
                || requested.is_err()
                || requested.ok() != fs::canonicalize(&sibling).ok()
            {
                return Err(kerr(format!(
                    "missing_import: `{}` is not a companion of `{}`",
                    part.display(),
                    canonical.display()
                )));
            }
        }
    }
    Ok(())
}

pub(crate) fn normalize_base_olean(path: &Path) -> PathBuf {
    requested_bundle(path).0
}

pub(crate) fn read_olean_bundle(path: &Path) -> Result<Vec<Vec<u8>>, KernelError> {
    let parts = bundle_parts(path);
    require_parts(path, &parts)?;
    parts
        .into_iter()
        .map(|part| {
            fs::read(&part).map_err(|e| {
                let kind = if e.kind() == std::io::ErrorKind::NotFound {
                    "missing_import: "
                } else {
                    ""
                };
                kerr(format!("{kind}failed reading `{}`: {e}", part.display()))
            })
        })
        .collect()
}

pub(crate) fn push_unique_dir(roots: &mut Vec<PathBuf>, dir: PathBuf) {
    if dir.is_dir() {
        let canon = fs::canonicalize(&dir).unwrap_or(dir);
        if !roots.contains(&canon) {
            roots.push(canon);
        }
    }
}

pub(crate) fn discover_olean_roots(paths: &[PathBuf], extra_roots: &[PathBuf]) -> Vec<PathBuf> {
    let locations = paths
        .iter()
        .map(|p| fs::canonicalize(p).unwrap_or_else(|_| p.clone()));
    discover_olean_roots_at(locations, extra_roots)
}

// The exporter supplies the final location, not the target of any old symlink.
pub(super) fn discover_olean_roots_at(
    locations: impl IntoIterator<Item = PathBuf>,
    extra_roots: &[PathBuf],
) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    for r in extra_roots {
        push_unique_dir(&mut roots, r.clone());
    }
    if let Some(lp) = std::env::var_os("LEAN_PATH") {
        for r in std::env::split_paths(&lp) {
            push_unique_dir(&mut roots, r);
        }
    }
    for path in locations {
        for (depth, anc) in path.ancestors().skip(1).enumerate() {
            if depth < 6 {
                push_unique_dir(&mut roots, anc.to_path_buf());
            }
            let lake_dir = anc.join(".lake");
            if lake_dir.is_dir() {
                push_unique_dir(&mut roots, lake_dir.join("build/lib/lean"));
                push_unique_dir(&mut roots, lake_dir.join("build/lib"));
                if let Ok(entries) = fs::read_dir(lake_dir.join("packages")) {
                    for ent in entries.flatten() {
                        let pkg = ent.path();
                        push_unique_dir(&mut roots, pkg.join(".lake/build/lib/lean"));
                        push_unique_dir(&mut roots, pkg.join(".lake/build/lib"));
                    }
                }
                if let Ok(tc_raw) = fs::read_to_string(anc.join("lean-toolchain"))
                    && let Some(home) = std::env::var_os("HOME")
                {
                    let san = tc_raw.trim().replace('/', "--").replace(':', "---");
                    push_unique_dir(
                        &mut roots,
                        PathBuf::from(home)
                            .join(".elan/toolchains")
                            .join(san)
                            .join("lib/lean"),
                    );
                }
            }
        }
    }
    if let Some(path_env) = std::env::var_os("PATH") {
        for bin_dir in std::env::split_paths(&path_env) {
            if bin_dir.join("lean").is_file()
                && let Some(prefix) = bin_dir.parent()
            {
                push_unique_dir(&mut roots, prefix.join("lib/lean"));
            }
        }
    }
    roots
}

fn validate_segment(segment: &str) -> Result<(), KernelError> {
    if segment.trim().is_empty()
        || segment.contains(['.', '/', '\\', ':'])
        || segment.chars().any(char::is_control)
    {
        return Err(kerr(format!(
            "unsupported_format: invalid import module segment {segment:?}"
        )));
    }
    Ok(())
}

pub(super) fn import_relative_path(name: &str) -> Result<PathBuf, KernelError> {
    let mut rel = PathBuf::new();
    for (i, segment) in name.split('.').enumerate() {
        if i >= 511 {
            return Err(kerr("unsupported_format: import module name too deep"));
        }
        validate_segment(segment)?;
        rel.push(segment);
    }
    Ok(rel.with_extension("olean"))
}

pub(super) fn import_candidates<'a>(
    roots: &'a [PathBuf],
    relative: &'a Path,
) -> impl Iterator<Item = PathBuf> + 'a {
    roots.iter().map(move |root| root.join(relative))
}

pub(crate) fn module_rel_path(
    label: &str,
    arch: &OleanArchive<'_>,
    mut raw: u64,
) -> Result<(String, PathBuf), KernelError> {
    let mut segs: Vec<String> = Vec::new();
    for _ in 0..512 {
        match arch.read_name_step(raw).map_err(|e| ser_err(label, e))? {
            OleanNameStep::Anon => {
                segs.reverse();
                if segs.is_empty() {
                    return Err(kerr("anonymous import module name"));
                }
                let mod_name = segs.join(".");
                let rel = import_relative_path(&mod_name)?;
                return Ok((mod_name, rel));
            }
            OleanNameStep::Str(pre, s) => {
                validate_segment(s)?;
                segs.push(s.to_owned());
                raw = pre;
            }
            OleanNameStep::Num(pre, n) => {
                let v = n
                    .to_u64()
                    .ok_or_else(|| kerr("oversized module Name.num"))?;
                segs.push(v.to_string());
                raw = pre;
            }
        }
    }
    Err(kerr("cyclic import module Name"))
}

pub(crate) fn infer_module_name_from_roots(canon_base: &Path, roots: &[PathBuf]) -> Option<String> {
    let mut best: Option<String> = None;
    for r in roots {
        if let Ok(rel) = canon_base.strip_prefix(r) {
            let mut segs: Vec<String> = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect();
            if let Some(last) = segs.last_mut()
                && let Some(stem) = last.strip_suffix(".olean")
            {
                *last = stem.to_owned();
                let cand = segs.join(".");
                if best.as_ref().is_none_or(|b| cand.len() < b.len()) {
                    best = Some(cand);
                }
            }
        }
    }
    best
}

pub(crate) fn dfs_load_module(
    base_olean: &Path,
    opt_mod_name: Option<String>,
    roots: &[PathBuf],
    in_stack: &mut HashSet<PathBuf>,
    visited_paths: &mut HashSet<PathBuf>,
    providers: &mut HashMap<String, PathBuf>,
    out: &mut Vec<LoadedModule>,
) -> Result<(), KernelError> {
    if let Some(ref name) = opt_mod_name
        && providers.contains_key(name)
    {
        return Ok(());
    }
    let canon = fs::canonicalize(base_olean)
        .map_err(|e| kerr(format!("missing_import: {}: {e}", base_olean.display())))?;
    if visited_paths.contains(&canon) {
        if let Some(name) = opt_mod_name {
            providers.insert(name, canon);
        }
        return Ok(());
    }
    if !in_stack.insert(canon.clone()) {
        return Err(kerr(format!(
            "cyclic .olean module import involving `{}`",
            canon.display()
        )));
    }
    let label = opt_mod_name
        .clone()
        .or_else(|| infer_module_name_from_roots(&canon, roots))
        .unwrap_or_else(|| canon.display().to_string());
    let parts = read_olean_bundle(&canon)?;
    let imports: Vec<(String, PathBuf)> = {
        let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
        let n_imp = arch.imports_len().map_err(|e| ser_err(&label, e))?;
        let mut list = Vec::with_capacity(n_imp);
        let mut direct = HashSet::new();
        for i in 0..n_imp {
            let imp = arch.import_at(i).map_err(|e| ser_err(&label, e))?;
            if !imp.runtime_only {
                let (name, path) = module_rel_path(&label, &arch, imp.module_name_ptr)?;
                if !direct.insert(name.clone()) {
                    return Err(kerr(format!("unsupported_format: duplicate import {name}")));
                }
                list.push((name, path));
            }
        }
        list
    };
    for (imp_name, rel_path) in imports {
        if providers.contains_key(&imp_name) {
            continue;
        }
        let Some(found) = import_candidates(roots, &rel_path).find(|p| p.is_file()) else {
            return Err(kerr(format!(
                "cannot locate imported module `{imp_name}` (`{}`) required by `{label}`; pass --olean-root <DIR> or set LEAN_PATH",
                rel_path.display()
            )));
        };
        dfs_load_module(
            &found,
            Some(imp_name),
            roots,
            in_stack,
            visited_paths,
            providers,
            out,
        )?;
    }
    in_stack.remove(&canon);
    if let Some(name) = opt_mod_name {
        providers.insert(name, canon.clone());
    }
    visited_paths.insert(canon.clone());
    out.push(LoadedModule {
        label,
        canon: Some(canon),
        parts,
        keep: None,
    });
    Ok(())
}
