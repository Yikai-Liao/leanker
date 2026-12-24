// SPDX-License-Identifier: BSD-2-Clause

//! Olean paths implementation.

use crate::io::olean::*;

pub(crate) fn normalize_base_olean(path: &Path) -> PathBuf {
    let s = path.to_string_lossy();
    if let Some(st) = s.strip_suffix(".olean.private") {
        PathBuf::from(format!("{st}.olean"))
    } else if let Some(st) = s.strip_suffix(".olean.server") {
        PathBuf::from(format!("{st}.olean"))
    } else {
        path.to_path_buf()
    }
}

pub(crate) fn sibling_part(base_olean: &Path, suffix: &str) -> PathBuf {
    let mut os = base_olean.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

pub(crate) fn read_olean_bundle(base_olean: &Path) -> Result<Vec<Vec<u8>>, KernelError> {
    let b0 = fs::read(base_olean)
        .map_err(|e| kerr(format!("failed reading `{}`: {e}", base_olean.display())))?;
    let (srv, prv) = (
        sibling_part(base_olean, ".server"),
        sibling_part(base_olean, ".private"),
    );
    if srv.is_file() && prv.is_file() {
        let b1 =
            fs::read(&srv).map_err(|e| kerr(format!("failed reading `{}`: {e}", srv.display())))?;
        let b2 =
            fs::read(&prv).map_err(|e| kerr(format!("failed reading `{}`: {e}", prv.display())))?;
        Ok(vec![b0, b1, b2])
    } else if srv.is_file() {
        let b1 =
            fs::read(&srv).map_err(|e| kerr(format!("failed reading `{}`: {e}", srv.display())))?;
        Ok(vec![b0, b1])
    } else {
        Ok(vec![b0])
    }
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
    let mut roots = Vec::new();
    for r in extra_roots {
        push_unique_dir(&mut roots, r.clone());
    }
    if let Some(lp) = std::env::var_os("LEAN_PATH") {
        for r in std::env::split_paths(&lp) {
            push_unique_dir(&mut roots, r);
        }
    }
    for p in paths {
        let abs = fs::canonicalize(p).unwrap_or_else(|_| p.clone());
        for (depth, anc) in abs.ancestors().skip(1).enumerate() {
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
                let mut rel = PathBuf::new();
                for (i, seg) in segs.iter().enumerate() {
                    if i + 1 == segs.len() {
                        rel.push(format!("{seg}.olean"));
                    } else {
                        rel.push(seg);
                    }
                }
                return Ok((mod_name, rel));
            }
            OleanNameStep::Str(pre, s) => {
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
    visited_names: &mut HashSet<String>,
    out: &mut Vec<LoadedModule>,
) -> Result<(), KernelError> {
    let canon = fs::canonicalize(base_olean).unwrap_or_else(|_| base_olean.to_path_buf());
    if visited_paths.contains(&canon) {
        return Ok(());
    }
    if let Some(ref mn) = opt_mod_name
        && visited_names.contains(mn)
    {
        return Ok(());
    }
    if !in_stack.insert(canon.clone()) {
        return Err(kerr(format!(
            "cyclic .olean module import involving `{}`",
            canon.display()
        )));
    }
    let label = opt_mod_name
        .or_else(|| infer_module_name_from_roots(&canon, roots))
        .unwrap_or_else(|| canon.display().to_string());
    let parts = read_olean_bundle(&canon)?;
    let imports: Vec<(String, PathBuf)> = {
        let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
        let arch = OleanArchive::open_parts(&refs).map_err(|e| ser_err(&label, e))?;
        let n_imp = arch.imports_len().map_err(|e| ser_err(&label, e))?;
        let mut list = Vec::with_capacity(n_imp);
        for i in 0..n_imp {
            let imp = arch.import_at(i).map_err(|e| ser_err(&label, e))?;
            if !imp.runtime_only {
                list.push(module_rel_path(&label, &arch, imp.module_name_ptr)?);
            }
        }
        list
    };
    for (imp_name, rel_path) in imports {
        if visited_names.contains(&imp_name) {
            continue;
        }
        let Some(found) = roots
            .iter()
            .map(|r| r.join(&rel_path))
            .find(|cand| cand.is_file())
        else {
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
            visited_names,
            out,
        )?;
    }
    in_stack.remove(&canon);
    visited_paths.insert(canon);
    visited_names.insert(label.clone());
    out.push(LoadedModule {
        label,
        parts,
        keep: None,
    });
    Ok(())
}
