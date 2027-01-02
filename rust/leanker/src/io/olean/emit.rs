// SPDX-License-Identifier: BSD-2-Clause

//! Checked proof-only Lean 4 v2 module export. Serialization does not grant admission.

use super::{kerr, validate_header_names};
use crate::audit::{add_decl_checked, add_theorem_checked};
use crate::check::checker::TypeChecker;
use crate::check::induct::{
    RawCtor, RawIndType, RawRec, check_and_add_inductive, check_and_add_quot,
};
use crate::io::import::CheckOptions;
use crate::syntax::expr::ExprBank;
use crate::syntax::{LevelBank, NameBank};
use crate::{ConstantInfo, DeclKind, Environment, ExprId, KernelError, NameId, Safety};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use super::{emit_input, emit_wire};

/// An owned kernel environment and the checked bodies needed to export its new declarations.
///
/// Prepare syntax banks via `with_syntax` or construct from `with_core_prelude` or `from_verified_imports`.
/// Existing declarations are excluded from the output and must be supplied by the imports.
/// Callers can append syntax, but cannot insert declarations or replace checked bodies.
pub struct CheckedModule {
    env: Environment,
    start_order: u32,
    imports: Vec<String>,
    bodies: HashMap<NameId, ExprId>,
    inputs: HashSet<PathBuf>,
}

impl Default for CheckedModule {
    fn default() -> Self {
        Self::new()
    }
}

impl CheckedModule {
    /// Creates a standalone export with no declarations.
    pub fn new() -> Self {
        Self::standalone(Environment::new())
    }

    /// Creates an empty checked module using caller-prepared syntax banks only.
    /// No declarations can be supplied through this constructor.
    pub fn with_syntax(mut names: NameBank, levels: LevelBank, exprs: ExprBank) -> Self {
        let mut env = Environment::new();
        env.wk = crate::syntax::theory::WellKnownNames::new(&mut names);
        env.names = names;
        env.levels = levels;
        env.exprs = exprs;
        Self::standalone(env)
    }

    fn standalone(env: Environment) -> Self {
        Self {
            env,
            start_order: 0,
            imports: Vec::new(),
            bodies: HashMap::new(),
            inputs: HashSet::new(),
        }
    }

    /// Builds the checked core prelude without claiming any external module imports.
    /// Only newly admitted declarations are exported. They must check standalone;
    /// use verified imports for references to external constants.
    pub fn with_core_prelude() -> Result<Self, KernelError> {
        let env = crate::io::prelude::build_core_prelude().map_err(kerr)?;
        let mut module = Self::standalone(env);
        module.start_order = module.env.len() as u32;
        Ok(module)
    }

    /// Resolves each direct import by name and checks its entire dependency graph
    /// against the policy. Only these direct names appear in the output.
    pub fn from_verified_imports(
        imports: &[String],
        roots: &[PathBuf],
        opts: &CheckOptions,
    ) -> Result<Self, KernelError> {
        emit_input::verified_base(imports, &super::discover_olean_roots(&[], roots), opts)
    }

    pub(super) fn from_checked(
        mut env: Environment,
        start: Option<u32>,
        imports: Vec<String>,
        bodies: HashMap<NameId, ExprId>,
        inputs: HashSet<PathBuf>,
    ) -> Result<Self, KernelError> {
        let end = env.len() as u32;
        if start == Some(end) {
            return Err(kerr("unsupported_format: empty export"));
        }
        validate_quotients(&mut env)?;
        Ok(Self {
            env,
            start_order: start.unwrap_or(end),
            imports,
            bodies,
            inputs,
        })
    }

    pub(super) fn into_base(self) -> (Environment, Vec<String>, HashSet<PathBuf>) {
        (self.env, self.imports, self.inputs)
    }

    pub(super) fn record_source(&mut self, path: &Path) -> Result<(), KernelError> {
        self.inputs.insert(
            fs::canonicalize(path)
                .map_err(|e| kerr(format!("missing_import: {}: {e}", path.display())))?,
        );
        Ok(())
    }

    /// Append syntax for subsequent admissions. IDs are local to these banks;
    /// do not replace, rewind or reset banks containing admitted syntax.
    pub fn syntax_mut(&mut self) -> (&mut NameBank, &mut LevelBank, &mut ExprBank) {
        (
            &mut self.env.names,
            &mut self.env.levels,
            &mut self.env.exprs,
        )
    }

    /// Inspects the base and newly admitted declarations without changing either.
    pub fn environment(&self) -> &Environment {
        &self.env
    }

    /// Checks and admits an axiom or definition. Other kinds have their own admission paths.
    pub fn admit_decl(&mut self, mut info: ConstantInfo) -> Result<(), KernelError> {
        validate_header_names(&self.env, info.name, &info.level_params)?;
        match info.kind {
            DeclKind::Opaque => Err(kerr("opaque declaration requires a checked body")),
            DeclKind::Axiom if info.safety == Safety::Partial => Err(kerr(
                "unsupported_format: Lean axioms cannot encode partial safety",
            )),
            DeclKind::Def {
                value: Some(body), ..
            } if info.safety != Safety::Safe => {
                info.kind = DeclKind::Def {
                    value: None,
                    reducibility: crate::Reducibility::Opaque,
                };
                self.admit_hidden(info, body)
            }
            _ => add_decl_checked(&mut self.env, info).map_err(kerr),
        }
    }

    /// Checks a proposition and proof and retains the proof for export.
    pub fn admit_theorem(
        &mut self,
        name: NameId,
        level_params: Vec<NameId>,
        ty: ExprId,
        proof: ExprId,
    ) -> Result<(), KernelError> {
        validate_header_names(&self.env, name, &level_params)?;
        add_theorem_checked(&mut self.env, name, level_params, ty, proof).map_err(kerr)?;
        self.bodies.insert(name, proof);
        Ok(())
    }

    /// Checks a signature and opaque body without making the body available to reduction.
    pub fn admit_opaque(
        &mut self,
        name: NameId,
        level_params: Vec<NameId>,
        ty: ExprId,
        value: ExprId,
        safety: Safety,
    ) -> Result<(), KernelError> {
        validate_header_names(&self.env, name, &level_params)?;
        if safety == Safety::Partial {
            return Err(kerr(
                "unsupported_format: Lean opaque declarations cannot encode partial safety",
            ));
        }
        self.admit_hidden(
            ConstantInfo {
                name,
                level_params,
                ty,
                safety,
                order_id: 0,
                kind: DeclKind::Opaque,
            },
            value,
        )
    }

    fn admit_hidden(&mut self, info: ConstantInfo, value: ExprId) -> Result<(), KernelError> {
        self.env
            .check_expr_wf(info.ty, &info.level_params, info.safety)?;
        self.env
            .check_expr_wf(value, &info.level_params, info.safety)?;
        let mut tc = TypeChecker::new(&self.env);
        tc.prepare_for_decl(self.env.len() as u32);
        tc.ensure_type_sort(info.ty)?;
        tc.check_decl_body(info.ty, value, false)?;
        drop(tc);
        let name = info.name;
        self.env.insert(info)?;
        self.bodies.insert(name, value);
        Ok(())
    }

    /// Checks and admits an entire inductive block, including its generated eliminators.
    pub fn admit_inductive(
        &mut self,
        types: Vec<RawIndType>,
        ctors: Vec<RawCtor>,
        recs: Vec<RawRec>,
    ) -> Result<(), KernelError> {
        check_and_add_inductive(&mut self.env, types, ctors, recs)
    }

    /// Checks a quotient primitive after canonical Eq and its earlier family members.
    /// Admit Quot, Quot.mk, Quot.lift and Quot.ind in that order.
    pub fn admit_quot(
        &mut self,
        name: NameId,
        level_params: Vec<NameId>,
        ty: ExprId,
        kind: &str,
    ) -> Result<(), KernelError> {
        validate_header_names(&self.env, name, &level_params)?;
        check_eq(&mut self.env)?;
        check_predecessor(&self.env, name, self.env.len() as u32)?;
        check_and_add_quot(&mut self.env, name, level_params, ty, kind)
    }

    /// Checks an NDJSON export (or packed `.leanker` frame), retaining bodies without
    /// pruning declarations. Required constants are checked as policy, not used to skip proofs.
    pub fn from_ndjson_cone(bytes: &[u8], opts: &CheckOptions) -> Result<Self, KernelError> {
        emit_input::ndjson(bytes, opts, None, None)
    }

    /// Checks an artifact and retains its exportable bodies. Binary inputs retain the
    /// root module and resolve its imported context using `roots`.
    pub fn from_artifact_path(
        path: &Path,
        roots: &[PathBuf],
        opts: &CheckOptions,
    ) -> Result<Self, KernelError> {
        Self::load_artifact(path, roots, opts, None, None)
    }

    pub(crate) fn load_artifact(
        path: &Path,
        roots: &[PathBuf],
        opts: &CheckOptions,
        imports: Option<&[String]>,
        syntax: Option<&Environment>,
    ) -> Result<Self, KernelError> {
        emit_input::load(path, roots, opts, imports, syntax)
    }

    pub(super) fn declarations(&self) -> impl Iterator<Item = &ConstantInfo> {
        self.env.declarations().skip(self.start_order as usize)
    }

    pub(super) fn imports(&self) -> &[String] {
        &self.imports
    }

    pub(super) fn body(&self, info: &ConstantInfo) -> Result<ExprId, KernelError> {
        let available = match info.kind {
            DeclKind::Def { value, .. } => value,
            _ => None,
        };
        available
            .or_else(|| self.bodies.get(&info.name).copied())
            .ok_or_else(|| {
                KernelError::new(
                    Some(crate::syntax::format_name(&self.env.names, info.name)),
                    "missing checked body for .olean export",
                )
            })
    }
}

fn validate_quotients(env: &mut Environment) -> Result<(), KernelError> {
    if env.quot_initialized {
        check_eq(env)?;
        for decl in env.declarations() {
            if matches!(decl.kind, DeclKind::Quot(_)) {
                check_predecessor(env, decl.name, decl.order_id)?;
            }
        }
    }
    Ok(())
}

fn check_predecessor(env: &Environment, name: NameId, ceiling: u32) -> Result<(), KernelError> {
    use crate::QuotKind;
    let wk = &env.wk;
    if name == wk.quot {
        let refl = crate::syntax::lookup_dotted_name(&env.names, "Eq.refl");
        if refl.and_then(|id| env.get_visible(id, ceiling)).is_none() {
            return Err(kerr("Quot requires prior Eq.refl"));
        }
    }
    for (next, prev, role) in [
        (wk.quot_mk, wk.quot, QuotKind::Type),
        (wk.quot_lift, wk.quot_mk, QuotKind::Mk),
        (wk.quot_ind, wk.quot_lift, QuotKind::Lift),
    ] {
        if name == next
            && !env
                .get_visible(prev, ceiling)
                .is_some_and(|c| c.kind == DeclKind::Quot(role))
        {
            return Err(kerr("missing preceding quotient primitive"));
        }
    }
    Ok(())
}

// Lean installs quotient reduction only over the canonical equality family.
// Compare closed signatures structurally, ignoring binder names and annotations.
fn check_eq(env: &mut Environment) -> Result<(), KernelError> {
    use crate::BinderInfo::Default as D;
    use crate::syntax::{LEVEL_ZERO, intern_level_param, lookup_dotted_name};
    let invalid = || kerr("Quot requires canonical Eq and Eq.refl");
    let eq = lookup_dotted_name(&env.names, "Eq").ok_or_else(invalid)?;
    let refl = lookup_dotted_name(&env.names, "Eq.refl").ok_or_else(invalid)?;
    let ind = env.get(eq).ok_or_else(invalid)?;
    let ctor = env.get(refl).ok_or_else(invalid)?;
    let [param] = ind.level_params[..] else {
        return Err(invalid());
    };
    if ind.safety != Safety::Safe
        || ctor.safety != Safety::Safe
        || !matches!(&ind.kind, DeclKind::Inductive { num_params: 2, num_indices: 1, ctors, all, .. } if ctors == &[refl] && all == &[eq])
        || !matches!(ctor.kind, DeclKind::Constructor { induct, cidx: 0, num_params: 2, num_fields: 0 } if induct == eq)
        || ctor.level_params != ind.level_params
    {
        return Err(invalid());
    }
    let (eq_ty, refl_ty) = (ind.ty, ctor.ty);
    let u = intern_level_param(&mut env.levels, param);
    let e = &mut env.exprs;
    let sort = e.mk_sort(&env.levels, u);
    let prop = e.mk_sort(&env.levels, LEVEL_ZERO);
    let a = e.mk_bvar(0);
    let b = e.mk_bvar(1);
    let rhs = e.mk_pi(0, D, b, prop);
    let lhs = e.mk_pi(0, D, a, rhs);
    let expected_eq = e.mk_pi(0, D, sort, lhs);
    let family = e.mk_const(&env.levels, eq, &[u]);
    let result = e.mk_app_many(family, &[b, a, a]);
    let body = e.mk_pi(0, D, a, result);
    let expected_refl = e.mk_pi(0, D, sort, body);
    if !e.struct_eq(eq_ty, expected_eq) || !e.struct_eq(refl_ty, expected_refl) {
        return Err(invalid());
    }
    Ok(())
}

/// Lean v2 compacted-region header and module flags.
#[derive(Clone, Debug)]
pub struct OleanEmitOptions {
    /// Lean version label (1–33 printable non-space ASCII bytes).
    pub lean_version: String,
    /// Lean source revision (40 ASCII hexadecimal digits).
    pub githash: String,
    /// Eight-byte-aligned virtual address encoded in region-local pointers.
    pub base_addr: u64,
    /// Whether the file participates in Lean's module system.
    /// Lean expects companion files for this mode; the emitter produces only the main region.
    pub is_module: bool,
}

impl Default for OleanEmitOptions {
    fn default() -> Self {
        Self {
            lean_version: "4.35.0".into(),
            githash: "eb6cafb7290e8bd5f2937522d8d804f58f02bafc".into(),
            base_addr: 0x1000_0000,
            is_module: false,
        }
    }
}

/// Emits a single proof-only Lean 4 v2 region, or fails without returning any bytes.
/// Lean compiler IR and environment extensions are not part of this format boundary.
pub fn emit_olean_module(
    module: &CheckedModule,
    opts: &OleanEmitOptions,
) -> Result<Vec<u8>, KernelError> {
    let bytes = emit_wire::encode(module, opts)?;
    flexser::validate(&bytes, flexser::Format::Olean)
        .map_err(|e| super::ser_err("emitted .olean", e))?;
    // The in-memory prelude is not a Lean import. Never publish a fragment
    // whose omitted prelude dependencies make standalone replay impossible.
    if module.start_order != 0 && module.imports.is_empty() {
        super::check_olean_bytes(&bytes, &CheckOptions::default()).map_err(|e| {
            kerr(format!(
                "unsupported_format: module requires a verified binary base: {e}"
            ))
        })?;
    }
    Ok(bytes)
}

pub(crate) fn validate_olean_output(path: &Path) -> Result<(), KernelError> {
    if path.extension().is_some_and(|ext| ext == "olean") {
        Ok(())
    } else {
        Err(kerr(
            "unsupported_format: output must have the .olean extension",
        ))
    }
}

/// Serializes and validates the complete region before atomically replacing `path`.
/// Kernel, format, and filesystem failures do not leave a partial destination.
pub fn write_olean_path(
    path: &Path,
    module: &CheckedModule,
    opts: &OleanEmitOptions,
) -> Result<(), KernelError> {
    validate_olean_output(path)?;
    check_destination(path, module)?;
    let bytes = emit_olean_module(module, opts)?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if !parent.is_dir() {
        return Err(kerr(format!(
            "engine_internal: output parent directory does not exist: {}",
            parent.display()
        )));
    }
    let file_name = path.file_name().ok_or_else(|| {
        kerr(format!(
            "engine_internal: invalid output path: {}",
            path.display()
        ))
    })?;
    let mut temp = None;
    for _ in 0..32 {
        let candidate = parent.join(format!(
            ".{}.{}.tmp",
            file_name.to_string_lossy(),
            unique_temp_suffix()
        ));
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(mut file) => {
                use std::io::Write;
                if let Err(e) = file.write_all(&bytes).and_then(|_| file.sync_all()) {
                    let _ = std::fs::remove_file(&candidate);
                    return Err(kerr(format!(
                        "engine_internal: writing {}: {e}",
                        path.display()
                    )));
                }
                temp = Some(candidate);
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(kerr(format!(
                    "engine_internal: creating output temporary file: {e}"
                )));
            }
        }
    }
    let temp =
        temp.ok_or_else(|| kerr("engine_internal: unable to allocate output temporary file"))?;
    if let Err(e) = std::fs::rename(&temp, path) {
        let _ = std::fs::remove_file(&temp);
        return Err(kerr(format!(
            "engine_internal: replacing {}: {e}",
            path.display()
        )));
    }
    Ok(())
}

fn check_destination(path: &Path, module: &CheckedModule) -> Result<(), KernelError> {
    for suffix in [".server", ".private"] {
        let part = super::sibling_part(path, suffix);
        match fs::symlink_metadata(&part) {
            Ok(_) => {
                return Err(kerr(format!(
                    "unsupported_format: output has companion {}",
                    part.display()
                )));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(kerr(format!(
                    "engine_internal: inspecting {}: {e}",
                    part.display()
                )));
            }
        }
    }
    match fs::canonicalize(path) {
        Ok(dest) => {
            if module.inputs.contains(&dest) {
                return Err(kerr(
                    "unsupported_format: cannot overwrite source or imported module",
                ));
            }
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                let meta = fs::metadata(&dest)
                    .map_err(|e| kerr(format!("engine_internal: inspecting output: {e}")))?;
                if meta.nlink() > 1
                    && module.inputs.iter().any(|p| {
                        fs::metadata(p)
                            .is_ok_and(|m| m.dev() == meta.dev() && m.ino() == meta.ino())
                    })
                {
                    return Err(kerr(
                        "unsupported_format: output aliases source or imported module",
                    ));
                }
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(kerr(format!("engine_internal: resolving output: {e}"))),
    }
    Ok(())
}

fn unique_temp_suffix() -> String {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    format!(
        "{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    )
}
