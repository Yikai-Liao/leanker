// SPDX-License-Identifier: BSD-2-Clause

//! Import options implementation.

use crate::io::import::*;

pub(crate) fn kerr(msg: impl Into<String>) -> KernelError {
    KernelError::new(None, msg)
}

/// Binary magic header for `.leanker` columnar environment frames.
pub const LEANKER_MAGIC: [u8; 4] = *b"LNKR";
pub(crate) const LEANKER_VERSION: u32 = 1;
pub(crate) const SEC_PAYLOAD: u32 = 1;

/// Configuration for [`check_ndjson`] and [`check_leanker_frame`].
#[derive(Clone, Debug, Default)]
pub struct CheckOptions {
    /// Number of parallel worker threads (`0` = auto-detect available CPU cores).
    pub jobs: usize,
    /// Optional whitelist of allowed axioms (when `Some`, using any unlisted axiom rejects).
    pub allowed_axioms: Option<Vec<String>>,
    /// Constants that must be proved/defined as `Safe` non-axiom declarations.
    pub required_constants: Vec<String>,
    /// Collect end-to-end stage timings, arena footprint, and worker reduction counters.
    pub profile: bool,
    /// Number of slowest declarations to record when `profile` is enabled (`0` = default 15).
    pub profile_top: usize,
    /// Internal CLI hint allowing single-shot `leanker check` to skip process-exit arena drop.
    #[doc(hidden)]
    pub exit_after_check: bool,
}

/// Summary returned upon successful environment verification.
#[derive(Clone, Debug)]
pub struct CheckReport {
    /// Total admitted constants (including generated constructors & recursors).
    pub constants: usize,
    /// Total top-level declarations checked.
    pub declarations: usize,
    /// Sorted list of axiom names present in the environment.
    pub axioms: Vec<String>,
    /// Structured performance breakdown when `CheckOptions::profile` is enabled.
    pub profile: Option<PerfReport>,
}

/// Carries a kernel-checked environment to the independent claim check.
pub(crate) struct VerifiedExport {
    pub(crate) env: Environment,
    pub(crate) report: CheckReport,
}

impl CheckOptions {
    pub(crate) fn validate_policy(&self, env: &Environment) -> Result<(), KernelError> {
        if let Some(allowed) = &self.allowed_axioms {
            for id in env.axiom_ids() {
                if !allowed
                    .iter()
                    .any(|name| lookup_policy_name(&env.names, name) == Some(id))
                {
                    return Err(KernelError::new(
                        Some(format_name(&env.names, id)),
                        "unauthorized axiom used outside manifest whitelist",
                    ));
                }
            }
        }
        for req in &self.required_constants {
            let info = lookup_policy_name(&env.names, req)
                .and_then(|id| env.get(id))
                .ok_or_else(|| {
                    KernelError::new(
                        Some(req.clone()),
                        "required constant missing from verified environment",
                    )
                })?;
            if info.safety != Safety::Safe || matches!(info.kind, DeclKind::Axiom) {
                return Err(KernelError::new(
                    Some(req.clone()),
                    "required constant must be a Safe non-axiom definition or theorem",
                ));
            }
        }
        Ok(())
    }
}

macro_rules! read_field {
    ($s:expr, $c:expr, $err:expr, opt_name) => {
        Some(resolved($c, $err, |raw| $s.resolve_name(raw))?)
    };
    ($s:expr, $c:expr, $err:expr, opt_expr) => {
        Some(resolved($c, $err, |raw| $s.resolve_expr(raw))?)
    };
    ($s:expr, $c:expr, $err:expr, opt_u32) => {
        Some($c.read_u32()?)
    };
    ($s:expr, $c:expr, $err:expr, names) => {
        $s.read_name_array($c, $err)?
    };
    ($s:expr, $c:expr, $err:expr, u32) => {
        $c.read_u32()?
    };
    ($s:expr, $c:expr, $err:expr, bool) => {
        $c.read_bool()?
    };
    ($s:expr, $c:expr, $err:expr, binder) => {
        match $c.read_str()?.as_str() {
            "default" => BinderInfo::Default,
            "implicit" => BinderInfo::Implicit,
            "strictImplicit" => BinderInfo::StrictImplicit,
            "instImplicit" => BinderInfo::InstImplicit,
            _ => return Err(SerError::new(ErrorCode::InvalidSyntax, $c.position())),
        }
    };
    ($s:expr, $c:expr, $err:expr, rules) => {{
        let mut rules = Vec::new();
        $c.read_array(|c| match $s.parse_rec_rule(c) {
            Ok(r) => {
                rules.push(r);
                Ok(())
            }
            Err(e) => fail_ser(c, $err, e),
        })?;
        rules
    }};
}

macro_rules! read_object {
    ($s:expr, $c:expr, $( $key:literal => $target:ident : $reader:ident ),* $(,)?) => {{
        let mut err = None;
        $c.read_object(|key, c| {
            match key {
                $($key => $target = read_field!($s, c, &mut err, $reader),)*
                _ => return Err(SerError::new(ErrorCode::InvalidSyntax, c.position())),
            }
            Ok(())
        }).map_err(|se| err.unwrap_or_else(|| kerr(se.to_string())))
    }};
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DeclTag {
    Axiom,
    Opaque,
    Thm,
    Def,
}
impl DeclTag {
    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Axiom => "axiom",
            Self::Opaque => "opaque",
            Self::Thm => "thm",
            Self::Def => "def",
        }
    }
}
pub(crate) struct Declaration {
    pub(crate) tag: DeclTag,
    pub(crate) name: Option<NameId>,
    pub(crate) ty: Option<ExprId>,
    pub(crate) value: Option<ExprId>,
    pub(crate) params: Vec<NameId>,
    pub(crate) all: Vec<NameId>,
    pub(crate) safety: Safety,
    pub(crate) red: Reducibility,
}
impl Declaration {
    pub(crate) fn new(tag: DeclTag, mut params: Vec<NameId>, mut all: Vec<NameId>) -> Self {
        params.clear();
        all.clear();
        Self {
            tag,
            name: None,
            ty: None,
            value: None,
            params,
            all,
            safety: Safety::Safe,
            red: Reducibility::Opaque,
        }
    }
}

pub(crate) use {read_field, read_object};
