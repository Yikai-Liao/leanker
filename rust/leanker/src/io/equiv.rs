// SPDX-License-Identifier: BSD-2-Clause

//! `comparator.json` statement equivalence, binary `.olean` equivalence, and axiom footprint auditor.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

use flexser::JsonCursor;

use crate::expr::{ExprId, ExprKind};
use crate::io::lift::{AXIOM_OVERFLOW_BIT, ExtractedDecl, UNSAFE_OR_PARTIAL_BIT, load_ndjson_cone};
use crate::io::olean::decode_olean_path_decls;
use crate::lang::CompiledDecl;
use crate::syntax::theory::{ConstantInfo, DeclKind, Environment, KernelError, Safety};
use crate::syntax::{
    LEVEL_ZERO, LevelId, LevelView, NameBank, NameId, NameView, format_name, intern_level_imax,
    intern_level_max, intern_level_param, intern_level_succ, intern_name_num, intern_name_str,
    level_view, lookup_dotted_name, name_view,
};

/// Parsed `comparator.json` verification challenge specification.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ComparatorConfig {
    /// Challenge specification module name.
    pub challenge_module: String,
    /// Candidate solution module name.
    pub solution_module: String,
    /// Target theorem names required to be proved with matching types.
    pub theorem_names: Vec<String>,
    /// Optional target definition names.
    pub definition_names: Vec<String>,
    /// Permitted axiom names.
    pub permitted_axioms: Vec<String>,
}

/// Complete outcome of a [`ComparatorConfig`] audit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AuditReport {
    /// `true` iff every target theorem/definition passed type equivalence and axiom gates.
    pub ok: bool,
    /// Names of verified target theorems.
    pub verified_theorems: Vec<String>,
    /// Exact transitive axiom list reached by each target theorem.
    pub axiom_footprints: BTreeMap<String, Vec<String>>,
    /// Human-readable violation messages.
    pub violations: Vec<String>,
}

/// Per-declaration strict equivalence certificate between Python `lk` and original Lean `.olean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclEquivCert {
    /// Canonical Lean declaration name.
    pub name: String,
    /// `"theorem"` or `"def"`.
    pub kind: String,
    /// `true` iff `is_def_eq(py.ty, lean.ty)` holds.
    pub type_def_eq: bool,
    /// `true` iff `is_def_eq(py.value, lean.value)` holds.
    pub value_def_eq: bool,
    /// `true` iff `py.ty` and `lean.ty` are structurally alpha-equivalent.
    pub type_alpha_eq: bool,
    /// `true` iff `py.value` and `lean.value` are structurally alpha-equivalent.
    pub value_alpha_eq: bool,
    /// `true` iff `py.value` and `lean.value` share the exact same `ExprId`.
    pub exact_expr_id_eq: bool,
}

/// Summary of binary `.olean` + original Lean declaration strict equivalence checks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OleanEquivReport {
    /// `true` iff all binary `.olean` declarations and withheld Lean declarations matched.
    pub ok: bool,
    /// User-facing declarations directly verified against binary `.olean` files.
    pub verified_binary_olean_decls: Vec<String>,
    /// Per-declaration strict equivalence certificates against withheld original Lean terms.
    pub decl_certs: Vec<DeclEquivCert>,
    /// Violations encountered.
    pub violations: Vec<String>,
}

impl ComparatorConfig {
    /// Parses a `comparator.json` buffer using `flexser::JsonCursor`.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, KernelError> {
        let mut scratch = Vec::with_capacity(128);
        let mut cur = JsonCursor::new(bytes, &mut scratch);
        let mut cfg = Self::default();
        let push_arr = |c: &mut JsonCursor<'_, '_>, dst: &mut Vec<String>| {
            c.read_array(|el| {
                dst.push(el.read_str()?.as_str().to_owned());
                Ok(())
            })
        };
        cur.read_object(|k, c| match k {
            "challenge_module" => {
                cfg.challenge_module = c.read_str()?.as_str().to_owned();
                Ok(())
            }
            "solution_module" => {
                cfg.solution_module = c.read_str()?.as_str().to_owned();
                Ok(())
            }
            "theorem_names" => push_arr(c, &mut cfg.theorem_names),
            "definition_names" => push_arr(c, &mut cfg.definition_names),
            "permitted_axioms" => push_arr(c, &mut cfg.permitted_axioms),
            _ => c.skip_value(),
        })
        .map_err(|e| {
            KernelError::new(
                None,
                format!("invalid comparator.json (InvalidSyntax): {e}"),
            )
        })?;
        Ok(cfg)
    }
}

/// Audits `solution_env` against an independent `challenge.ndjson` oracle according to `cfg`.
pub fn audit_against_challenge_ndjson(
    challenge_ndjson: &Path,
    solution_env: &mut Environment,
    axiom_names: &[String],
    const_axiom_masks: &HashMap<NameId, u32>,
    cfg: &ComparatorConfig,
) -> Result<AuditReport, KernelError> {
    let mut roots = Vec::with_capacity(cfg.theorem_names.len() + cfg.definition_names.len());
    roots.extend(cfg.theorem_names.iter().cloned());
    roots.extend(cfg.definition_names.iter().cloned());
    let challenge = load_ndjson_cone(challenge_ndjson, &[], Some(&roots), false)?;
    let permitted: HashSet<_> = cfg.permitted_axioms.iter().collect();
    let mut xfer = Xfer {
        src: &challenge.env,
        dst: solution_env,
        verified: HashSet::new(),
        active: HashSet::new(),
    };
    let mut report = AuditReport::default();
    for target in &cfg.theorem_names {
        let passed = audit(target, &mut report.violations, || {
            let oracle = lookup(xfer.src, target)?;
            let solution = lookup(xfer.dst, target)?;
            check(
                matches!(solution.kind, DeclKind::Theorem) && solution.safety == Safety::Safe,
                "must be a safe proven Theorem (not Axiom/Opaque)",
            )?;
            check(
                oracle.level_params.len() == solution.level_params.len(),
                "universe parameter arity mismatch",
            )?;
            let ty = xfer.expr(
                oracle.ty,
                (&oracle.level_params, &solution.level_params),
                &mut HashMap::new(),
            )?;
            check(
                def_eq_typed(xfer.dst, ty, solution.ty),
                "type differs from Challenge statement",
            )?;
            Ok(solution.name)
        });
        let Some(name) = passed else { continue };
        let base = report.violations.len();
        let mask = const_axiom_masks.get(&name).copied().unwrap_or(0);
        audit(target, &mut report.violations, || {
            check(
                mask & UNSAFE_OR_PARTIAL_BIT == 0,
                "transitively depends on a non-safe or partial declaration",
            )
        });
        let mut reached = Vec::new();
        if mask & AXIOM_OVERFLOW_BIT != 0 || axiom_names.len() > 29 {
            let decl = xfer
                .dst
                .get(name)
                .expect("solution declaration was looked up");
            let mut memo = HashMap::new();
            let extra = HashMap::new();
            let mut roots = vec![decl.ty];
            if let DeclKind::Def { value: Some(v), .. } = &decl.kind {
                roots.push(*v);
            }
            reached.extend(
                crate::io::axioms::collect_expr_footprint(xfer.dst, &roots, &extra, &mut memo)
                    .axioms,
            );
        } else {
            for (bit, ax) in axiom_names.iter().enumerate() {
                if (mask >> bit) & 1 != 0 {
                    reached.push(ax.clone());
                }
            }
        }
        for ax in &reached {
            audit(target, &mut report.violations, || {
                check(
                    ax != "sorryAx" && permitted.contains(ax),
                    &format!("transitively depends on unpermitted axiom `{ax}`"),
                )
            });
        }
        reached.sort();
        report.axiom_footprints.insert(target.clone(), reached);
        if report.violations.len() == base {
            report.verified_theorems.push(target.clone());
        }
    }
    report.ok =
        report.violations.is_empty() && report.verified_theorems.len() == cfg.theorem_names.len();
    Ok(report)
}

/// Verifies strict kernel equivalence of Python-compiled declarations against binary `.olean`s and withheld oracles.
pub fn audit_strict_olean_equivalence(
    solution_env: &mut Environment,
    oracle_oleans: &[PathBuf],
    withheld_oracles: &[ExtractedDecl],
    compiled_decls: &[CompiledDecl],
) -> Result<OleanEquivReport, KernelError> {
    let mut report = OleanEquivReport::default();
    for path in oracle_oleans {
        for (oracle, value) in decode_olean_path_decls(path, solution_env)? {
            let name = format_name(&solution_env.names, oracle.name);
            if name.contains("._proof_") || name.contains("._@.") || name.starts_with("_private.") {
                continue;
            }
            let result = audit(&name, &mut report.violations, || {
                let solution = lookup(solution_env, &name)?;
                check(
                    solution.safety == Safety::Safe && oracle.safety == Safety::Safe,
                    "non-safe declaration in .olean check",
                )?;
                check(
                    solution.level_params == oracle.level_params,
                    "universe level_params mismatch vs binary .olean",
                )?;
                compare(solution_env, solution.ty, oracle.ty)?;
                match (oracle.kind, solution.kind) {
                    (DeclKind::Theorem, DeclKind::Theorem) => Ok(()),
                    (
                        DeclKind::Def { .. },
                        DeclKind::Def {
                            value: Some(body), ..
                        },
                    ) => compare(solution_env, body, value.ok_or("missing .olean def body")?),
                    _ => Err("declaration kind mismatch vs binary .olean".into()),
                }
            });
            if result.is_some() {
                report.verified_binary_olean_decls.push(name);
            }
        }
    }
    let compiled: HashMap<_, _> = compiled_decls.iter().map(|d| (d.name, d)).collect();
    for oracle in withheld_oracles {
        let name = format_name(&solution_env.names, oracle.info.name);
        let Some(solution) = audit(&name, &mut report.violations, || {
            compiled
                .get(&oracle.info.name)
                .copied()
                .ok_or("withheld Lean declaration was not compiled from Python".into())
        }) else {
            continue;
        };
        let type_def_eq = def_eq_typed(solution_env, solution.ty, oracle.info.ty);
        let value_def_eq = oracle
            .value
            .is_some_and(|v| def_eq_typed(solution_env, solution.value, v));
        for (ok, message) in [
            (
                matches!(oracle.info.kind, DeclKind::Theorem) == solution.is_theorem,
                "kind mismatch vs original Lean",
            ),
            (
                oracle.info.level_params == solution.level_params,
                "level_params mismatch vs original Lean",
            ),
            (type_def_eq, "Python type differs from original Lean type"),
            (
                value_def_eq,
                "Python body/proof term differs from original Lean term",
            ),
        ] {
            audit(&name, &mut report.violations, || check(ok, message));
        }
        report.decl_certs.push(DeclEquivCert {
            name,
            kind: if solution.is_theorem {
                "theorem"
            } else {
                "def"
            }
            .into(),
            type_def_eq,
            value_def_eq,
            type_alpha_eq: is_alpha_eq(solution_env, solution.ty, oracle.info.ty),
            value_alpha_eq: oracle
                .value
                .is_some_and(|v| is_alpha_eq(solution_env, solution.value, v)),
            exact_expr_id_eq: oracle.value == Some(solution.value),
        });
    }
    report.ok = report.violations.is_empty();
    Ok(report)
}

fn check(ok: bool, message: &str) -> Result<(), String> {
    if ok { Ok(()) } else { Err(message.into()) }
}
fn audit<T>(
    name: &str,
    violations: &mut Vec<String>,
    run: impl FnOnce() -> Result<T, String>,
) -> Option<T> {
    run()
        .map_err(|message| violations.push(format!("`{name}` {message}")))
        .ok()
}
fn lookup(env: &Environment, name: &str) -> Result<ConstantInfo, String> {
    lookup_dotted_name(&env.names, name)
        .and_then(|n| env.get(n))
        .cloned()
        .ok_or_else(|| format!("missing `{name}` in environment"))
}
fn compare(env: &mut Environment, actual: ExprId, expected: ExprId) -> Result<(), String> {
    check(
        def_eq_typed(env, actual, expected),
        "term is NOT definitionally equal to oracle",
    )
}

pub(crate) fn def_eq_typed(env: &mut Environment, a: ExprId, b: ExprId) -> bool {
    a == b || env.with_tc(|tc| tc.is_def_eq(a, b)).unwrap_or(false)
}

/// Checks binder-name-agnostic structural alpha-equivalence over [`ExprId`] DAGs.
pub fn is_alpha_eq(env: &Environment, a: ExprId, b: ExprId) -> bool {
    env.exprs.struct_eq(a, b)
}

pub(crate) struct Xfer<'a> {
    pub(crate) src: &'a Environment,
    pub(crate) dst: &'a mut Environment,
    pub(crate) verified: HashSet<NameId>,
    pub(crate) active: HashSet<NameId>,
}

impl Xfer<'_> {
    fn definition(&mut self, name: NameId, dst: &ConstantInfo) -> Result<(), String> {
        if self.verified.contains(&name) || self.active.contains(&name) {
            return Ok(());
        }
        let Some(src) = self.src.get(name).cloned() else {
            return Ok(());
        };
        self.active.insert(name);
        let result = (|| {
            check(
                src.safety == dst.safety,
                "statement constant safety mismatch",
            )?;
            check(
                src.level_params.len() == dst.level_params.len(),
                "statement constant level arity mismatch",
            )?;
            let ty = self.expr(
                src.ty,
                (&src.level_params, &dst.level_params),
                &mut HashMap::new(),
            )?;
            compare(self.dst, ty, dst.ty)?;
            match (&src.kind, &dst.kind) {
                (
                    DeclKind::Def {
                        value: Some(sv), ..
                    },
                    DeclKind::Def {
                        value: Some(dv), ..
                    },
                ) => {
                    let value = self.expr(
                        *sv,
                        (&src.level_params, &dst.level_params),
                        &mut HashMap::new(),
                    )?;
                    compare(self.dst, value, *dv)?;
                }
                (
                    DeclKind::Inductive {
                        num_params: sp,
                        num_indices: si,
                        ctors: sc,
                        ..
                    },
                    DeclKind::Inductive {
                        num_params: dp,
                        num_indices: di,
                        ctors: dc,
                        ..
                    },
                ) => {
                    check(
                        sp == dp && si == di && sc.len() == dc.len(),
                        "statement inductive metadata mismatch",
                    )?;
                    for (s, d) in sc.iter().zip(dc) {
                        let dn = Self::name(&self.src.names, *s, &mut self.dst.names);
                        check(dn == *d, "statement constructor name mismatch")?;
                        let target = self
                            .dst
                            .get(*d)
                            .cloned()
                            .ok_or("missing destination constructor")?;
                        self.definition(*s, &target)?;
                    }
                }
                (
                    DeclKind::Constructor {
                        induct: si,
                        cidx: sc,
                        ..
                    },
                    DeclKind::Constructor {
                        induct: di,
                        cidx: dc,
                        ..
                    },
                ) => {
                    check(
                        sc == dc && Self::name(&self.src.names, *si, &mut self.dst.names) == *di,
                        "statement constructor metadata mismatch",
                    )?;
                    let target = self
                        .dst
                        .get(*di)
                        .cloned()
                        .ok_or("missing destination inductive")?;
                    self.definition(*si, &target)?;
                }
                (DeclKind::Recursor { .. }, DeclKind::Recursor { .. })
                | (DeclKind::Theorem, DeclKind::Theorem)
                | (DeclKind::Axiom, DeclKind::Axiom) => {}
                (DeclKind::Quot(a), DeclKind::Quot(b)) if a == b => {}
                _ => return Err("statement constant declaration kind mismatch".into()),
            }
            Ok(())
        })();
        self.active.remove(&name);
        if result.is_ok() {
            self.verified.insert(name);
        }
        result
    }
    fn name(src: &NameBank, id: NameId, dst: &mut NameBank) -> NameId {
        match name_view(src, id) {
            NameView::Anon => 0,
            NameView::Str(pre, s) => {
                let p = Self::name(src, pre, dst);
                intern_name_str(dst, p, s)
            }
            NameView::Num(pre, n) => {
                let p = Self::name(src, pre, dst);
                intern_name_num(dst, p, n)
            }
        }
    }

    fn level(&mut self, lid: LevelId, params: (&[NameId], &[NameId])) -> LevelId {
        match level_view(&self.src.levels, lid) {
            LevelView::Zero => LEVEL_ZERO,
            LevelView::Succ(u) => {
                let inner = self.level(u, params);
                intern_level_succ(&mut self.dst.levels, inner)
            }
            LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                let (a, b) = (self.level(a, params), self.level(b, params));
                if matches!(level_view(&self.src.levels, lid), LevelView::Max(..)) {
                    intern_level_max(&mut self.dst.levels, a, b)
                } else {
                    intern_level_imax(&mut self.dst.levels, a, b)
                }
            }
            LevelView::Param(p) => {
                let dp = params.0.iter().position(|&x| x == p).map_or_else(
                    || Self::name(&self.src.names, p, &mut self.dst.names),
                    |i| params.1[i],
                );
                intern_level_param(&mut self.dst.levels, dp)
            }
        }
    }

    pub(crate) fn expr(
        &mut self,
        eid: ExprId,
        params: (&[NameId], &[NameId]),
        memo: &mut HashMap<ExprId, ExprId>,
    ) -> Result<ExprId, String> {
        if let Some(&c) = memo.get(&eid) {
            return Ok(c);
        }
        let built = match self.src.exprs.kind(eid) {
            ExprKind::BVar(i) => self.dst.exprs.mk_bvar(i),
            ExprKind::FVar(f) => self.dst.exprs.mk_fvar(f),
            ExprKind::Sort(u) => {
                let du = self.level(u, params);
                self.dst.exprs.mk_sort(&self.dst.levels, du)
            }
            ExprKind::NatVal(nid) => self.dst.exprs.intern_nat(self.src.exprs.nat(nid).clone()),
            ExprKind::StrVal(sid) => self.dst.exprs.intern_str(self.src.exprs.string(sid)),
            ExprKind::Const(cname, sl) => {
                let dc = Self::name(&self.src.names, cname, &mut self.dst.names);
                let di = self.dst.get(dc).cloned().ok_or_else(|| {
                    format!(
                        "statement constant `{}` missing in solution environment",
                        format_name(&self.src.names, cname)
                    )
                })?;
                if !self.verified.contains(&cname) && !self.active.contains(&cname) {
                    self.definition(cname, &di)?;
                }
                let lvls: Vec<LevelId> = self
                    .src
                    .exprs
                    .level_slice(sl)
                    .iter()
                    .map(|&l| self.level(l, params))
                    .collect();
                self.dst.exprs.mk_const(&self.dst.levels, dc, &lvls)
            }
            ExprKind::App(a, b) | ExprKind::Lam(_, _, a, b) | ExprKind::Pi(_, _, a, b) => {
                let (a, b) = (self.expr(a, params, memo)?, self.expr(b, params, memo)?);
                match self.src.exprs.kind(eid) {
                    ExprKind::App(..) => self.dst.exprs.mk_app(a, b),
                    ExprKind::Lam(_, bi, _, _) => self.dst.exprs.mk_lam(0, bi, a, b),
                    _ => self
                        .dst
                        .exprs
                        .mk_pi(0, crate::expr::BinderInfo::Default, a, b),
                }
            }
            ExprKind::Let(_, t, v, b) => {
                let (dt, dv, db) = (
                    self.expr(t, params, memo)?,
                    self.expr(v, params, memo)?,
                    self.expr(b, params, memo)?,
                );
                self.dst.exprs.mk_let(0, dt, dv, db)
            }
            ExprKind::Proj(sn, idx, s) => {
                let dn = Self::name(&self.src.names, sn, &mut self.dst.names);
                let ds = self.expr(s, params, memo)?;
                self.dst.exprs.mk_proj(dn, idx, ds)
            }
        };
        memo.insert(eid, built);
        Ok(built)
    }
}
