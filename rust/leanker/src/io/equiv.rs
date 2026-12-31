// SPDX-License-Identifier: BSD-2-Clause

//! `comparator.json` statement equivalence, binary `.olean` equivalence, and axiom footprint auditor.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

use flexser::JsonCursor;

use crate::expr::{ExprId, ExprKind};
use crate::io::axioms::collect_expr_footprint;
use crate::io::cone::{AXIOM_OVERFLOW_BIT, ExtractedDecl, UNSAFE_OR_PARTIAL_BIT, load_ndjson_cone};
use crate::io::olean::decode_olean_path_decls;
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
    if roots.is_empty() {
        return Err(KernelError::new(
            None,
            "audit requires a nonempty target set",
        ));
    }
    roots.extend(cfg.permitted_axioms.iter().cloned());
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
            check(
                oracle.safety == Safety::Safe
                    && matches!(oracle.kind, DeclKind::Axiom | DeclKind::Theorem),
                "reference must be a safe proposition signature or theorem",
            )?;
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
        let Some(&mask) = const_axiom_masks.get(&name) else {
            report
                .violations
                .push(format!("{target}: checked proof footprint missing"));
            continue;
        };
        audit(target, &mut report.violations, || {
            check(
                mask & UNSAFE_OR_PARTIAL_BIT == 0,
                "transitively depends on a non-safe or partial declaration",
            )
        });
        let mut reached = Vec::new();
        if mask & AXIOM_OVERFLOW_BIT != 0
            || axiom_names.len() > 30
            || ((mask & !UNSAFE_OR_PARTIAL_BIT) >> axiom_names.len()) != 0
        {
            report
                .violations
                .push(format!("{target}: exact proof footprint unavailable"));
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
                    !matches!(ax.as_str(), "sorryAx" | "__lk.todoAx") && permitted.contains(ax),
                    &format!("transitively depends on unpermitted axiom `{ax}`"),
                )?;
                let reference = lookup(xfer.src, ax)?;
                check(
                    matches!(reference.kind, DeclKind::Axiom),
                    "permitted axiom missing from reference",
                )?;
                xfer.definition(reference.name, &lookup(xfer.dst, ax)?)
            });
        }
        reached.sort();
        report.axiom_footprints.insert(target.clone(), reached);
        if report.violations.len() == base {
            report.verified_theorems.push(target.clone());
        }
    }
    for target in &cfg.definition_names {
        audit(target, &mut report.violations, || {
            let expected = lookup(xfer.src, target)?;
            xfer.definition(expected.name, &lookup(xfer.dst, target)?)
        });
    }
    report.ok =
        report.violations.is_empty() && report.verified_theorems.len() == cfg.theorem_names.len();
    Ok(report)
}

/// Compares candidate declarations against binary `.olean` and withheld declaration bodies.
/// Candidate proof terms must be provided in the candidate environment's arenas; the
/// kernel's admitted theorem headers alone cannot certify equivalence of proof bodies.
pub fn audit_strict_olean_equivalence(
    solution_env: &mut Environment,
    oracle_oleans: &[PathBuf],
    withheld_oracles: &[ExtractedDecl],
    candidate_decls: &[ExtractedDecl],
) -> Result<OleanEquivReport, KernelError> {
    let mut report = OleanEquivReport::default();
    let candidates: HashMap<_, _> = candidate_decls.iter().map(|d| (d.info.name, d)).collect();
    if candidates.len() != candidate_decls.len() {
        return Err(KernelError::new(None, "duplicate candidate declaration"));
    }
    let candidate_bodies = retained_bodies(solution_env, candidate_decls, true);
    let mut binary = Vec::new();
    for path in oracle_oleans {
        binary.extend(
            decode_olean_path_decls(path, solution_env)?
                .into_iter()
                .map(|(info, value)| ExtractedDecl { info, value }),
        );
    }
    let oracle_bodies = retained_bodies(solution_env, binary.iter().chain(withheld_oracles), false);
    let mut seen = HashSet::new();
    for (is_binary, oracle) in binary
        .iter()
        .map(|d| (true, d))
        .chain(withheld_oracles.iter().map(|d| (false, d)))
    {
        let name = format_name(&solution_env.names, oracle.info.name);
        let result = audit(&name, &mut report.violations, || {
            check(
                seen.insert(oracle.info.name),
                "duplicate oracle declaration",
            )?;
            let admitted = lookup(solution_env, &name)?;
            let solution = candidates
                .get(&oracle.info.name)
                .ok_or("missing retained candidate declaration")?;
            check(
                solution.info.ty == admitted.ty
                    && solution.info.level_params == admitted.level_params,
                "candidate header differs from checked admission",
            )?;
            check(
                admitted.safety == Safety::Safe
                    && solution.info.safety == Safety::Safe
                    && oracle.info.safety == Safety::Safe,
                "non-safe declaration in strict comparison",
            )?;
            let theorem = match (&admitted.kind, &solution.info.kind, &oracle.info.kind) {
                (DeclKind::Theorem, DeclKind::Theorem, DeclKind::Theorem) => true,
                (DeclKind::Def { value, .. }, DeclKind::Def { .. }, DeclKind::Def { .. }) => {
                    check(
                        *value == solution.value,
                        "candidate body differs from checked admission",
                    )?;
                    false
                }
                _ => return Err("declaration kind mismatch in strict comparison".into()),
            };
            check(
                solution.info.level_params == oracle.info.level_params,
                "universe level_params mismatch",
            )?;
            let a = solution.value.ok_or("missing candidate body")?;
            let b = oracle.value.ok_or("missing oracle body")?;
            for (decl, body, bodies) in [
                (solution.info.ty, a, &candidate_bodies),
                (oracle.info.ty, b, &oracle_bodies),
            ] {
                check_body(solution_env, &admitted, decl, body, theorem)
                    .map_err(|e| e.to_string())?;
                let footprint = collect_expr_footprint(
                    solution_env,
                    &[decl, body],
                    bodies,
                    &mut HashMap::new(),
                );
                check(
                    !footprint.has_unsafe
                        && !footprint.has_todo
                        && !footprint.incomplete
                        && footprint.axioms.is_empty(),
                    "strict comparison encountered a prohibited proof footprint",
                )?;
            }
            Ok(DeclEquivCert {
                name: name.clone(),
                kind: if theorem { "theorem" } else { "def" }.into(),
                type_def_eq: def_eq_typed(solution_env, solution.info.ty, oracle.info.ty),
                value_def_eq: def_eq_typed(solution_env, a, b),
                type_alpha_eq: is_alpha_eq(solution_env, solution.info.ty, oracle.info.ty),
                value_alpha_eq: is_alpha_eq(solution_env, a, b),
                exact_expr_id_eq: a == b,
            })
        });
        if let Some(cert) = result {
            for (ok, msg) in [
                (cert.type_def_eq, "type differs from oracle"),
                (cert.value_def_eq, "body differs from oracle"),
            ] {
                audit(&name, &mut report.violations, || check(ok, msg));
            }
            if is_binary && cert.type_def_eq && cert.value_def_eq {
                report.verified_binary_olean_decls.push(name);
            }
            report.decl_certs.push(cert);
        }
    }
    report.ok = !report.decl_certs.is_empty() && report.violations.is_empty();
    Ok(report)
}

// An omitted or invalid dependency proof is not evidence of an empty footprint.
fn retained_bodies<'a>(
    env: &mut Environment,
    decls: impl IntoIterator<Item = &'a ExtractedDecl>,
    candidate: bool,
) -> HashMap<NameId, ExprId> {
    decls
        .into_iter()
        .filter_map(|d| {
            let theorem = matches!(d.info.kind, DeclKind::Theorem);
            if !theorem && !matches!(d.info.kind, DeclKind::Opaque) {
                return None;
            }
            let admitted = env.get(d.info.name)?.clone();
            let body = d.value?;
            if admitted.safety != Safety::Safe
                || d.info.safety != Safety::Safe
                || admitted.level_params != d.info.level_params
                || (theorem && !matches!(admitted.kind, DeclKind::Theorem))
                || (!theorem && !matches!(admitted.kind, DeclKind::Opaque))
                || (candidate && d.info.ty != admitted.ty)
                || check_body(env, &admitted, d.info.ty, body, theorem).is_err()
            {
                return None;
            }
            Some((d.info.name, body))
        })
        .collect()
}

fn check_body(
    env: &mut Environment,
    admitted: &ConstantInfo,
    ty: ExprId,
    body: ExprId,
    theorem: bool,
) -> Result<(), KernelError> {
    env.check_expr_wf(ty, &admitted.level_params, Safety::Safe)?;
    env.check_expr_wf(body, &admitted.level_params, Safety::Safe)?;
    env.with_tc(|tc| {
        tc.prepare_for_decl(admitted.order_id);
        tc.check_decl_body(ty, body, theorem)
    })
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
