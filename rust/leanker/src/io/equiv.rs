// SPDX-License-Identifier: BSD-2-Clause

//! `comparator.json` semantic statement equivalence, direct binary `.olean` equivalence,
//! and transitive axiom footprint auditor.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

use flexser::{Error as SerError, ErrorCode, JsonCursor};

use crate::env::{DeclKind, Environment, KernelError, NameArena, NameData, Safety};
use crate::expr::{ExprId, ExprKind};
use crate::io::lift::{
    AXIOM_OVERFLOW_BIT, ExtractedDecl, UNSAFE_OR_PARTIAL_BIT, load_ndjson_foundation_and_extract,
};
use crate::lang::CompiledDecl;
use crate::level::{LevelArena, LevelData, LevelId, NameId};
use crate::olean::decode_olean_path_decls;

/// Parsed `comparator.json` verification challenge specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComparatorConfig {
    /// Challenge specification module name (e.g. `"Challenge"`).
    pub challenge_module: String,
    /// Candidate solution module name (e.g. `"Main"`).
    pub solution_module: String,
    /// Target theorem names required to be proved with matching types.
    pub theorem_names: Vec<String>,
    /// Optional target definition names.
    pub definition_names: Vec<String>,
    /// Permitted axiom names (e.g. `["propext", "Quot.sound", "Classical.choice"]`).
    pub permitted_axioms: Vec<String>,
}

/// Complete outcome of a [`ComparatorConfig`] audit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditReport {
    /// `true` iff every target theorem/definition passed type equivalence and axiom gates.
    pub ok: bool,
    /// Names of verified target theorems.
    pub verified_theorems: Vec<String>,
    /// Exact transitive axiom list reached by each target theorem.
    pub axiom_footprints: BTreeMap<String, Vec<String>>,
    /// Human-readable violation messages (empty when `ok == true`).
    pub violations: Vec<String>,
}

/// Per-declaration strict equivalence certificate between Python `lk` and original Lean `.olean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclEquivCert {
    /// Canonical Lean declaration name.
    pub name: String,
    /// `"theorem"` or `"def"`.
    pub kind: String,
    /// `true` iff `TypeChecker::is_def_eq_typed(py.ty, lean.ty)` holds.
    pub type_def_eq: bool,
    /// `true` iff `TypeChecker::is_def_eq_typed(py.value, lean.value)` holds.
    pub value_def_eq: bool,
    /// `true` iff `py.ty` and `lean.ty` are structurally α-equivalent (ignoring binder names).
    pub type_alpha_eq: bool,
    /// `true` iff `py.value` and `lean.value` are structurally α-equivalent (ignoring binder names).
    pub value_alpha_eq: bool,
    /// `true` iff `py.value` and `lean.value` share the exact same hash-consed `ExprId`.
    pub exact_expr_id_eq: bool,
}

/// Summary of binary `.olean` + original Lean declaration strict equivalence checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OleanEquivReport {
    /// `true` iff all binary `.olean` declarations and all withheld Lean declarations matched.
    pub ok: bool,
    /// User-facing declarations directly verified against binary `.olean` files.
    pub verified_binary_olean_decls: Vec<String>,
    /// Per-declaration strict equivalence certificates against withheld original Lean terms.
    pub decl_certs: Vec<DeclEquivCert>,
    /// Violations encountered (empty when `ok == true`).
    pub violations: Vec<String>,
}

impl ComparatorConfig {
    /// Parses a `comparator.json` buffer using `flexser::JsonCursor`.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, KernelError> {
        let mut scratch = Vec::with_capacity(128);
        let mut cur = JsonCursor::new(bytes, &mut scratch);
        let mut cfg = Self {
            challenge_module: String::new(),
            solution_module: String::new(),
            theorem_names: Vec::new(),
            definition_names: Vec::new(),
            permitted_axioms: Vec::new(),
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
            "theorem_names" => c.read_array(|c2| {
                cfg.theorem_names.push(c2.read_str()?.as_str().to_owned());
                Ok(())
            }),
            "definition_names" => c.read_array(|c2| {
                cfg.definition_names
                    .push(c2.read_str()?.as_str().to_owned());
                Ok(())
            }),
            "permitted_axioms" => c.read_array(|c2| {
                cfg.permitted_axioms
                    .push(c2.read_str()?.as_str().to_owned());
                Ok(())
            }),
            _ => c.skip_value(),
        })
        .map_err(|se: SerError| {
            KernelError::new(
                None,
                format!(
                    "invalid comparator.json ({:?}): {se}",
                    ErrorCode::InvalidSyntax
                ),
            )
        })?;
        Ok(cfg)
    }
}

/// Audits `solution_env` against an independent `challenge.ndjson` oracle according to `cfg`,
/// verifying every transitive definition in the statement cone to prevent constant spoofing.
pub fn audit_against_challenge_ndjson(
    challenge_ndjson: &Path,
    solution_env: &mut Environment,
    axiom_names: &[String],
    const_axiom_masks: &HashMap<NameId, u32>,
    cfg: &ComparatorConfig,
) -> Result<AuditReport, KernelError> {
    let chal_bundle = load_ndjson_foundation_and_extract(challenge_ndjson, &[])?;
    let chal_env = &chal_bundle.env;

    let permitted: HashSet<&str> = cfg.permitted_axioms.iter().map(String::as_str).collect();
    let mut verified_consts: HashSet<NameId> = HashSet::new();
    let mut verified_theorems = Vec::new();
    let mut axiom_footprints = BTreeMap::new();
    let mut violations = Vec::new();

    for target in &cfg.theorem_names {
        let Some(chal_nid) = lookup_dotted(&chal_env.names, target) else {
            violations.push(format!("missing `{target}` in challenge environment"));
            continue;
        };
        let Some(chal_info) = chal_env.get(chal_nid) else {
            violations.push(format!(
                "missing `{target}` constant in challenge environment"
            ));
            continue;
        };

        let Some(sol_nid) = lookup_dotted(&solution_env.names, target) else {
            violations.push(format!("missing `{target}` in Python-compiled solution"));
            continue;
        };
        let Some(sol_info) = solution_env.get(sol_nid).cloned() else {
            violations.push(format!(
                "missing `{target}` constant in Python-compiled solution"
            ));
            continue;
        };

        if !matches!(sol_info.kind, DeclKind::Theorem) || sol_info.safety != Safety::Safe {
            violations.push(format!(
                "`{target}` must be a safe proven Theorem (not Axiom/Opaque)"
            ));
            continue;
        }
        if chal_info.level_params.len() != sol_info.level_params.len() {
            violations.push(format!("`{target}` universe parameter arity mismatch"));
            continue;
        }

        let mut xfer_cache = HashMap::new();
        let chal_ty_in_sol = match transfer_expr(
            chal_env,
            chal_info.ty,
            &chal_info.level_params,
            solution_env,
            &sol_info.level_params,
            &mut xfer_cache,
            &mut verified_consts,
        ) {
            Ok(e) => e,
            Err(msg) => {
                violations.push(format!("`{target}` statement transfer failed: {msg}"));
                continue;
            }
        };

        let def_eq_ok = fast_is_def_eq_typed(solution_env, chal_ty_in_sol, sol_info.ty);
        if !def_eq_ok {
            violations.push(format!(
                "`{target}` type in Python solution is NOT definitionally equal to Challenge statement"
            ));
            continue;
        }

        let mask = const_axiom_masks.get(&sol_nid).copied().unwrap_or(0);
        if (mask & UNSAFE_OR_PARTIAL_BIT) != 0 {
            violations.push(format!(
                "`{target}` transitively depends on an non-safe or partial declaration"
            ));
        }
        if (mask & AXIOM_OVERFLOW_BIT) != 0 {
            violations.push(format!(
                "`{target}` transitively depends on overflow unpermitted axioms"
            ));
        }

        let mut reached = Vec::new();
        for (bit_idx, ax_name) in axiom_names.iter().enumerate() {
            if ((mask >> bit_idx) & 1) != 0 {
                if ax_name == "sorryAx" {
                    violations.push(format!("`{target}` transitively depends on `sorryAx`!"));
                } else if !permitted.contains(ax_name.as_str()) {
                    violations.push(format!(
                        "`{target}` transitively depends on unpermitted axiom `{ax_name}`"
                    ));
                }
                reached.push(ax_name.clone());
            }
        }
        reached.sort();
        let passed_this = !violations.iter().any(|v| v.contains(target));
        axiom_footprints.insert(target.clone(), reached);
        if passed_this {
            verified_theorems.push(target.clone());
        }
    }

    Ok(AuditReport {
        ok: violations.is_empty() && verified_theorems.len() == cfg.theorem_names.len(),
        verified_theorems,
        axiom_footprints,
        violations,
    })
}

/// Verifies strict kernel equivalence of Python-compiled declarations against:
/// 1. Real Lean 4.35+ binary `.olean` modules (`oracle_oleans`, decoded via `flexser::OleanArchive`), and
/// 2. Withheld original Lean declarations (`withheld_oracles`, checking both `.ty` and `.value`!).
pub fn audit_strict_olean_equivalence(
    solution_env: &mut Environment,
    oracle_oleans: &[PathBuf],
    withheld_oracles: &[ExtractedDecl],
    compiled_decls: &[CompiledDecl],
) -> Result<OleanEquivReport, KernelError> {
    let mut violations = Vec::new();
    let mut verified_binary_olean_decls = Vec::new();

    for olean_path in oracle_oleans {
        let decoded = decode_olean_path_decls(olean_path, solution_env)?;
        for (olean_info, olean_val_opt) in decoded {
            let dname = solution_env.names.display(olean_info.name);
            if is_internal_aux_name(&dname) {
                continue;
            }
            let Some(sol_info) = solution_env.get(olean_info.name).cloned() else {
                violations.push(format!(
                    "binary .olean declaration `{dname}` missing in Python-compiled environment"
                ));
                continue;
            };
            if sol_info.safety != Safety::Safe || olean_info.safety != Safety::Safe {
                violations.push(format!("non-safe declaration `{dname}` in .olean check"));
                continue;
            }
            if sol_info.level_params != olean_info.level_params {
                violations.push(format!(
                    "universe level_params mismatch on `{dname}` vs binary .olean"
                ));
                continue;
            }
            let ty_ok = fast_is_def_eq_typed(solution_env, sol_info.ty, olean_info.ty);
            if !ty_ok {
                violations.push(format!(
                    "`{dname}` type differs from binary `{}`",
                    olean_path.display()
                ));
                continue;
            }
            match (&olean_info.kind, &sol_info.kind) {
                (
                    DeclKind::Def { .. },
                    DeclKind::Def {
                        value: Some(sol_val),
                        ..
                    },
                ) => {
                    let Some(olean_val) = olean_val_opt else {
                        violations.push(format!("missing .olean def body for `{dname}`"));
                        continue;
                    };
                    if !fast_is_def_eq_typed(solution_env, *sol_val, olean_val) {
                        violations.push(format!(
                            "`{dname}` definition body differs from binary `{}`",
                            olean_path.display()
                        ));
                        continue;
                    }
                }
                (DeclKind::Theorem, DeclKind::Theorem) => {}
                _ => {
                    violations.push(format!(
                        "`{dname}` declaration kind mismatch vs binary `{}`",
                        olean_path.display()
                    ));
                    continue;
                }
            }
            verified_binary_olean_decls.push(dname);
        }
    }

    let mut py_by_name: HashMap<NameId, &CompiledDecl> = HashMap::new();
    for cd in compiled_decls {
        py_by_name.insert(cd.name, cd);
    }

    let mut decl_certs = Vec::with_capacity(withheld_oracles.len());
    for orig in withheld_oracles {
        let dname = solution_env.names.display(orig.info.name);
        let Some(py) = py_by_name.get(&orig.info.name) else {
            violations.push(format!(
                "withheld Lean declaration `{dname}` was not compiled from Python"
            ));
            continue;
        };
        let orig_is_thm = matches!(orig.info.kind, DeclKind::Theorem);
        if orig_is_thm != py.is_theorem {
            violations.push(format!(
                "`{dname}` kind mismatch (Lean theorem={orig_is_thm}, Python theorem={})",
                py.is_theorem
            ));
        }
        if orig.info.level_params != py.level_params {
            violations.push(format!("`{dname}` level_params mismatch vs original Lean"));
        }

        let type_def_eq = fast_is_def_eq_typed(solution_env, py.ty, orig.info.ty);
        if !type_def_eq {
            violations.push(format!(
                "`{dname}` Python type is NOT definitionally equal to original Lean type"
            ));
        }

        let value_def_eq = match orig.value {
            Some(ov) => fast_is_def_eq_typed(solution_env, py.value, ov),
            None => false,
        };
        if !value_def_eq {
            violations.push(format!(
                "`{dname}` Python body/proof term is NOT definitionally equal to original Lean term"
            ));
        }

        let type_alpha_eq = is_alpha_eq(solution_env, py.ty, orig.info.ty);
        let value_alpha_eq = orig
            .value
            .is_some_and(|ov| is_alpha_eq(solution_env, py.value, ov));
        let exact_expr_id_eq = orig.value == Some(py.value);

        decl_certs.push(DeclEquivCert {
            name: dname,
            kind: if py.is_theorem {
                "theorem".to_owned()
            } else {
                "def".to_owned()
            },
            type_def_eq,
            value_def_eq,
            type_alpha_eq,
            value_alpha_eq,
            exact_expr_id_eq,
        });
    }

    Ok(OleanEquivReport {
        ok: violations.is_empty(),
        verified_binary_olean_decls,
        decl_certs,
        violations,
    })
}

fn is_internal_aux_name(s: &str) -> bool {
    s.contains("._proof_") || s.contains("._@.") || s.starts_with("_private.")
}

fn fast_is_def_eq_typed(env: &mut Environment, a: ExprId, b: ExprId) -> bool {
    if a == b {
        return true;
    }
    env.with_tc(|tc| tc.is_def_eq_typed(a, b)).unwrap_or(false)
}

/// Checks binder-name-agnostic structural α-equivalence over hash-consed [`ExprId`] DAGs.
pub fn is_alpha_eq(env: &Environment, a: ExprId, b: ExprId) -> bool {
    let mut seen: HashSet<(ExprId, ExprId)> = HashSet::new();
    let mut stack = vec![(a, b)];
    while let Some((x, y)) = stack.pop() {
        if x == y || !seen.insert((x, y)) {
            continue;
        }
        let kx = env.exprs.kind(x);
        let ky = env.exprs.kind(y);
        match (kx, ky) {
            (ExprKind::BVar(i), ExprKind::BVar(j)) if i == j => {}
            (ExprKind::FVar(i), ExprKind::FVar(j)) if i == j => {}
            (ExprKind::Sort(u), ExprKind::Sort(v)) if u == v => {}
            (ExprKind::NatVal(i), ExprKind::NatVal(j)) if i == j => {}
            (ExprKind::StrVal(i), ExprKind::StrVal(j)) if i == j => {}
            (ExprKind::Const(n1, s1), ExprKind::Const(n2, s2))
                if n1 == n2 && env.exprs.level_slice(s1) == env.exprs.level_slice(s2) => {}
            (ExprKind::App(f1, a1), ExprKind::App(f2, a2)) => {
                stack.push((f1, f2));
                stack.push((a1, a2));
            }
            (ExprKind::Lam(_, bi1, d1, b1), ExprKind::Lam(_, bi2, d2, b2))
            | (ExprKind::Pi(_, bi1, d1, b1), ExprKind::Pi(_, bi2, d2, b2))
                if bi1 == bi2 =>
            {
                stack.push((d1, d2));
                stack.push((b1, b2));
            }
            (ExprKind::Let(_, t1, v1, b1), ExprKind::Let(_, t2, v2, b2)) => {
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
            }
            (ExprKind::Proj(n1, i1, s1), ExprKind::Proj(n2, i2, s2)) if n1 == n2 && i1 == i2 => {
                stack.push((s1, s2));
            }
            _ => return false,
        }
    }
    true
}

fn lookup_dotted(names: &NameArena, dotted: &str) -> Option<NameId> {
    let mut cur = 0;
    for part in dotted.split('.') {
        cur = if let Ok(n) = part.parse::<u64>()
            && let Some(id) = names.lookup_num(cur, n)
        {
            id
        } else {
            names.lookup_str(cur, part)?
        };
    }
    Some(cur)
}

fn transfer_name(src: &NameArena, id: NameId, dst: &mut NameArena) -> NameId {
    match src.get(id) {
        NameData::Anon => 0,
        NameData::Str(pre, s) => {
            let p = transfer_name(src, *pre, dst);
            dst.mk_str(p, s)
        }
        NameData::Num(pre, n) => {
            let p = transfer_name(src, *pre, dst);
            dst.mk_num(p, *n)
        }
    }
}

fn transfer_level(
    src_env: &Environment,
    lid: LevelId,
    src_lparams: &[NameId],
    dst_env: &mut Environment,
    dst_lparams: &[NameId],
) -> LevelId {
    match src_env.levels.get(lid) {
        LevelData::Zero => LevelArena::ZERO,
        LevelData::Succ(u) => {
            let inner = transfer_level(src_env, u, src_lparams, dst_env, dst_lparams);
            dst_env.levels.mk_succ(inner)
        }
        LevelData::Max(a, b) => {
            let la = transfer_level(src_env, a, src_lparams, dst_env, dst_lparams);
            let lb = transfer_level(src_env, b, src_lparams, dst_env, dst_lparams);
            dst_env.levels.mk_max(la, lb)
        }
        LevelData::IMax(a, b) => {
            let la = transfer_level(src_env, a, src_lparams, dst_env, dst_lparams);
            let lb = transfer_level(src_env, b, src_lparams, dst_env, dst_lparams);
            dst_env.levels.mk_imax(la, lb)
        }
        LevelData::Param(p) => {
            if let Some(pos) = src_lparams.iter().position(|&x| x == p) {
                dst_env.levels.mk_param(dst_lparams[pos])
            } else {
                let dp = transfer_name(&src_env.names, p, &mut dst_env.names);
                dst_env.levels.mk_param(dp)
            }
        }
    }
}

fn transfer_expr(
    src_env: &Environment,
    eid: ExprId,
    src_lp: &[NameId],
    dst_env: &mut Environment,
    dst_lp: &[NameId],
    cache: &mut HashMap<ExprId, ExprId>,
    verified_consts: &mut HashSet<NameId>,
) -> Result<ExprId, String> {
    if let Some(&cached) = cache.get(&eid) {
        return Ok(cached);
    }
    let built = match src_env.exprs.kind(eid) {
        ExprKind::BVar(i) => dst_env.exprs.mk_bvar(i),
        ExprKind::FVar(f) => dst_env.exprs.mk_fvar(f),
        ExprKind::Sort(u) => {
            let du = transfer_level(src_env, u, src_lp, dst_env, dst_lp);
            dst_env.exprs.mk_sort(&dst_env.levels, du)
        }
        ExprKind::Const(cname, sl) => {
            let dc = transfer_name(&src_env.names, cname, &mut dst_env.names);
            let Some(dst_info) = dst_env.get(dc).cloned() else {
                return Err(format!(
                    "statement constant `{}` missing in solution environment",
                    src_env.names.display(cname)
                ));
            };
            if verified_consts.insert(cname)
                && let Some(src_info) = src_env.get(cname)
                && let DeclKind::Def {
                    value: Some(src_val),
                    ..
                } = src_info.kind
            {
                let DeclKind::Def {
                    value: Some(dst_val),
                    ..
                } = dst_info.kind
                else {
                    return Err(format!(
                        "statement definition `{}` replaced by non-definition in solution",
                        src_env.names.display(cname)
                    ));
                };
                if src_info.level_params.len() != dst_info.level_params.len() {
                    return Err(format!(
                        "statement definition `{}` level arity mismatch",
                        src_env.names.display(cname)
                    ));
                }
                let mut sub_cache = HashMap::new();
                let xfer_val = transfer_expr(
                    src_env,
                    src_val,
                    &src_info.level_params,
                    dst_env,
                    &dst_info.level_params,
                    &mut sub_cache,
                    verified_consts,
                )?;
                if !fast_is_def_eq_typed(dst_env, xfer_val, dst_val) {
                    return Err(format!(
                        "statement definition `{}` body differs from Challenge oracle",
                        src_env.names.display(cname)
                    ));
                }
            }
            let lvls: Vec<LevelId> = src_env
                .exprs
                .level_slice(sl)
                .iter()
                .map(|&l| transfer_level(src_env, l, src_lp, dst_env, dst_lp))
                .collect();
            dst_env.exprs.mk_const(&dst_env.levels, dc, &lvls)
        }
        ExprKind::App(f, a) => {
            let df = transfer_expr(src_env, f, src_lp, dst_env, dst_lp, cache, verified_consts)?;
            let da = transfer_expr(src_env, a, src_lp, dst_env, dst_lp, cache, verified_consts)?;
            dst_env.exprs.mk_app(df, da)
        }
        ExprKind::Lam(n, bi, dom, body) => {
            let dn = transfer_name(&src_env.names, n, &mut dst_env.names);
            let dd = transfer_expr(
                src_env,
                dom,
                src_lp,
                dst_env,
                dst_lp,
                cache,
                verified_consts,
            )?;
            let db = transfer_expr(
                src_env,
                body,
                src_lp,
                dst_env,
                dst_lp,
                cache,
                verified_consts,
            )?;
            dst_env.exprs.mk_lam(dn, bi, dd, db)
        }
        ExprKind::Pi(n, bi, dom, body) => {
            let dn = transfer_name(&src_env.names, n, &mut dst_env.names);
            let dd = transfer_expr(
                src_env,
                dom,
                src_lp,
                dst_env,
                dst_lp,
                cache,
                verified_consts,
            )?;
            let db = transfer_expr(
                src_env,
                body,
                src_lp,
                dst_env,
                dst_lp,
                cache,
                verified_consts,
            )?;
            dst_env.exprs.mk_pi(dn, bi, dd, db)
        }
        ExprKind::Let(n, ty, val, body) => {
            let dn = transfer_name(&src_env.names, n, &mut dst_env.names);
            let dt = transfer_expr(src_env, ty, src_lp, dst_env, dst_lp, cache, verified_consts)?;
            let dv = transfer_expr(
                src_env,
                val,
                src_lp,
                dst_env,
                dst_lp,
                cache,
                verified_consts,
            )?;
            let db = transfer_expr(
                src_env,
                body,
                src_lp,
                dst_env,
                dst_lp,
                cache,
                verified_consts,
            )?;
            dst_env.exprs.mk_let(dn, dt, dv, db)
        }
        ExprKind::NatVal(nid) => {
            let nl = src_env.exprs.nat(nid).clone();
            dst_env.exprs.intern_nat(nl)
        }
        ExprKind::StrVal(sid) => {
            let s = src_env.exprs.string(sid);
            dst_env.exprs.intern_str(s)
        }
        ExprKind::Proj(sname, idx, s) => {
            let dn = transfer_name(&src_env.names, sname, &mut dst_env.names);
            let ds = transfer_expr(src_env, s, src_lp, dst_env, dst_lp, cache, verified_consts)?;
            dst_env.exprs.mk_proj(dn, idx, ds)
        }
        ExprKind::Subst(_, _) => return Err("unexpected Subst in challenge statement".into()),
    };
    cache.insert(eid, built);
    Ok(built)
}
