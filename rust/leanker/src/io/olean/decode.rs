// SPDX-License-Identifier: BSD-2-Clause

//! Olean decode implementation.

use crate::io::olean::*;
use stria::FlatSet;

#[cfg(test)]
mod tests;

pub(crate) fn kerr(msg: impl Into<String>) -> KernelError {
    KernelError::new(None, msg)
}
pub(crate) fn ser_err(label: &str, err: flexser::Error) -> KernelError {
    kerr(format!("malformed .olean `{label}`: {err}"))
}
pub(crate) fn decode_binder_info(raw: u8) -> Result<BinderInfo, KernelError> {
    match raw {
        0 => Ok(BinderInfo::Default),
        1 => Ok(BinderInfo::Implicit),
        2 => Ok(BinderInfo::StrictImplicit),
        3 => Ok(BinderInfo::InstImplicit),
        other => Err(kerr(format!("invalid .olean BinderInfo tag {other}"))),
    }
}
pub(crate) fn olean_nat_to_lit(n: OleanNat) -> NatLit {
    match n {
        OleanNat::Small(v) => NatLit::Small(v),
        OleanNat::Big(limbs) => nat_from_u32_limbs(&limbs),
    }
}

pub(crate) fn intern_name_mut(
    label: &str,
    arch: &OleanArchive<'_>,
    names: &mut NameBank,
    cache: &mut FlatMap<u64, NameId>,
    root_ptr: u64,
) -> Result<NameId, KernelError> {
    pub(crate) enum Seg<'a> {
        Str(&'a str),
        Num(u64),
    }
    let root_key = arch.node_key(root_ptr).map_err(|e| ser_err(label, e))?;
    if let Some(&id) = cache.get(&root_key) {
        return Ok(id);
    }
    let mut chain: Vec<(u64, Seg<'_>)> = Vec::new();
    let mut cur_ptr = root_ptr;
    let mut base_id = ANON_NAME;
    loop {
        let key = arch.node_key(cur_ptr).map_err(|e| ser_err(label, e))?;
        if let Some(&id) = cache.get(&key) {
            base_id = id;
            break;
        }
        match arch
            .read_name_step(cur_ptr)
            .map_err(|e| ser_err(label, e))?
        {
            OleanNameStep::Anon => {
                cache.insert(key, ANON_NAME);
                break;
            }
            OleanNameStep::Str(pre, s) => {
                chain.push((key, Seg::Str(s)));
                cur_ptr = pre;
            }
            OleanNameStep::Num(pre, n) => {
                let v = n
                    .to_u64()
                    .ok_or_else(|| kerr(format!("oversized >64-bit Name.num in `{label}`")))?;
                chain.push((key, Seg::Num(v)));
                cur_ptr = pre;
            }
        }
        if chain.len() > 4096 {
            return Err(kerr(format!("cyclic Name chain in `{label}`")));
        }
    }
    for (key, seg) in chain.into_iter().rev() {
        base_id = match seg {
            Seg::Str(s) => intern_name_str(names, base_id, s),
            Seg::Num(v) => intern_name_num(names, base_id, v),
        };
        cache.insert(key, base_id);
    }
    Ok(base_id)
}

pub(crate) fn lookup_name_readonly(
    label: &str,
    mod_idx: u32,
    arch: &OleanArchive<'_>,
    names: &NameBank,
    cache: &mut FlatMap<(u32, u64), Option<NameId>>,
    root_ptr: u64,
) -> Result<Option<NameId>, KernelError> {
    pub(crate) enum Seg<'a> {
        Str(&'a str),
        Num(u64),
    }
    let root_key = arch.node_key(root_ptr).map_err(|e| ser_err(label, e))?;
    if let Some(&ans) = cache.get(&(mod_idx, root_key)) {
        return Ok(ans);
    }
    let mut chain: Vec<(u64, Seg<'_>)> = Vec::new();
    let mut cur_ptr = root_ptr;
    let mut base_opt = Some(ANON_NAME);
    loop {
        let key = arch.node_key(cur_ptr).map_err(|e| ser_err(label, e))?;
        if let Some(&ans) = cache.get(&(mod_idx, key)) {
            base_opt = ans;
            break;
        }
        match arch
            .read_name_step(cur_ptr)
            .map_err(|e| ser_err(label, e))?
        {
            OleanNameStep::Anon => {
                cache.insert((mod_idx, key), Some(ANON_NAME));
                break;
            }
            OleanNameStep::Str(pre, s) => {
                chain.push((key, Seg::Str(s)));
                cur_ptr = pre;
            }
            OleanNameStep::Num(pre, n) => {
                let Some(v) = n.to_u64() else {
                    base_opt = None;
                    break;
                };
                chain.push((key, Seg::Num(v)));
                cur_ptr = pre;
            }
        }
        if chain.len() > 4096 {
            return Err(kerr(format!("cyclic Name chain in `{label}`")));
        }
    }
    for (key, seg) in chain.into_iter().rev() {
        base_opt = base_opt.and_then(|pre| match seg {
            Seg::Str(s) => lookup_name_str(names, pre, s),
            Seg::Num(v) => lookup_name_num(names, pre, v),
        });
        cache.insert((mod_idx, key), base_opt);
    }
    Ok(base_opt)
}

pub(crate) trait OleanDecodeBackend {
    type Levels<'a>: LevelMut
    where
        Self: 'a;
    fn label(&self) -> &str;
    fn arch(&self) -> &OleanArchive<'_>;
    fn arenas_mut(&mut self) -> (Self::Levels<'_>, &mut ExprBank);
    fn level_cached(&self, key: u64) -> Option<LevelId>;
    fn cache_level(&mut self, key: u64, id: LevelId);
    fn expr_cached(&self, key: u64) -> Option<ExprId>;
    fn cache_expr(&mut self, key: u64, id: ExprId);
    fn resolve_level_param(&mut self, name_ptr: u64) -> Result<NameId, KernelError>;
    fn check_nat_lit(&self) -> Result<(), KernelError>;
    fn check_str_lit(&self) -> Result<(), KernelError>;
    fn resolve_const(&mut self, name_ptr: u64, num_levels: usize) -> Result<NameId, KernelError>;
    fn resolve_proj_struct(&mut self, name_ptr: u64) -> Result<NameId, KernelError>;
}

// Only ancestors awaiting a postorder visit are active. Queued siblings may
// share the same child; completed nodes are handled by the backend cache.
fn descend(
    stack: &mut Vec<(u64, bool)>,
    visiting: &mut FlatSet<u64>,
    key: u64,
    parent: u64,
    children: &[u64],
    label: &str,
) -> Result<(), KernelError> {
    if !visiting.insert(key) {
        return Err(kerr(format!(
            "malformed .olean `{label}`: cyclic syntax graph"
        )));
    }
    stack.push((parent, true));
    stack.extend(children.iter().rev().map(|&child| (child, false)));
    Ok(())
}

pub(crate) fn decode_level_dag(
    b: &mut impl OleanDecodeBackend,
    root_ptr: u64,
) -> Result<LevelId, KernelError> {
    let mut stack = vec![(root_ptr, false)];
    let mut visiting = FlatSet::new();
    while let Some((lp, post)) = stack.pop() {
        let key = b.arch().node_key(lp).map_err(|e| ser_err(b.label(), e))?;
        if b.level_cached(key).is_some() {
            continue;
        }
        let step = b
            .arch()
            .read_level_step(lp)
            .map_err(|e| ser_err(b.label(), e))?;
        if !post {
            match step {
                OleanLevelStep::Zero => b.cache_level(key, LEVEL_ZERO),
                OleanLevelStep::Param(np) => {
                    let pid = b.resolve_level_param(np)?;
                    let lid = intern_level_param(&mut b.arenas_mut().0, pid);
                    b.cache_level(key, lid);
                }
                OleanLevelStep::MVar(_) => {
                    return Err(kerr("universe metavariable in .olean"));
                }
                OleanLevelStep::Succ(u) => {
                    descend(&mut stack, &mut visiting, key, lp, &[u], b.label())?;
                }
                OleanLevelStep::Max(u, v) | OleanLevelStep::IMax(u, v) => {
                    descend(&mut stack, &mut visiting, key, lp, &[u, v], b.label())?;
                }
            }
        } else {
            visiting.remove(&key);
            let lid = match step {
                OleanLevelStep::Succ(u) => {
                    let uk = b.arch().node_key(u).map_err(|e| ser_err(b.label(), e))?;
                    let cu = b.level_cached(uk).expect("level child");
                    intern_level_succ(&mut b.arenas_mut().0, cu)
                }
                OleanLevelStep::Max(u, v) => {
                    let uk = b.arch().node_key(u).map_err(|e| ser_err(b.label(), e))?;
                    let vk = b.arch().node_key(v).map_err(|e| ser_err(b.label(), e))?;
                    let (cu, cv) = (
                        b.level_cached(uk).expect("lhs"),
                        b.level_cached(vk).expect("rhs"),
                    );
                    intern_level_max(&mut b.arenas_mut().0, cu, cv)
                }
                OleanLevelStep::IMax(u, v) => {
                    let uk = b.arch().node_key(u).map_err(|e| ser_err(b.label(), e))?;
                    let vk = b.arch().node_key(v).map_err(|e| ser_err(b.label(), e))?;
                    let (cu, cv) = (
                        b.level_cached(uk).expect("lhs"),
                        b.level_cached(vk).expect("rhs"),
                    );
                    intern_level_imax(&mut b.arenas_mut().0, cu, cv)
                }
                _ => unreachable!(),
            };
            b.cache_level(key, lid);
        }
    }
    let rk = b
        .arch()
        .node_key(root_ptr)
        .map_err(|e| ser_err(b.label(), e))?;
    Ok(b.level_cached(rk).expect("root level"))
}

pub(crate) fn decode_expr_dag(
    b: &mut impl OleanDecodeBackend,
    root_ptr: u64,
) -> Result<ExprId, KernelError> {
    let mut stack = vec![(root_ptr, false)];
    let mut visiting = FlatSet::new();
    while let Some((ep, post)) = stack.pop() {
        let key = b.arch().node_key(ep).map_err(|e| ser_err(b.label(), e))?;
        if b.expr_cached(key).is_some() {
            continue;
        }
        let step = b
            .arch()
            .read_expr_step(ep)
            .map_err(|e| ser_err(b.label(), e))?;
        if !post {
            match step {
                OleanExprStep::BVar(n) => {
                    let idx = n
                        .to_u32()
                        .map_err(|_| kerr("de Bruijn index exceeds u32 in .olean"))?;
                    let eid = b.arenas_mut().1.mk_bvar(idx);
                    b.cache_expr(key, eid);
                }
                OleanExprStep::FVar(_) => {
                    return Err(kerr("unexpected FVar in .olean expression"));
                }
                OleanExprStep::MVar(_) => {
                    return Err(kerr("unexpected MVar in .olean expression"));
                }
                OleanExprStep::NatVal(n) => {
                    b.check_nat_lit()?;
                    let eid = b.arenas_mut().1.intern_nat(olean_nat_to_lit(n));
                    b.cache_expr(key, eid);
                }
                OleanExprStep::StrVal(s) => {
                    b.check_str_lit()?;
                    let sr = s.to_owned();
                    let eid = b.arenas_mut().1.intern_str(&sr);
                    b.cache_expr(key, eid);
                }
                OleanExprStep::Sort(lp) => {
                    let u = decode_level_dag(b, lp)?;
                    let eid = {
                        let (levels, exprs) = b.arenas_mut();
                        exprs.mk_sort(&levels, u)
                    };
                    b.cache_expr(key, eid);
                }
                OleanExprStep::Const(np, us_ptr) => {
                    let mut lvl_ptrs = Vec::new();
                    b.arch()
                        .for_each_list(us_ptr, |lp| {
                            lvl_ptrs.push(lp);
                            Ok(())
                        })
                        .map_err(|e| ser_err(b.label(), e))?;
                    let mut us = Vec::with_capacity(lvl_ptrs.len());
                    for lp in lvl_ptrs {
                        us.push(decode_level_dag(b, lp)?);
                    }
                    let cname = b.resolve_const(np, us.len())?;
                    let eid = {
                        let (levels, exprs) = b.arenas_mut();
                        exprs.mk_const(&levels, cname, &us)
                    };
                    b.cache_expr(key, eid);
                }
                OleanExprStep::MData(inner) | OleanExprStep::Proj(_, _, inner) => {
                    descend(&mut stack, &mut visiting, key, ep, &[inner], b.label())?;
                }
                OleanExprStep::App(f, a)
                | OleanExprStep::Lam(_, f, a, _)
                | OleanExprStep::ForallE(_, f, a, _) => {
                    descend(&mut stack, &mut visiting, key, ep, &[f, a], b.label())?;
                }
                OleanExprStep::LetE(_, t, v, body, _) => {
                    descend(&mut stack, &mut visiting, key, ep, &[t, v, body], b.label())?;
                }
            }
        } else {
            visiting.remove(&key);
            let eid = match step {
                OleanExprStep::MData(inner) => {
                    let ik = b
                        .arch()
                        .node_key(inner)
                        .map_err(|e| ser_err(b.label(), e))?;
                    b.expr_cached(ik).expect("mdata child")
                }
                OleanExprStep::Proj(sn_ptr, idx_nat, inner) => {
                    let sname = b.resolve_proj_struct(sn_ptr)?;
                    let idx = idx_nat
                        .to_u32()
                        .map_err(|_| kerr("projection index exceeds u32"))?;
                    let ik = b
                        .arch()
                        .node_key(inner)
                        .map_err(|e| ser_err(b.label(), e))?;
                    let ie = b.expr_cached(ik).expect("proj child");
                    b.arenas_mut().1.mk_proj(sname, idx, ie)
                }
                OleanExprStep::App(f, a) => {
                    let fk = b.arch().node_key(f).map_err(|e| ser_err(b.label(), e))?;
                    let ak = b.arch().node_key(a).map_err(|e| ser_err(b.label(), e))?;
                    let (fe, ae) = (
                        b.expr_cached(fk).expect("fn"),
                        b.expr_cached(ak).expect("arg"),
                    );
                    b.arenas_mut().1.mk_app(fe, ae)
                }
                OleanExprStep::Lam(_, d, body, bi_raw) => {
                    let bi = decode_binder_info(bi_raw)?;
                    let dk = b.arch().node_key(d).map_err(|e| ser_err(b.label(), e))?;
                    let bk = b.arch().node_key(body).map_err(|e| ser_err(b.label(), e))?;
                    let (de, be) = (
                        b.expr_cached(dk).expect("dom"),
                        b.expr_cached(bk).expect("body"),
                    );
                    b.arenas_mut().1.mk_lam(ANON_NAME, bi, de, be)
                }
                OleanExprStep::ForallE(_, d, body, bi_raw) => {
                    let bi = decode_binder_info(bi_raw)?;
                    let dk = b.arch().node_key(d).map_err(|e| ser_err(b.label(), e))?;
                    let bk = b.arch().node_key(body).map_err(|e| ser_err(b.label(), e))?;
                    let (de, be) = (
                        b.expr_cached(dk).expect("dom"),
                        b.expr_cached(bk).expect("body"),
                    );
                    b.arenas_mut().1.mk_pi(ANON_NAME, bi, de, be)
                }
                OleanExprStep::LetE(_, t, v, body, _) => {
                    let tk = b.arch().node_key(t).map_err(|e| ser_err(b.label(), e))?;
                    let vk = b.arch().node_key(v).map_err(|e| ser_err(b.label(), e))?;
                    let bk = b.arch().node_key(body).map_err(|e| ser_err(b.label(), e))?;
                    let (te, ve, be) = (
                        b.expr_cached(tk).expect("ty"),
                        b.expr_cached(vk).expect("val"),
                        b.expr_cached(bk).expect("body"),
                    );
                    b.arenas_mut().1.mk_let(ANON_NAME, te, ve, be)
                }
                _ => unreachable!(),
            };
            b.cache_expr(key, eid);
        }
    }
    let rk = b
        .arch()
        .node_key(root_ptr)
        .map_err(|e| ser_err(b.label(), e))?;
    Ok(b.expr_cached(rk).expect("root expr"))
}
