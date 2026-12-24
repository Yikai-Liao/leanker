// SPDX-License-Identifier: BSD-2-Clause

//! Olean deps implementation.

use crate::io::olean::*;

#[allow(
    clippy::too_many_arguments,
    reason = "module-wide summary and stamp maps avoid per-unit allocations"
)]
pub(crate) fn scan_local_deps_expr(
    label: &str,
    mod_idx: u32,
    arch: &OleanArchive<'_>,
    names: &NameBank,
    const_to_unit: &FlatMap<NameId, u32>,
    name_cache: &mut FlatMap<(u32, u64), Option<NameId>>,
    summaries: &mut FlatMap<u64, DepSummary>,
    visit_stamp: &mut FlatMap<u64, u32>,
    cur_unit: u32,
    stamp_id: u32,
    root_ptr: u64,
    out_deps: &mut Vec<u32>,
) -> Result<(), KernelError> {
    let mut emit = |target: u32| {
        if target != cur_unit && !out_deps.contains(&target) {
            out_deps.push(target);
        }
    };
    let mut stack: Vec<(u64, bool)> = vec![(root_ptr, false)];
    while let Some((ep, post)) = stack.pop() {
        let key = arch.node_key(ep).map_err(|e| ser_err(label, e))?;
        if !post {
            if let Some(&sum) = summaries.get(&key) {
                match sum {
                    DepSummary::Empty => continue,
                    DepSummary::One(a) => {
                        emit(a);
                        continue;
                    }
                    DepSummary::Two(a, b) => {
                        emit(a);
                        emit(b);
                        continue;
                    }
                    DepSummary::Many => {
                        if visit_stamp.get(&key) == Some(&stamp_id) {
                            continue;
                        }
                        visit_stamp.insert(key, stamp_id);
                        match arch.read_expr_step(ep).map_err(|e| ser_err(label, e))? {
                            OleanExprStep::App(f, a)
                            | OleanExprStep::Lam(_, f, a, _)
                            | OleanExprStep::ForallE(_, f, a, _) => {
                                stack.push((a, false));
                                stack.push((f, false));
                            }
                            OleanExprStep::LetE(_, t, v, b, _) => {
                                stack.push((b, false));
                                stack.push((v, false));
                                stack.push((t, false));
                            }
                            OleanExprStep::MData(inner) => stack.push((inner, false)),
                            OleanExprStep::Proj(sn_ptr, _, inner) => {
                                if let Some(sn) = lookup_name_readonly(
                                    label, mod_idx, arch, names, name_cache, sn_ptr,
                                )? && let Some(&v) = const_to_unit.get(&sn)
                                {
                                    emit(v);
                                }
                                stack.push((inner, false));
                            }
                            _ => {}
                        }
                        continue;
                    }
                }
            }
            if visit_stamp.get(&key) == Some(&stamp_id) {
                continue;
            }
            visit_stamp.insert(key, stamp_id);
            match arch.read_expr_step(ep).map_err(|e| ser_err(label, e))? {
                OleanExprStep::BVar(_)
                | OleanExprStep::FVar(_)
                | OleanExprStep::MVar(_)
                | OleanExprStep::Sort(_)
                | OleanExprStep::NatVal(_)
                | OleanExprStep::StrVal(_) => {
                    summaries.insert(key, DepSummary::Empty);
                }
                OleanExprStep::Const(np, _) => {
                    let sum = if let Some(cn) =
                        lookup_name_readonly(label, mod_idx, arch, names, name_cache, np)?
                        && let Some(&v) = const_to_unit.get(&cn)
                    {
                        emit(v);
                        DepSummary::One(v)
                    } else {
                        DepSummary::Empty
                    };
                    summaries.insert(key, sum);
                }
                OleanExprStep::MData(inner) | OleanExprStep::Proj(_, _, inner) => {
                    stack.push((ep, true));
                    stack.push((inner, false));
                }
                OleanExprStep::App(f, a)
                | OleanExprStep::Lam(_, f, a, _)
                | OleanExprStep::ForallE(_, f, a, _) => {
                    stack.push((ep, true));
                    stack.push((a, false));
                    stack.push((f, false));
                }
                OleanExprStep::LetE(_, t, v, b, _) => {
                    stack.push((ep, true));
                    stack.push((b, false));
                    stack.push((v, false));
                    stack.push((t, false));
                }
            }
        } else {
            let csum =
                |p: u64, sums: &FlatMap<u64, DepSummary>| -> Result<DepSummary, KernelError> {
                    let ck = arch.node_key(p).map_err(|e| ser_err(label, e))?;
                    Ok(sums.get(&ck).copied().unwrap_or(DepSummary::Many))
                };
            let sum = match arch.read_expr_step(ep).map_err(|e| ser_err(label, e))? {
                OleanExprStep::MData(inner) => csum(inner, summaries)?,
                OleanExprStep::Proj(sn_ptr, _, inner) => {
                    let mut s = csum(inner, summaries)?;
                    if let Some(sn) =
                        lookup_name_readonly(label, mod_idx, arch, names, name_cache, sn_ptr)?
                        && let Some(&v) = const_to_unit.get(&sn)
                    {
                        emit(v);
                        s = s.merge(DepSummary::One(v));
                    }
                    s
                }
                OleanExprStep::App(f, a)
                | OleanExprStep::Lam(_, f, a, _)
                | OleanExprStep::ForallE(_, f, a, _) => {
                    csum(f, summaries)?.merge(csum(a, summaries)?)
                }
                OleanExprStep::LetE(_, t, v, b, _) => csum(t, summaries)?
                    .merge(csum(v, summaries)?)
                    .merge(csum(b, summaries)?),
                _ => DepSummary::Empty,
            };
            summaries.insert(key, sum);
        }
    }
    Ok(())
}

pub(crate) fn tarjan_scc(adj: &[Vec<u32>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let (mut index, mut lowlink, mut on_stack) = (vec![u32::MAX; n], vec![0u32; n], vec![false; n]);
    let (mut tstack, mut cstack, mut next_idx, mut sccs) =
        (Vec::new(), Vec::new(), 0u32, Vec::new());
    for start in 0..n {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_idx;
        lowlink[start] = next_idx;
        next_idx += 1;
        on_stack[start] = true;
        tstack.push(start);
        cstack.push((start, 0usize));
        while let Some((v, ei)) = cstack.pop() {
            if ei < adj[v].len() {
                cstack.push((v, ei + 1));
                let w = adj[v][ei] as usize;
                if index[w] == u32::MAX {
                    index[w] = next_idx;
                    lowlink[w] = next_idx;
                    next_idx += 1;
                    on_stack[w] = true;
                    tstack.push(w);
                    cstack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(index[w]);
                }
            } else {
                if lowlink[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = tstack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
                if let Some(&(parent, _)) = cstack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
            }
        }
    }
    sccs
}
