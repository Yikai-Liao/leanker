// SPDX-License-Identifier: BSD-2-Clause

use flexser::{Error as SerError, ErrorCode, JsonCursor};

use super::core::{get_ie_mask, lift_err, read_u32_pair, set_ax_mask};
use super::{AXIOM_OVERFLOW_BIT, RawDeclRec, UNSAFE_OR_PARTIAL_BIT, res_level, res_name};
use crate::io::cone_scan::{CONST_REF_TAG, LET_EXTRA_TAG, NONE_IE};
use crate::io::lift_parse::{parse_raw_ind_group, parse_raw_scalar_decl};
use crate::syntax::theory::{KernelError, Safety};
use crate::syntax::{
    LEVEL_ZERO, LevelBank, LevelId, NameBank, NameId, format_name, intern_level_imax,
    intern_level_max, intern_level_param, intern_level_succ, intern_name_num, intern_name_str,
};

pub(super) struct Pass1State<'a> {
    pub(super) names: &'a mut NameBank,
    pub(super) levels: &'a mut LevelBank,
    pub(super) name_map: &'a mut Vec<NameId>,
    pub(super) level_map: &'a mut Vec<LevelId>,
    pub(super) ie_edges: &'a mut Vec<[u32; 2]>,
    pub(super) let_extra: &'a mut Vec<[u32; 2]>,
    pub(super) ie_ax_mask: &'a mut Vec<u32>,
    pub(super) axiom_names: &'a mut Vec<String>,
    pub(super) ax_masks: &'a mut Vec<u32>,
    pub(super) raw_decls: &'a mut Vec<RawDeclRec>,
}

pub(super) fn pass1_record(
    cur: &mut JsonCursor<'_, '_>,
    st: &mut Pass1State<'_>,
) -> Result<(), KernelError> {
    let Pass1State {
        names,
        levels,
        name_map,
        level_map,
        ie_edges,
        let_extra,
        ie_ax_mask,
        axiom_names,
        ax_masks,
        raw_decls,
    } = st;
    let mut rec_in: Option<usize> = None;
    let mut name_str: Option<(u64, String)> = None;
    let mut name_num: Option<(u64, u64)> = None;
    let mut rec_il: Option<usize> = None;
    let mut lvl_succ: Option<u64> = None;
    let mut lvl_param: Option<u64> = None;
    let mut lvl_max: Option<(u32, u32)> = None;
    let mut lvl_imax: Option<(u32, u32)> = None;
    let mut rec_ie: Option<usize> = None;
    let mut edge = [NONE_IE, NONE_IE];
    let mut mask = 0u32;
    let mut inner_err: Option<KernelError> = None;

    let sres = cur.read_object(|key, c| match key {
        "meta" => c.skip_value(),
        "in" => {
            rec_in = Some(c.read_u64()? as usize);
            Ok(())
        }
        "str" => {
            let (mut pre, mut s) = (None, None);
            c.read_object(|k2, c2| match k2 {
                "pre" => {
                    pre = Some(c2.read_u64()?);
                    Ok(())
                }
                "str" => {
                    s = Some(c2.read_str()?.as_str().to_owned());
                    Ok(())
                }
                _ => c2.skip_value(),
            })?;
            name_str = Some((pre.unwrap_or(0), s.unwrap_or_default()));
            Ok(())
        }
        "num" => {
            let (mut pre, mut num) = (None, None);
            c.read_object(|k2, c2| match k2 {
                "pre" => {
                    pre = Some(c2.read_u64()?);
                    Ok(())
                }
                "i" => {
                    num = Some(c2.read_u64()?);
                    Ok(())
                }
                _ => c2.skip_value(),
            })?;
            name_num = Some((pre.unwrap_or(0), num.unwrap_or(0)));
            Ok(())
        }
        "il" => {
            rec_il = Some(c.read_u64()? as usize);
            Ok(())
        }
        "succ" => {
            lvl_succ = Some(c.read_u64()?);
            Ok(())
        }
        "param" => {
            lvl_param = Some(c.read_u64()?);
            Ok(())
        }
        "max" => {
            lvl_max = Some(read_u32_pair(c)?);
            Ok(())
        }
        "imax" => {
            lvl_imax = Some(read_u32_pair(c)?);
            Ok(())
        }
        "ie" => {
            rec_ie = Some(c.read_u64()? as usize);
            Ok(())
        }
        "bvar" | "sort" | "natVal" | "strVal" => c.skip_value(),
        "const" => c.read_object(|k2, c2| match k2 {
            "name" => {
                let raw_n = c2.read_u64()?;
                if let Ok(nid) = res_name(name_map, raw_n) {
                    edge[0] = CONST_REF_TAG | nid;
                    mask |= ax_masks.get(nid as usize).copied().unwrap_or(0);
                }
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "app" => c.read_object(|k2, c2| match k2 {
            "fn" => {
                let f = c2.read_u32()?;
                edge[0] = f;
                mask |= get_ie_mask(ie_ax_mask, f);
                Ok(())
            }
            "arg" => {
                let a = c2.read_u32()?;
                edge[1] = a;
                mask |= get_ie_mask(ie_ax_mask, a);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "lam" | "forallE" => c.read_object(|k2, c2| match k2 {
            "type" => {
                let t = c2.read_u32()?;
                edge[0] = t;
                mask |= get_ie_mask(ie_ax_mask, t);
                Ok(())
            }
            "body" => {
                let b = c2.read_u32()?;
                edge[1] = b;
                mask |= get_ie_mask(ie_ax_mask, b);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "letE" => {
            let (mut t, mut v, mut b) = (NONE_IE, NONE_IE, NONE_IE);
            c.read_object(|k2, c2| match k2 {
                "type" => {
                    t = c2.read_u32()?;
                    Ok(())
                }
                "value" => {
                    v = c2.read_u32()?;
                    Ok(())
                }
                "body" => {
                    b = c2.read_u32()?;
                    Ok(())
                }
                _ => c2.skip_value(),
            })?;
            mask |= get_ie_mask(ie_ax_mask, t)
                | get_ie_mask(ie_ax_mask, v)
                | get_ie_mask(ie_ax_mask, b);
            let idx = let_extra.len() as u32;
            let_extra.push([v, b]);
            edge = [t, LET_EXTRA_TAG | idx];
            Ok(())
        }
        "proj" => c.read_object(|k2, c2| match k2 {
            "typeName" => {
                let raw_n = c2.read_u64()?;
                if let Ok(nid) = res_name(name_map, raw_n) {
                    edge[1] = CONST_REF_TAG | nid;
                    mask |= ax_masks.get(nid as usize).copied().unwrap_or(0);
                }
                Ok(())
            }
            "struct" => {
                let s = c2.read_u32()?;
                edge[0] = s;
                mask |= get_ie_mask(ie_ax_mask, s);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "mdata" => c.read_object(|k2, c2| match k2 {
            "expr" => {
                let e = c2.read_u32()?;
                edge[0] = e;
                mask |= get_ie_mask(ie_ax_mask, e);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "axiom" | "def" | "thm" | "opaque" | "quot" => {
            match parse_raw_scalar_decl(key, c, name_map) {
                Ok(rec) => {
                    let m = match &rec {
                        RawDeclRec::Axiom {
                            name,
                            ty_ie,
                            unsafe_decl,
                            ..
                        } => {
                            let ax_bit = if axiom_names.len() < 30 {
                                let b = 1u32 << axiom_names.len();
                                axiom_names.push(format_name(names, *name));
                                b
                            } else {
                                AXIOM_OVERFLOW_BIT
                            };
                            let m = ax_bit
                                | get_ie_mask(ie_ax_mask, *ty_ie)
                                | if *unsafe_decl {
                                    UNSAFE_OR_PARTIAL_BIT
                                } else {
                                    0
                                };
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Def {
                            name,
                            ty_ie,
                            val_ie,
                            safety,
                            ..
                        } => {
                            let m = get_ie_mask(ie_ax_mask, *ty_ie)
                                | get_ie_mask(ie_ax_mask, *val_ie)
                                | if *safety != Safety::Safe {
                                    UNSAFE_OR_PARTIAL_BIT
                                } else {
                                    0
                                };
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Thm {
                            name,
                            ty_ie,
                            val_ie,
                            ..
                        } => {
                            let m =
                                get_ie_mask(ie_ax_mask, *ty_ie) | get_ie_mask(ie_ax_mask, *val_ie);
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Opaque {
                            name,
                            ty_ie,
                            val_ie,
                            unsafe_decl,
                            ..
                        } => {
                            let m = get_ie_mask(ie_ax_mask, *ty_ie)
                                | get_ie_mask(ie_ax_mask, *val_ie)
                                | if *unsafe_decl {
                                    UNSAFE_OR_PARTIAL_BIT
                                } else {
                                    0
                                };
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Quot { name, ty_ie, .. } => {
                            let m = get_ie_mask(ie_ax_mask, *ty_ie);
                            set_ax_mask(ax_masks, *name, m);
                            m
                        }
                        RawDeclRec::Inductive { .. } => 0,
                    };
                    let _ = m;
                    raw_decls.push(rec);
                    Ok(())
                }
                Err(e) => {
                    inner_err = Some(e);
                    Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
                }
            }
        }
        "inductive" => match parse_raw_ind_group(c, name_map) {
            Ok((types, ctors, recs)) => {
                let mut gmask = 0u32;
                for t in &types {
                    gmask |= get_ie_mask(ie_ax_mask, t.ty_ie);
                    if t.unsafe_decl {
                        gmask |= UNSAFE_OR_PARTIAL_BIT;
                    }
                }
                for ct in &ctors {
                    gmask |= get_ie_mask(ie_ax_mask, ct.ty_ie);
                    if ct.unsafe_decl {
                        gmask |= UNSAFE_OR_PARTIAL_BIT;
                    }
                }
                for rc in &recs {
                    gmask |= get_ie_mask(ie_ax_mask, rc.ty_ie);
                    if rc.unsafe_decl {
                        gmask |= UNSAFE_OR_PARTIAL_BIT;
                    }
                    for rl in &rc.rules {
                        gmask |= get_ie_mask(ie_ax_mask, rl.rhs_ie);
                    }
                }
                for t in &types {
                    set_ax_mask(ax_masks, t.name, gmask);
                }
                for ct in &ctors {
                    set_ax_mask(ax_masks, ct.name, gmask);
                }
                for rc in &recs {
                    set_ax_mask(ax_masks, rc.name, gmask);
                }
                raw_decls.push(RawDeclRec::Inductive { types, ctors, recs });
                Ok(())
            }
            Err(e) => {
                inner_err = Some(e);
                Err(SerError::new(ErrorCode::InvalidSyntax, c.position()))
            }
        },
        _ => c.skip_value(),
    });

    if let Some(ke) = inner_err {
        return Err(ke);
    }
    sres.map_err(|se| lift_err(format!("JSON cursor error: {se}")))?;

    if let Some(idx) = rec_in {
        let nid = if let Some((pre, ref s)) = name_str {
            let pid = res_name(name_map, pre)?;
            intern_name_str(names, pid, s)
        } else if let Some((pre, num)) = name_num {
            let pid = res_name(name_map, pre)?;
            intern_name_num(names, pid, num)
        } else {
            return Err(lift_err("malformed name record"));
        };
        if idx >= name_map.len() {
            name_map.resize(idx + 1, 0);
        }
        name_map[idx] = nid;
    } else if let Some(idx) = rec_il {
        let lid = if let Some(u) = lvl_succ {
            let base = res_level(level_map, u)?;
            intern_level_succ(levels, base)
        } else if let Some(p) = lvl_param {
            let pname = res_name(name_map, p)?;
            intern_level_param(levels, pname)
        } else if let Some((a, b)) = lvl_max {
            let la = res_level(level_map, a as u64)?;
            let lb = res_level(level_map, b as u64)?;
            intern_level_max(levels, la, lb)
        } else if let Some((a, b)) = lvl_imax {
            let la = res_level(level_map, a as u64)?;
            let lb = res_level(level_map, b as u64)?;
            intern_level_imax(levels, la, lb)
        } else {
            return Err(lift_err("malformed level record"));
        };
        if idx >= level_map.len() {
            level_map.resize(idx + 1, LEVEL_ZERO);
        }
        level_map[idx] = lid;
    } else if let Some(idx) = rec_ie {
        if idx >= ie_edges.len() {
            ie_edges.resize(idx + 1, [NONE_IE, NONE_IE]);
            ie_ax_mask.resize(idx + 1, 0);
        }
        ie_edges[idx] = edge;
        ie_ax_mask[idx] = mask;
    }
    Ok(())
}
