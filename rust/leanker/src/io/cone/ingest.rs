// SPDX-License-Identifier: BSD-2-Clause

use flexser::{Error as SerError, ErrorCode, JsonCursor};

use super::parse::{parse_raw_ind_group, parse_raw_scalar_decl};
use super::records::{RawDeclRec, cone_err, read_u32_pair, res_level, res_name};
use crate::io::cone_scan::{
    CONST_REF_TAG, EMPTY_EDGES, LET_EXTRA_TAG, MISSING_IE, MISSING_NAME, NONE_IE, TAG_HI_MASK,
};
use crate::syntax::theory::KernelError;
use crate::syntax::{
    LEVEL_ZERO, LevelBank, LevelId, NameBank, NameId, intern_level_imax, intern_level_max,
    intern_level_param, intern_level_succ, intern_name_num, intern_name_str,
};

pub(super) struct Pass1State<'a> {
    pub(super) names: &'a mut NameBank,
    pub(super) levels: &'a mut LevelBank,
    pub(super) name_map: &'a mut Vec<NameId>,
    pub(super) level_map: &'a mut Vec<LevelId>,
    pub(super) ie_edges: &'a mut Vec<[u32; 2]>,
    pub(super) let_extra: &'a mut Vec<[u32; 2]>,
    pub(super) raw_decls: &'a mut Vec<RawDeclRec>,
}

fn read_ie_index(c: &mut JsonCursor<'_, '_>) -> flexser::Result<u32> {
    let id = c.read_u32()?;
    if id & TAG_HI_MASK != 0 {
        return Err(SerError::new(ErrorCode::InvalidSyntax, c.position()));
    }
    Ok(id)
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
            rec_ie = Some(read_ie_index(c)? as usize);
            Ok(())
        }
        "bvar" | "sort" | "natVal" | "strVal" => c.skip_value(),
        "const" => c.read_object(|k2, c2| match k2 {
            "name" => {
                let raw_n = c2.read_u64()?;
                edge[0] = res_name(name_map, raw_n).map_or(MISSING_IE, |nid| CONST_REF_TAG | nid);
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "app" => c.read_object(|k2, c2| match k2 {
            "fn" => {
                edge[0] = read_ie_index(c2)?;
                Ok(())
            }
            "arg" => {
                edge[1] = read_ie_index(c2)?;
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "lam" | "forallE" => c.read_object(|k2, c2| match k2 {
            "type" => {
                edge[0] = read_ie_index(c2)?;
                Ok(())
            }
            "body" => {
                edge[1] = read_ie_index(c2)?;
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "letE" => {
            let (mut t, mut v, mut b) = (NONE_IE, NONE_IE, NONE_IE);
            c.read_object(|k2, c2| match k2 {
                "type" => {
                    t = read_ie_index(c2)?;
                    Ok(())
                }
                "value" => {
                    v = read_ie_index(c2)?;
                    Ok(())
                }
                "body" => {
                    b = read_ie_index(c2)?;
                    Ok(())
                }
                _ => c2.skip_value(),
            })?;
            let idx = let_extra.len() as u32;
            let_extra.push([v, b]);
            edge = [t, LET_EXTRA_TAG | idx];
            Ok(())
        }
        "proj" => c.read_object(|k2, c2| match k2 {
            "typeName" => {
                let raw_n = c2.read_u64()?;
                edge[1] = res_name(name_map, raw_n).map_or(MISSING_IE, |nid| CONST_REF_TAG | nid);
                Ok(())
            }
            "struct" => {
                edge[0] = read_ie_index(c2)?;
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "mdata" => c.read_object(|k2, c2| match k2 {
            "expr" => {
                edge[0] = read_ie_index(c2)?;
                Ok(())
            }
            _ => c2.skip_value(),
        }),
        "axiom" | "def" | "thm" | "opaque" | "quot" => {
            match parse_raw_scalar_decl(key, c, name_map) {
                Ok(rec) => {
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
    sres.map_err(|se| cone_err(format!("JSON cursor error: {se}")))?;

    if let Some(idx) = rec_in {
        let nid = if let Some((pre, ref s)) = name_str {
            let pid = res_name(name_map, pre)?;
            intern_name_str(names, pid, s)
        } else if let Some((pre, num)) = name_num {
            let pid = res_name(name_map, pre)?;
            intern_name_num(names, pid, num)
        } else {
            return Err(cone_err("malformed name record"));
        };
        if idx >= name_map.len() {
            name_map.resize(idx + 1, MISSING_NAME);
        }
        if name_map[idx] != MISSING_NAME {
            return Err(cone_err(format!("duplicate raw name {idx}")));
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
            return Err(cone_err("malformed level record"));
        };
        if idx >= level_map.len() {
            level_map.resize(idx + 1, LEVEL_ZERO);
        }
        level_map[idx] = lid;
    } else if let Some(idx) = rec_ie {
        if idx >= ie_edges.len() {
            ie_edges.resize(idx + 1, EMPTY_EDGES);
        }
        if ie_edges[idx] != EMPTY_EDGES {
            return Err(cone_err(format!("duplicate raw expression {idx}")));
        }
        ie_edges[idx] = edge;
    }
    Ok(())
}
