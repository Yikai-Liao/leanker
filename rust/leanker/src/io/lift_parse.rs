// SPDX-License-Identifier: BSD-2-Clause

//! Low-level NDJSON record decoders for [`crate::io::lift`].

use std::collections::HashMap;

use flexser::{Error as SerError, ErrorCode, JsonCursor};

use crate::env::{DeclSigMeta, Environment, KernelError, ParamMeta, Reducibility, Safety};
use crate::io::cone_scan::{NONE_IE, get_bit};
use crate::io::lift::{
    RawCtorRec, RawDeclRec, RawIndTypeRec, RawRecRec, RawRecRuleRec, map_ie, res_level, res_name,
};
use crate::syntax::{
    BinderInfo, ExprId, intern_nat_expr, intern_str_expr, mk_app, mk_bvar, mk_const, mk_lam,
    mk_let, mk_pi, mk_proj, mk_sort,
};
use crate::syntax::{LevelId, NameId, parse_decimal_nat};

#[inline]
fn trap_kerr<T>(
    r: Result<T, KernelError>,
    slot: &mut Option<KernelError>,
    pos: usize,
) -> flexser::Result<T> {
    r.map_err(|e| {
        *slot = Some(e);
        SerError::new(ErrorCode::InvalidSyntax, pos)
    })
}

fn read_names_vec(
    c: &mut JsonCursor<'_, '_>,
    name_map: &[NameId],
) -> Result<Vec<NameId>, KernelError> {
    let mut out = Vec::new();
    let mut kerr = None;
    c.read_array(|c2| {
        let pos = c2.position();
        let raw = c2.read_u64()?;
        out.push(trap_kerr(res_name(name_map, raw), &mut kerr, pos)?);
        Ok(())
    })
    .map_err(|se| kerr.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
    Ok(out)
}

pub(super) fn parse_raw_scalar_decl(
    tag: &str,
    c: &mut JsonCursor<'_, '_>,
    name_map: &[NameId],
) -> Result<RawDeclRec, KernelError> {
    let (mut name, mut lparams, mut ty_ie, mut val_ie) = (0, Vec::new(), NONE_IE, NONE_IE);
    let (mut reducibility, mut safety, mut unsafe_decl) =
        (Reducibility::Opaque, Safety::Safe, false);
    let mut kind = String::new();
    let mut kerr = None;
    c.read_object(|k, c2| {
        let pos = c2.position();
        match k {
            "name" => name = trap_kerr(res_name(name_map, c2.read_u64()?), &mut kerr, pos)?,
            "levelParams" => lparams = trap_kerr(read_names_vec(c2, name_map), &mut kerr, pos)?,
            "type" => ty_ie = c2.read_u32()?,
            "value" => val_ie = c2.read_u32()?,
            "isUnsafe" => unsafe_decl = c2.read_bool()?,
            "kind" => kind = c2.read_str()?.as_str().to_owned(),
            "safety" => {
                safety = match c2.read_str()?.as_str() {
                    "safe" => Safety::Safe,
                    "partial" => Safety::Partial,
                    _ => Safety::Unsafe,
                };
            }
            "hints" => {
                if c2.peek_ws()? == b'"' {
                    reducibility = match c2.read_str()?.as_str() {
                        "abbrev" => Reducibility::Abbrev,
                        _ => Reducibility::Opaque,
                    };
                } else {
                    let mut h = 0u32;
                    c2.read_object(|hk, hc| {
                        if hk == "regular" {
                            h = hc.read_u32()?;
                        } else {
                            hc.skip_value()?;
                        }
                        Ok(())
                    })?;
                    reducibility = Reducibility::Regular(h);
                }
            }
            _ => c2.skip_value()?,
        }
        Ok(())
    })
    .map_err(|se| kerr.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;

    Ok(match tag {
        "axiom" => RawDeclRec::Axiom {
            name,
            lparams,
            ty_ie,
            unsafe_decl,
        },
        "def" => RawDeclRec::Def {
            name,
            lparams,
            ty_ie,
            val_ie,
            reducibility,
            safety,
        },
        "thm" => RawDeclRec::Thm {
            name,
            lparams,
            ty_ie,
            val_ie,
        },
        "opaque" => RawDeclRec::Opaque {
            name,
            lparams,
            ty_ie,
            val_ie,
            unsafe_decl,
        },
        _ => RawDeclRec::Quot {
            name,
            lparams,
            ty_ie,
            kind,
        },
    })
}

type ParsedIndGroup = (Vec<RawIndTypeRec>, Vec<RawCtorRec>, Vec<RawRecRec>);

pub(super) fn parse_raw_ind_group(
    c: &mut JsonCursor<'_, '_>,
    name_map: &[NameId],
) -> Result<ParsedIndGroup, KernelError> {
    let (mut types, mut ctors, mut recs) = (Vec::new(), Vec::new(), Vec::new());
    let mut kerr: Option<KernelError> = None;
    c.read_object(|k, c2| match k {
        "types" => c2.read_array(|c3| {
            let mut rec = RawIndTypeRec {
                name: 0,
                lparams: Vec::new(),
                ty_ie: NONE_IE,
                num_params: 0,
                num_indices: 0,
                all: Vec::new(),
                ctors: Vec::new(),
                is_rec: false,
                is_reflexive: false,
                unsafe_decl: false,
            };
            c3.read_object(|tk, tc| {
                let p = tc.position();
                match tk {
                    "name" => {
                        rec.name = trap_kerr(res_name(name_map, tc.read_u64()?), &mut kerr, p)?
                    }
                    "levelParams" => {
                        rec.lparams = trap_kerr(read_names_vec(tc, name_map), &mut kerr, p)?
                    }
                    "type" => rec.ty_ie = tc.read_u32()?,
                    "numParams" => rec.num_params = tc.read_u32()?,
                    "numIndices" => rec.num_indices = tc.read_u32()?,
                    "all" => rec.all = trap_kerr(read_names_vec(tc, name_map), &mut kerr, p)?,
                    "ctors" => rec.ctors = trap_kerr(read_names_vec(tc, name_map), &mut kerr, p)?,
                    "isRec" => rec.is_rec = tc.read_bool()?,
                    "isReflexive" => rec.is_reflexive = tc.read_bool()?,
                    "isUnsafe" => rec.unsafe_decl = tc.read_bool()?,
                    _ => tc.skip_value()?,
                }
                Ok(())
            })?;
            types.push(rec);
            Ok(())
        }),
        "ctors" => c2.read_array(|c3| {
            let mut rec = RawCtorRec {
                name: 0,
                lparams: Vec::new(),
                ty_ie: NONE_IE,
                induct: 0,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                unsafe_decl: false,
            };
            c3.read_object(|ck, cc| {
                let p = cc.position();
                match ck {
                    "name" => {
                        rec.name = trap_kerr(res_name(name_map, cc.read_u64()?), &mut kerr, p)?
                    }
                    "levelParams" => {
                        rec.lparams = trap_kerr(read_names_vec(cc, name_map), &mut kerr, p)?
                    }
                    "type" => rec.ty_ie = cc.read_u32()?,
                    "induct" => {
                        rec.induct = trap_kerr(res_name(name_map, cc.read_u64()?), &mut kerr, p)?
                    }
                    "cidx" => rec.cidx = cc.read_u32()?,
                    "numParams" => rec.num_params = cc.read_u32()?,
                    "numFields" => rec.num_fields = cc.read_u32()?,
                    "isUnsafe" => rec.unsafe_decl = cc.read_bool()?,
                    _ => cc.skip_value()?,
                }
                Ok(())
            })?;
            ctors.push(rec);
            Ok(())
        }),
        "recs" => c2.read_array(|c3| {
            let mut rec = RawRecRec {
                name: 0,
                lparams: Vec::new(),
                ty_ie: NONE_IE,
                all: Vec::new(),
                num_params: 0,
                num_indices: 0,
                num_motives: 0,
                num_minors: 0,
                rules: Vec::new(),
                k: false,
                unsafe_decl: false,
            };
            c3.read_object(|rk, rc| {
                let p = rc.position();
                match rk {
                    "name" => {
                        rec.name = trap_kerr(res_name(name_map, rc.read_u64()?), &mut kerr, p)?
                    }
                    "levelParams" => {
                        rec.lparams = trap_kerr(read_names_vec(rc, name_map), &mut kerr, p)?
                    }
                    "type" => rec.ty_ie = rc.read_u32()?,
                    "all" => rec.all = trap_kerr(read_names_vec(rc, name_map), &mut kerr, p)?,
                    "numParams" => rec.num_params = rc.read_u32()?,
                    "numIndices" => rec.num_indices = rc.read_u32()?,
                    "numMotives" => rec.num_motives = rc.read_u32()?,
                    "numMinors" => rec.num_minors = rc.read_u32()?,
                    "rules" => rc.read_array(|rlc| {
                        let (mut ctor, mut nfields, mut rhs_ie) = (0, 0u32, NONE_IE);
                        rlc.read_object(|rlk, rlcc| {
                            let rp = rlcc.position();
                            match rlk {
                                "ctor" => {
                                    ctor = trap_kerr(
                                        res_name(name_map, rlcc.read_u64()?),
                                        &mut kerr,
                                        rp,
                                    )?
                                }
                                "nfields" => nfields = rlcc.read_u32()?,
                                "rhs" => rhs_ie = rlcc.read_u32()?,
                                _ => rlcc.skip_value()?,
                            }
                            Ok(())
                        })?;
                        rec.rules.push(RawRecRuleRec {
                            ctor,
                            nfields,
                            rhs_ie,
                        });
                        Ok(())
                    })?,
                    "k" => rec.k = rc.read_bool()?,
                    "isUnsafe" => rec.unsafe_decl = rc.read_bool()?,
                    _ => rc.skip_value()?,
                }
                Ok(())
            })?;
            recs.push(rec);
            Ok(())
        }),
        _ => c2.skip_value(),
    })
    .map_err(|se| kerr.unwrap_or_else(|| KernelError::new(None, se.to_string())))?;
    Ok((types, ctors, recs))
}

enum Pass2ExprOp {
    BVar(u32),
    Sort(u64),
    Const(u64, Vec<u64>),
    App(u32, u32),
    Binder(bool, u64, BinderInfo, u32, u32),
    Let(u64, u32, u32, u32),
    Proj(u64, u32, u32),
    Nat(String),
    Str(String),
    MData(u32),
}

type BinderChainMap = HashMap<u32, (u8, NameId, BinderInfo, u32)>;

pub(super) fn pass2_ie_record(
    cur: &mut JsonCursor<'_, '_>,
    env: &mut Environment,
    name_map: &[NameId],
    level_map: &[LevelId],
    keep_ie: &[u64],
    expr_map: &mut [ExprId],
    binder_chain: Option<&mut BinderChainMap>,
) -> Result<(), KernelError> {
    // Fast check if `"ie"` is NOT marked when `"ie"` comes first; because JSON object keys in
    // `lean4export` can put `"ie"` either first or second, parse lightly into `Pass2ExprOp`.
    let mut rec_ie: Option<u32> = None;
    let mut op: Option<Pass2ExprOp> = None;

    cur.read_object(|key, c| {
        match key {
            "ie" => rec_ie = Some(c.read_u32()?),
            "bvar" => op = Some(Pass2ExprOp::BVar(c.read_u32()?)),
            "sort" => op = Some(Pass2ExprOp::Sort(c.read_u64()?)),
            "natVal" => op = Some(Pass2ExprOp::Nat(c.read_str()?.as_str().to_owned())),
            "strVal" => op = Some(Pass2ExprOp::Str(c.read_str()?.as_str().to_owned())),
            "const" => {
                let (mut n, mut us) = (0u64, Vec::new());
                c.read_object(|k2, c2| {
                    match k2 {
                        "name" => n = c2.read_u64()?,
                        "us" => c2.read_array(|c3| {
                            us.push(c3.read_u64()?);
                            Ok(())
                        })?,
                        _ => c2.skip_value()?,
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::Const(n, us));
            }
            "app" => {
                let (mut f, mut a) = (0u32, 0u32);
                c.read_object(|k2, c2| {
                    match k2 {
                        "fn" => f = c2.read_u32()?,
                        "arg" => a = c2.read_u32()?,
                        _ => c2.skip_value()?,
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::App(f, a));
            }
            "lam" | "forallE" => {
                let is_pi = key == "forallE";
                let (mut n, mut bi, mut t, mut b) = (0u64, BinderInfo::Default, 0u32, 0u32);
                c.read_object(|k2, c2| match k2 {
                    "name" => {
                        n = c2.read_u64()?;
                        Ok(())
                    }
                    "type" => {
                        t = c2.read_u32()?;
                        Ok(())
                    }
                    "body" => {
                        b = c2.read_u32()?;
                        Ok(())
                    }
                    "binderInfo" => {
                        bi = match c2.read_str()?.as_str() {
                            "implicit" => BinderInfo::Implicit,
                            "strictImplicit" => BinderInfo::StrictImplicit,
                            "instImplicit" => BinderInfo::InstImplicit,
                            _ => BinderInfo::Default,
                        };
                        Ok(())
                    }
                    _ => c2.skip_value(),
                })?;
                op = Some(Pass2ExprOp::Binder(is_pi, n, bi, t, b));
            }
            "letE" => {
                let (mut n, mut t, mut v, mut b) = (0u64, 0u32, 0u32, 0u32);
                c.read_object(|k2, c2| {
                    match k2 {
                        "name" => n = c2.read_u64()?,
                        "type" => t = c2.read_u32()?,
                        "value" => v = c2.read_u32()?,
                        "body" => b = c2.read_u32()?,
                        _ => c2.skip_value()?,
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::Let(n, t, v, b));
            }
            "proj" => {
                let (mut tn, mut idx, mut s) = (0u64, 0u32, 0u32);
                c.read_object(|k2, c2| {
                    match k2 {
                        "typeName" => tn = c2.read_u64()?,
                        "idx" => idx = c2.read_u32()?,
                        "struct" => s = c2.read_u32()?,
                        _ => c2.skip_value()?,
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::Proj(tn, idx, s));
            }
            "mdata" => {
                let mut e = 0u32;
                c.read_object(|k2, c2| {
                    if k2 == "expr" {
                        e = c2.read_u32()?;
                    } else {
                        c2.skip_value()?;
                    }
                    Ok(())
                })?;
                op = Some(Pass2ExprOp::MData(e));
            }
            _ => c.skip_value()?,
        }
        Ok(())
    })
    .map_err(|se| KernelError::new(None, format!("Pass-2 JSON error: {se}")))?;

    let Some(raw_ie) = rec_ie else {
        return Ok(());
    };
    if !get_bit(keep_ie, raw_ie) {
        return Ok(());
    }
    let Some(op) = op else {
        return Err(KernelError::new(
            None,
            format!("missing op for ie {raw_ie}"),
        ));
    };

    let built = match op {
        Pass2ExprOp::BVar(i) => mk_bvar(&mut env.exprs, i),
        Pass2ExprOp::Sort(u) => {
            let lid = res_level(level_map, u)?;
            mk_sort(&mut env.exprs, &env.levels, lid)
        }
        Pass2ExprOp::Const(n, us) => {
            let nid = res_name(name_map, n)?;
            let mut lvec = Vec::with_capacity(us.len());
            for u in us {
                lvec.push(res_level(level_map, u)?);
            }
            mk_const(&mut env.exprs, &env.levels, nid, &lvec)
        }
        Pass2ExprOp::App(f, a) => {
            let ef = map_ie(expr_map, f)?;
            let ea = map_ie(expr_map, a)?;
            mk_app(&mut env.exprs, ef, ea)
        }
        Pass2ExprOp::Binder(is_pi, n, bi, t, b) => {
            let nid = res_name(name_map, n)?;
            if let Some(bc) = binder_chain {
                bc.insert(raw_ie, (if is_pi { 1 } else { 2 }, nid, bi, b));
            }
            let et = map_ie(expr_map, t)?;
            let eb = map_ie(expr_map, b)?;
            if is_pi {
                mk_pi(&mut env.exprs, nid, bi, et, eb)
            } else {
                mk_lam(&mut env.exprs, nid, bi, et, eb)
            }
        }
        Pass2ExprOp::Let(n, t, v, b) => {
            let nid = res_name(name_map, n)?;
            if let Some(bc) = binder_chain {
                bc.insert(raw_ie, (3, nid, BinderInfo::Default, b));
            }
            let et = map_ie(expr_map, t)?;
            let ev = map_ie(expr_map, v)?;
            let eb = map_ie(expr_map, b)?;
            mk_let(&mut env.exprs, nid, et, ev, eb)
        }
        Pass2ExprOp::Proj(tn, idx, s) => {
            let nid = res_name(name_map, tn)?;
            let es = map_ie(expr_map, s)?;
            mk_proj(&mut env.exprs, nid, idx, es)
        }
        Pass2ExprOp::Nat(s) => {
            let nl =
                parse_decimal_nat(&s).ok_or_else(|| KernelError::new(None, "invalid natVal"))?;
            intern_nat_expr(&mut env.exprs, nl)
        }
        Pass2ExprOp::Str(s) => intern_str_expr(&mut env.exprs, &s),
        Pass2ExprOp::MData(e) => {
            if let Some(bc) = binder_chain
                && let Some(&entry) = bc.get(&e)
            {
                bc.insert(raw_ie, entry);
            }
            map_ie(expr_map, e)?
        }
    };
    expr_map[raw_ie as usize] = built;
    Ok(())
}

pub(super) fn build_decl_sig_meta(
    mut ty_ie: u32,
    val_ie: Option<u32>,
    binder_chain: &HashMap<u32, (u8, NameId, BinderInfo, u32)>,
) -> DeclSigMeta {
    if binder_chain.is_empty() {
        return DeclSigMeta::default();
    }
    let mut params = Vec::new();
    while let Some(&(1, name, bi, next)) = binder_chain.get(&ty_ie) {
        params.push(ParamMeta { name, bi });
        ty_ie = next;
    }
    let mut val_binders = Vec::new();
    if let Some(mut cur) = val_ie {
        while let Some(&(1 | 2, name, bi, next)) = binder_chain.get(&cur) {
            val_binders.push(ParamMeta { name, bi });
            cur = next;
        }
        while let Some(&(3, name, bi, next)) = binder_chain.get(&cur) {
            val_binders.push(ParamMeta { name, bi });
            cur = next;
        }
    }
    DeclSigMeta {
        params,
        val_binders,
    }
}
