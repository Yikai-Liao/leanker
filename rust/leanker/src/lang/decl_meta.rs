// SPDX-License-Identifier: BSD-2-Clause

use super::parser::{CallArg, Decorator, Expr};
use crate::{
    env::{Environment, Reducibility},
    lang::{CompileError, Span},
    syntax::{NameId, lookup_dotted_name},
};

pub(super) fn parse_decl_meta_kwargs(
    dec: &Decorator,
    export_name: &mut Option<String>,
    levels: &mut Vec<String>,
    red: &mut Option<Reducibility>,
    implements_ast: &mut Option<Expr>,
) -> Result<(), CompileError> {
    for arg in &dec.args {
        if let CallArg::Kw { name, value } = arg {
            match name.as_str() {
                "export_name" => {
                    if let Expr::StrLit(s, _) = value {
                        *export_name = Some(s.clone());
                    }
                }
                "levels" => {
                    if let Expr::List(items, _) = value {
                        for it in items {
                            if let Expr::StrLit(s, _) = it {
                                levels.push(s.clone());
                            }
                        }
                    }
                }
                "reducibility" => match value {
                    Expr::StrLit(s, _) if s == "abbrev" => *red = Some(Reducibility::Abbrev),
                    Expr::StrLit(s, _) if s == "opaque" => *red = Some(Reducibility::Opaque),
                    Expr::IntLit(n, _) => {
                        if let Ok(h) = n.parse::<u32>() {
                            *red = Some(Reducibility::Regular(h));
                        }
                    }
                    _ => {}
                },
                "implements" if !matches!(value, Expr::NoneLit(_)) => {
                    *implements_ast = Some(value.clone());
                }
                _ => {}
            }
        }
    }
    Ok(())
}

pub(super) fn reject_reserved_kernel_primitive(
    env: &Environment,
    decl_name_id: NameId,
    export_str: &str,
    sp: Span,
) -> Result<(), CompileError> {
    let names = [
        "Eq",
        "Eq.refl",
        "Eq.rec",
        "False",
        "False.rec",
        "True",
        "True.intro",
        "Exists",
        "Exists.intro",
        "Exists.rec",
        "Nat.div",
        "Nat.pow",
        "Nat_d_div",
        "Nat_d_pow",
    ];
    if env.is_nat_prim(decl_name_id)
        || [
            env.wk.nat,
            env.wk.nat_zero,
            env.wk.bool_ty,
            env.wk.bool_true,
            env.wk.bool_false,
        ]
        .contains(&decl_name_id)
        || names
            .iter()
            .any(|name| lookup_dotted_name(&env.names, name) == Some(decl_name_id))
    {
        return Err(CompileError::new(
            Some(sp),
            format!("reserved kernel primitive `{export_str}`"),
        ));
    }
    Ok(())
}
