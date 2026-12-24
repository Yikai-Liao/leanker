// SPDX-License-Identifier: BSD-2-Clause

use std::collections::{BTreeSet, HashMap};

use crate::expr::{BinderInfo, ExprId, ExprKind};
use crate::lang::inductive::InductiveRegistry;
use crate::lang::parser::{CallArg, Expr};
use crate::lang::{CompileError, CompileMode, Span};
use crate::syntax::NameId;
use crate::syntax::theory::{DeclKind, Environment, Reducibility};

pub(crate) fn span_err(sp: Span, msg: impl Into<String>) -> CompileError {
    CompileError::new(Some(sp), msg)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FnDeclKind {
    Def,
    Prop,
    Theorem,
    Axiom,
}

#[derive(Clone)]
pub(crate) enum LocalSlot {
    Binder {
        name: String,
        def_depth: u32,
    },
    DagAlias {
        name: String,
        expr: ExprId,
        def_depth: u32,
    },
}

#[derive(Clone)]
pub(crate) struct BinderFrame {
    pub(crate) name_id: NameId,
    pub(crate) bi: BinderInfo,
    pub(crate) ty: ExprId, // well-scoped at `BVar` depth == index in `binder_frames`
    pub(crate) let_val: Option<ExprId>,
}

#[derive(Clone)]
pub(crate) struct UsingDict {
    pub(crate) expr: ExprId,
    pub(crate) def_depth: u32,
}

pub(crate) struct ModuleState {
    pub(crate) imports: HashMap<String, String>,
    pub(crate) ind_reg: InductiveRegistry,
    pub(crate) has_todo_holes: bool,
}

pub(crate) struct LowerCtx<'a> {
    pub(crate) env: &'a mut Environment,
    pub(crate) const_masks: &'a mut HashMap<NameId, u32>,
    pub(crate) axiom_names: &'a mut Vec<String>,
    pub(crate) mstate: &'a mut ModuleState,
    pub(crate) mode: CompileMode,
    pub(crate) level_params: Vec<(String, NameId)>,
    pub(crate) locals: Vec<LocalSlot>,
    pub(crate) binder_frames: Vec<BinderFrame>,
    pub(crate) using_dicts: Vec<UsingDict>,
    pub(crate) self_ind_type: Option<(NameId, usize)>,
    pub(crate) cur_fn_sig: Option<(String, Vec<u32>)>,
    pub(crate) rec_ih_bindings: Vec<(u32, u32, u32)>,
    pub(crate) depth: u32,
}

pub(crate) fn compute_regular_height(env: &Environment, root: ExprId) -> Reducibility {
    let mut visited = BTreeSet::new();
    let mut stack = vec![root];
    let mut max_h = 0u32;
    while let Some(u) = stack.pop() {
        if !visited.insert(u) {
            continue;
        }
        match env.exprs.kind(u) {
            ExprKind::Const(cname, _) => {
                if let Some(info) = env.get(cname)
                    && let DeclKind::Def {
                        reducibility: Reducibility::Regular(h),
                        ..
                    } = info.kind
                {
                    max_h = max_h.max(h);
                }
            }
            ExprKind::App(f, a) | ExprKind::Lam(_, _, f, a) | ExprKind::Pi(_, _, f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ExprKind::Let(_, t, v, b) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            ExprKind::Proj(_, _, s) => stack.push(s),
            _ => {}
        }
    }
    Reducibility::Regular(max_h.saturating_add(1))
}

pub(crate) fn unwrap_param_binder(ty: &Expr) -> (BinderInfo, &Expr) {
    if let Expr::Subscript { base, indices, .. } = ty
        && let [inner] = indices.as_slice()
        && let Some(tag) = lk_attr_name(base)
    {
        match tag {
            "implicit" | "Impl" => return (BinderInfo::Implicit, inner),
            "strict_implicit" | "StrictImpl" => return (BinderInfo::StrictImplicit, inner),
            "inst" | "Inst" => return (BinderInfo::InstImplicit, inner),
            _ => {}
        }
    }
    (BinderInfo::Default, ty)
}

pub(crate) fn lk_attr_name(e: &Expr) -> Option<&str> {
    if let Expr::Attr { base, attr, .. } = e {
        if let Expr::Ident(m, _) = base.as_ref()
            && m == "lk"
        {
            return Some(attr.as_str());
        }
        if let Expr::Attr {
            base: inner,
            attr: mid,
            ..
        } = base.as_ref()
            && mid == "_raw"
            && matches!(inner.as_ref(), Expr::Ident(m, _) if m == "lk")
        {
            return Some(attr.as_str());
        }
    }
    None
}

pub(crate) fn is_lk_call(e: &Expr, method: &str) -> bool {
    matches!(e, Expr::Call { func, .. } if lk_attr_name(func) == Some(method))
}

pub(crate) fn is_any_annotation(e: &Expr) -> bool {
    matches!(e, Expr::Ident(nm, _) if nm == "Any")
}

pub(crate) fn parse_param_call_args(
    args: &[CallArg],
    sp: Span,
) -> Result<(&Expr, BinderInfo), CompileError> {
    let mut ty_ast: Option<&Expr> = None;
    let mut bi = BinderInfo::Default;
    for a in args {
        match a {
            CallArg::Pos(e) => {
                if ty_ast.is_some() {
                    return Err(span_err(
                        sp,
                        "`lk.param` takes exactly 1 positional type argument",
                    ));
                }
                ty_ast = Some(e);
            }
            CallArg::Kw { name, value } => match (name.as_str(), value) {
                ("inst", Expr::BoolLit(true, _)) => bi = BinderInfo::InstImplicit,
                ("implicit", Expr::BoolLit(true, _)) => bi = BinderInfo::Implicit,
                ("strict_implicit", Expr::BoolLit(true, _)) => bi = BinderInfo::StrictImplicit,
                ("inst" | "implicit" | "strict_implicit", Expr::BoolLit(false, _)) => {}
                _ => {
                    return Err(span_err(
                        sp,
                        format!("unsupported `lk.param` keyword `{name}`"),
                    ));
                }
            },
        }
    }
    let ty = ty_ast.ok_or_else(|| span_err(sp, "`lk.param` missing type"))?;
    Ok((ty, bi))
}
