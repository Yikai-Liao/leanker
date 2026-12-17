// SPDX-License-Identifier: BSD-2-Clause

use crate::expr::{BinderInfo, ExprId};
use crate::lang::lower::LowerCtx;
use crate::lang::parser::Expr;
use crate::lang::{CompileError, Span};
use crate::syntax::{LEVEL_ZERO, intern_name_str};

impl<'a> LowerCtx<'a> {
    pub(super) fn lower_gen_comp_quantifier(
        &mut self,
        method: &str,
        body: &Expr,
        var: &str,
        domain: &Expr,
        guard: Option<&Expr>,
        span: Span,
    ) -> Result<ExprId, CompileError> {
        let dom_ty = self.lower_expr_expected(domain, None)?;
        let dom_u = self.infer_sort_bvar(dom_ty, span)?;
        let prop_sort = self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO);
        let var_id = intern_name_str(&mut self.env.names, 0, var);
        let saved = self.locals.len();
        self.push_binder(var.to_owned(), var_id, BinderInfo::Default, dom_ty);
        let lowered = (|| {
            let guard_e = guard
                .map(|g| self.lower_expr_expected(g, Some(prop_sort)))
                .transpose()?;
            let body_e = self.lower_expr_expected(body, Some(prop_sort))?;
            Ok::<_, CompileError>((guard_e, body_e))
        })();
        self.pop_binder(saved);
        let (guard_e, body_e) = lowered?;

        match method {
            "forall" => {
                let inner = guard_e.map_or(body_e, |g| {
                    let body_e = self.env.exprs.lift_loose_bvars(body_e, 0, 1);
                    self.env.exprs.mk_pi(0, BinderInfo::Default, g, body_e)
                });
                Ok(self
                    .env
                    .exprs
                    .mk_pi(var_id, BinderInfo::Default, dom_ty, inner))
            }
            "exists" => {
                let inner = if let Some(g) = guard_e {
                    let and_c = self.mk_const_dotted("And", &[])?;
                    self.env.exprs.mk_app_many(and_c, &[g, body_e])
                } else {
                    body_e
                };
                let pred = self
                    .env
                    .exprs
                    .mk_lam(var_id, BinderInfo::Default, dom_ty, inner);
                let ex_c = self.mk_const_dotted("Exists", &[dom_u])?;
                Ok(self.env.exprs.mk_app_many(ex_c, &[dom_ty, pred]))
            }
            _ => Err(CompileError::new(
                Some(span),
                "generator comprehensions are only supported for forall and exists",
            )),
        }
    }
}
