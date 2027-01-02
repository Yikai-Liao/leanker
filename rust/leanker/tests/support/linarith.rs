// SPDX-License-Identifier: BSD-2-Clause
//! A checked order dictionary signature for linarith.

use super::omega::add_axiom;
use leanker::{BinderInfo, Environment};

// LE : Type → Type; LE.le : (α : Type) → LE α → α → α → Prop.
// A local dictionary has no equation identifying its relation with Nat.le.
pub(crate) fn declare_local_order_type(env: &mut Environment, nat: u32) -> u32 {
    let bi = BinderInfo::Default;
    let sort = env.exprs.mk_sort(&env.levels, leanker::syntax::LEVEL_ONE);
    let prop = env.exprs.mk_sort(&env.levels, leanker::syntax::LEVEL_ZERO);
    let class_ty = env.exprs.mk_pi(0, bi, sort, sort);
    add_axiom(env, "LE", vec![], class_ty);
    let name = leanker::syntax::intern_dotted_name(&mut env.names, "LE");
    let class = env.exprs.mk_const(&env.levels, name, &[]);
    let [a, b, c] = [0, 1, 2].map(|i| env.exprs.mk_bvar(i));
    let inst = env.exprs.mk_app(class, a);
    let mut projection = prop;
    for domain in [c, b, inst, sort] {
        projection = env.exprs.mk_pi(0, bi, domain, projection);
    }
    add_axiom(env, "LE.le", vec![], projection);
    env.exprs.mk_app(class, nat)
}
