// SPDX-License-Identifier: BSD-2-Clause

//! Preserve source binder annotations only when producing a Lean artifact.

use crate::syntax::NameId;
use crate::syntax::expr::{BinderInfo, ExprBank, ExprId};
use stria::FlatMap;

#[derive(Default)]
pub(super) struct Binders(FlatMap<ExprId, (NameId, BinderInfo)>);

impl Binders {
    // The kernel interns binders modulo annotations. Allocate a distinct node for
    // each source binder; sharing via an existing expression ID remains intact.
    pub(super) fn build(
        &mut self,
        exprs: &mut ExprBank,
        name: NameId,
        info: BinderInfo,
        build: impl FnOnce(&mut ExprBank) -> ExprId,
    ) -> ExprId {
        let bulk = exprs.is_bulk_import();
        exprs.set_bulk_import(true);
        let id = build(exprs);
        exprs.set_bulk_import(bulk);
        self.0.insert(id, (name, info));
        id
    }

    pub(super) fn get(&self, id: ExprId) -> Option<(NameId, BinderInfo)> {
        self.0.get(&id).copied()
    }
}
