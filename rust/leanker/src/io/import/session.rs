// SPDX-License-Identifier: BSD-2-Clause

//! Import session implementation.

use crate::io::import::*;

/// Incremental importer state holding export ID tables across streaming sessions (`--serve`).
pub struct ImporterSession {
    /// Verified kernel environment.
    pub env: Environment,
    pub(crate) name_map: ExportIdTable,
    pub(crate) level_map: ExportIdTable,
    pub(crate) expr_map: ExportIdTable,
    pub(in crate::io) binders: Option<crate::io::binders::Binders>,
    pub(crate) scratch_lparams: Vec<NameId>,
    pub(crate) scratch_names: Vec<NameId>,
    pub(crate) scratch_levels: Vec<LevelId>,
    pub(crate) wf_cache: WfCache,
    pub(crate) dep_rec: DepRecorder,
    pub(crate) decl_count: usize,
    pub(crate) track_profile: bool,
    pub(crate) wf_ns: u64,
    pub(crate) ind_serial_ns: u64,
}

impl Default for ImporterSession {
    fn default() -> Self {
        Self::new()
    }
}
