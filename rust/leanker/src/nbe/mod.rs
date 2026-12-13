// SPDX-License-Identifier: BSD-2-Clause

//! Stratum 1 (`nbe`): policy-free Normalization-by-Evaluation (NbE) reduction virtual machine.
//!
//! Architectural contracts enforced mechanically by `policy.toml`:
//! - Depends strictly on Stratum 0 (`crate::syntax`); zero upward imports from `check`, `io`,
//!   `open`, `solve`, `lang`, `driver`, or `perf`.
//! - Operates over read-only `&Theory` / `&LevelBank` and thread-local passive worker state under
//!   Paradigm P3 (zero CIC typing judgments, zero `unsafe`, zero `Arc` or interior mutability).

pub mod memo;
pub mod stack;
pub mod val;

pub(crate) use crate::nbe::memo::{
    APP_MEMO_CAP, APP_MEMO_MASK, MONO_CONST_CAP, MONO_CONST_MASK, MonoConstSlot, OpenAppSlot,
    SEEN_PI_WORDS, get_inst_pi_in, lookup_verdict_in, probe_open_infer_in, put_inst_pi_in,
    record_verdict_in, should_fuse_pi_in, store_eval_in, store_infer_in,
};
pub use crate::nbe::memo::{
    EMPTY_LEVELS, ID_LEVEL_SUB, LevelSliceId, LevelSubId, LevelSubTable, apply_level_sub,
    clear_const_level_slices, intern_level_1, intern_level_slice, level_slice, level_slices_eq,
    mk_level_sub, probe_const_level_slice, reset_level_subs, strip_motive_level,
    subst_const_level_slice,
};
pub use crate::nbe::stack::EMPTY_FRAME;
pub(crate) use crate::nbe::stack::{
    FRAME_SLICE_BIT, collect_app_slice, collect_apps_wide, frame_at, frame_get, frame_node,
    frame_projects, mk_frame_slice, push_frame, remap_open_template, same_val, template_size,
    trim_frame,
};
pub(crate) use crate::nbe::val::{
    CHECKED_BIT, Clos, DERIVE_UID_BIT, DUMMY_VAL, FVAR_UID_BIT, FrameNode, Head, NAT0_VAL, NONE,
    OpenPinMark, SENTINEL_VALS, SMALL_NAT_CAP, SORT1_VAL, VT_LAM, VT_NATB, VT_NATS, VT_NEU, VT_PI,
    VT_SORT, VT_STR, ValRaw, ValTier, ValView, any_open_id, bare_local_ty, decode_val, hc_val,
    is_irred, is_open_id, mk_clos, mk_neu_in, open_mark, open_used_bytes, pack_open, pack_sym,
    pack_u64, push_val, reset_open, reset_val_bank, rigid_fp, set_rigid_fp, set_ty_checked,
    set_ty_if_none, set_unfold, set_whnf, set_whnf_core, truncate_open, val_memo, val_raw,
    val_spine, val_spine_at, val_used_bytes,
};
pub use crate::nbe::val::{FrameId, ValBank, ValId};
