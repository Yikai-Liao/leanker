// SPDX-License-Identifier: BSD-2-Clause

//! Import decoding and verification. Invalid inputs return KernelError.

use fearless_simd::prelude::*;
use fearless_simd::{Level, Simd, dispatch};
use rayon::prelude::*;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use flexser::{
    ColumnFrameReader, ColumnFrameWriter, Error as SerError, ErrorCode, JsonCursor,
    for_each_ndjson_line, split_ndjson_chunks,
};
use stria::FlatMap;

use crate::check::checker::WorkerTcSession;
use crate::check::induct::{
    DeferredInductive, RawCtor, RawIndType, RawRec, check_and_add_quot, has_dup_names,
    try_admit_inductive_deferred, verify_inductive_deferred,
};
use crate::perf::{
    ArenaStats, DeclHotspot, NamespaceHotspot, PerfReport, StageTimings, TcCounters,
};
use crate::syntax::expr::{BinderInfo, ExprId};
use crate::syntax::theory::{
    ConstantInfo, DeclKind, Environment, KernelError, RecRule, Reducibility, Safety, WfCache,
};
use crate::syntax::{
    LEVEL_ZERO, LevelId, NameId, NameView, NatLit, format_name, intern_level_imax,
    intern_level_max, intern_level_param, intern_level_succ, intern_name_num, intern_name_str,
    level_has_param, lookup_dotted_name, lookup_name_str, lookup_policy_name, name_view,
    parse_decimal_nat,
};

mod options;
pub use options::*;
mod scanner;
pub(crate) use scanner::*;
mod chunk;
pub(crate) use chunk::*;
mod dag;
pub(crate) use dag::*;
mod session;
pub use session::*;
mod deferred;
pub(crate) use deferred::*;
mod frame;
pub use frame::*;
#[cfg(test)]
mod tests;

mod declarations;
mod record;
mod scanned;
mod session_init;
mod stream;
