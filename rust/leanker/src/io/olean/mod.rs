// SPDX-License-Identifier: BSD-2-Clause

//! Olean decoding, verification and checked binary export. Invalid inputs return KernelError.

//! [`flexser::OleanArchive`] with O(|G|) Tarjan topological sorting and
//! zero-retention worker-overlay theorem proof streaming.

use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use flexser::{
    OleanArchive, OleanConstEntry, OleanConstKind, OleanExprStep, OleanHints, OleanLevelStep,
    OleanNameStep, OleanNat, OleanQuotKind, OleanSafety,
};
use rayon::ThreadPool;
use rayon::prelude::*;
use stria::FlatMap;

use crate::check::checker::TypeChecker;
use crate::check::induct::{
    RawCtor, RawIndType, RawRec, check_and_add_inductive, check_and_add_quot, has_dup_names,
};
use crate::io::import::{CheckOptions, CheckReport, VerifiedExport};
use crate::perf::{ArenaStats, PerfReport, StageTimings, TcCounters};
use crate::syntax::expr::{BinderInfo, ExprBank, ExprId};
use crate::syntax::theory::{
    ConstantInfo, DeclKind, Environment, KernelError, RecRule, Reducibility, Safety, WfCache,
};
use crate::syntax::{
    ANON_NAME, LEVEL_ZERO, LevelBank, LevelId, LevelMut, LevelScratch, NameBank, NameId, NameView,
    NatLit, format_name, intern_dotted_name, intern_level_imax, intern_level_max,
    intern_level_param, intern_level_succ, intern_name_num, intern_name_str, lookup_name_num,
    lookup_name_str, name_view, nat_from_u32_limbs,
};

mod model;
pub(crate) use model::*;
mod decode;
pub(crate) use decode::*;
mod backend;
pub(crate) use backend::*;
mod deps;
pub(crate) use deps::*;
mod ingest;
pub(crate) use ingest::*;
mod verify;
pub(crate) use verify::*;
mod paths;
pub(crate) use paths::*;
mod cone;
pub(crate) use cone::*;
mod load;
pub use load::*;
mod emit;
mod emit_input;
mod emit_syntax;
mod emit_wire;
pub(crate) use emit::validate_olean_output;
pub use emit::{
    CheckedModule, ModuleSyntax, OleanEmitOptions, emit_olean_module, write_olean_path,
};
