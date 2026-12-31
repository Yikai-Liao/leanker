// SPDX-License-Identifier: BSD-2-Clause

//! TypeChecker state shared by checking, conversion, and reduction operations.

pub use crate::check::session::{ScopedTcSession, WorkerTcSession};
pub(crate) use crate::check::state::SavedTcState;
pub(crate) use stria::FlatMap;

pub(crate) use crate::check::session::MemQuotaGuard;
pub(crate) use crate::nbe::LevelSliceId;
pub(crate) use crate::nbe::val::ValId;
pub(crate) use crate::perf::TcCounters;
pub(crate) use crate::syntax::expr::{ExprBank, ExprEntry};
pub(crate) use crate::syntax::theory::{ConstantInfo, Environment, KernelError};
pub(crate) use crate::syntax::{LevelBank, LevelScratch, NameId};

macro_rules! flow_inc {
    ($tc:expr, $k:ident) => {
        #[cfg(feature = "tc-stats")]
        {
            $tc.counters.flow.0[crate::perf::flow_idx::$k] += 1;
        }
    };
    ($tc:expr, $cond:expr, $kt:ident, $kf:ident) => {
        #[cfg(feature = "tc-stats")]
        {
            let k = if $cond {
                crate::perf::flow_idx::$kt
            } else {
                crate::perf::flow_idx::$kf
            };
            $tc.counters.flow.0[k] += 1;
        }
    };
}

pub(crate) type DeriveSlot = (u32, ValId, Option<(ValId, usize, usize)>);
pub(crate) type StructEta = (NameId, LevelSliceId, u32, ValId, Vec<ValId>);
pub(crate) type R<T> = Result<T, Stop>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stop {
    Fuel,
    Err,
}

#[derive(Clone, Copy)]
pub(crate) enum Subst<'a> {
    One(u32, ValId),
    Slots(&'a [ValId; 64]),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode {
    Check,
    Only,
}

macro_rules! vtry {
    ($e:expr) => {{
        let v = $e;
        if v == NONE {
            return NONE;
        }
        v
    }};
}
macro_rules! step_val {
    ($s:ident, $hop:expr) => {
        match $s.step_entry() {
            0 => {}
            1 => return $s.hop_val($hop),
            _ => return NONE,
        }
    };
}
macro_rules! guard_stack {
    ($s:ident, $hop:expr) => {
        if $s.stack_low() {
            return $s.hop_stack($hop);
        }
    };
}
pub(crate) type WorkerLevels<'a> = (&'a LevelBank, &'a mut LevelScratch);

/// Per-worker typechecking session backed by 16-byte `ValRaw` NbE values.
pub struct TypeChecker<'env> {
    /// Read-only global environment.
    pub env: &'env Environment,
    pub(crate) base_entries: &'env [ExprEntry],
    pub(crate) base_masks: &'env [u64],
    pub(crate) local_consts: Option<&'env FlatMap<NameId, ConstantInfo>>,
    /// Worker-local expression arena.
    pub exprs: ExprBank,
    pub(crate) s: SavedTcState,
    pub(crate) durable_lim: u32,
    pub(crate) order_ceiling: u32,
    /// Per-worker reduction and cache hit telemetry counters.
    pub counters: TcCounters,
    pub(crate) binder_depth: u32,
    pub(crate) deriving: bool,
    pub(crate) last_stop: Stop,
    pub(crate) fuel_rem: u32,
    pub(crate) fail_msg: Option<KernelError>,
    pub(crate) stack_top: usize,
    pub(crate) stack_budget: usize,
    pub(crate) stack_hops: u32,
    pub(crate) step_rem: u32,
    pub(crate) step_chunk: u32,
    pub(crate) mem_rem: u32,
    pub(crate) reported_bytes: MemQuotaGuard,
}

pub(crate) use flow_inc;

pub(crate) use vtry;

pub(crate) use step_val;

pub(crate) use guard_stack;
