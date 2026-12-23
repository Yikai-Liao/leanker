// SPDX-License-Identifier: BSD-2-Clause

//! Declaration metadata and environment storage. Admission and rollback preserve causal visibility.

use std::sync::Arc;
use std::sync::atomic::{AtomicU8, AtomicU64};
use stria::{FlatMap, FlatSet};

use crate::expr::{BinderInfo, ExprArena, ExprId};
use crate::syntax::{LevelBank, LevelMark, NameBank, NameId, intern_dotted_name};

pub(crate) fn kerr(msg: impl Into<String>) -> KernelError {
    KernelError::new(None, msg)
}

/// Declaration safety tier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Safety {
    /// Sound logical declaration.
    Safe,
    /// Potentially non-terminating (`partial`), opaque to conversion.
    Partial,
    /// Unrestricted (`unsafe`), forbidden inside `Safe` and `Partial`.
    Unsafe,
}

/// Reducibility hint controlling lazy delta-unfolding order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reducibility {
    /// Transparent abbreviation (`abbrev`).
    Abbrev,
    /// Standard semireducible definition with unfolding height `h`.
    Regular(u32),
    /// Never unfolded (`opaque`, `thm`, `partial`).
    Opaque,
}

impl Reducibility {
    pub(crate) fn cmp_prio(self, other: Self) -> core::cmp::Ordering {
        use core::cmp::Ordering;
        match (self, other) {
            (Self::Abbrev, Self::Abbrev) => Ordering::Equal,
            (Self::Abbrev, _) => Ordering::Less,
            (_, Self::Abbrev) => Ordering::Greater,
            (Self::Regular(a), Self::Regular(b)) => b.cmp(&a),
            (Self::Regular(_), _) => Ordering::Less,
            (_, Self::Regular(_)) => Ordering::Greater,
            _ => Ordering::Equal,
        }
    }
}

/// Recursor computation rule for one constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecRule {
    /// Constructor constant name.
    pub ctor: NameId,
    /// Number of non-parameter constructor fields.
    pub nfields: u32,
    /// Right-hand side expression.
    pub rhs: ExprId,
}

/// Quotient constant role.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    /// `Quot`.
    Type,
    /// `Quot.mk`.
    Mk,
    /// `Quot.lift`.
    Lift,
    /// `Quot.ind`.
    Ind,
}

/// Admitted declaration payload inside [`Environment`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeclKind {
    /// Postulated axiom.
    Axiom,
    /// Definition (`value` present when `Safe` and non-opaque).
    Def {
        /// Optional reducible body.
        value: Option<ExprId>,
        /// Unfolding priority hint.
        reducibility: Reducibility,
    },
    /// Proved theorem.
    Theorem,
    /// Opaque constant.
    Opaque,
    /// Quotient primitive.
    Quot(QuotKind),
    /// Inductive type header.
    Inductive {
        /// Number of uniform parameters.
        num_params: u32,
        /// Number of indices.
        num_indices: u32,
        /// Constructor names in declaration order.
        ctors: Vec<NameId>,
        /// All inductive type names in the mutual group.
        all: Vec<NameId>,
        /// Whether recursive occurrences exist.
        is_rec: bool,
        /// Whether recursive fields live under function binders.
        is_reflexive: bool,
    },
    /// Inductive constructor.
    Constructor {
        /// Owning inductive type name.
        induct: NameId,
        /// Constructor ordinal.
        cidx: u32,
        /// Number of inductive parameters.
        num_params: u32,
        /// Number of constructor fields.
        num_fields: u32,
    },
    /// Inductive recursor / eliminator.
    Recursor {
        /// Mutual inductive group names.
        all: Vec<NameId>,
        /// Number of parameters.
        num_params: u32,
        /// Number of indices.
        num_indices: u32,
        /// Number of motives.
        num_motives: u32,
        /// Number of minor premises.
        num_minors: u32,
        /// Per-constructor reduction rules.
        rules: Vec<RecRule>,
        /// K-like reduction enabled.
        k: bool,
    },
}

/// Admitted global constant metadata.
#[derive(Clone, Debug)]
pub struct ConstantInfo {
    /// Constant name.
    pub name: NameId,
    /// Distinct universe parameter names.
    pub level_params: Vec<NameId>,
    /// Closed well-typed type expression.
    pub ty: ExprId,
    /// Safety tier.
    pub safety: Safety,
    /// Monotonic admission order stamp (`0..`).
    pub order_id: u32,
    /// Kind-specific metadata.
    pub kind: DeclKind,
}

macro_rules! def_wk {
    ($($field:ident => $lit:literal),* $(,)?) => {
        /// Pre-interned well-known names for structurally-verified kernel primitives.
        #[derive(Clone, Copy, Debug)]
        pub struct WellKnownNames { $(#[doc = $lit] pub $field: NameId,)* }
        impl WellKnownNames {
            /// Interns all well-known names in `names`.
            pub fn new(names: &mut NameBank) -> Self {
                Self { $($field: intern_dotted_name(names, $lit),)* }
            }
        }
    };
}

def_wk! {
    nat => "Nat", nat_zero => "Nat.zero", nat_succ => "Nat.succ", nat_add => "Nat.add",
    nat_sub => "Nat.sub", nat_mul => "Nat.mul", nat_pow => "Nat.pow", nat_div => "Nat.div",
    nat_mod => "Nat.mod", nat_gcd => "Nat.gcd", nat_beq => "Nat.beq", nat_ble => "Nat.ble",
    nat_land => "Nat.land", nat_lor => "Nat.lor", nat_xor => "Nat.xor",
    nat_shl => "Nat.shiftLeft", nat_shr => "Nat.shiftRight",
    bool_ty => "Bool", bool_false => "Bool.false", bool_true => "Bool.true",
    string_ty => "String", string_mk => "String.mk", string_of_list => "String.ofList",
    char_ty => "Char", char_of_nat => "Char.ofNat",
    list_ty => "List", list_nil => "List.nil", list_cons => "List.cons",
    quot => "Quot", quot_mk => "Quot.mk", quot_lift => "Quot.lift", quot_ind => "Quot.ind",
    out_param => "outParam", semi_out_param => "semiOutParam",
    opt_param => "optParam", auto_param => "autoParam",
}

/// Kernel verification error with precise diagnostic reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelError {
    /// Declaration name (if known) where the error occurred.
    pub decl: Option<String>,
    /// Diagnostic explanation.
    pub message: String,
}

impl KernelError {
    /// Creates a new [`KernelError`].
    pub fn new(decl: Option<String>, message: impl Into<String>) -> Self {
        Self {
            decl,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for KernelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.decl {
            Some(d) => write!(f, "{d}: {}", self.message),
            None => write!(f, "{}", self.message),
        }
    }
}

impl std::error::Error for KernelError {}

/// Surface binder name and implicitness metadata for one telescope slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParamMeta {
    /// Original binder name.
    pub name: NameId,
    /// Original Lean binder info.
    pub bi: BinderInfo,
}

/// Surface signature metadata attached to a [`ConstantInfo`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeclSigMeta {
    /// Outer `Pi` telescope parameter names and `BinderInfo`s.
    pub params: Vec<ParamMeta>,
    /// Outer `Lam` + leading `Let` binder names/infos on the body.
    pub val_binders: Vec<ParamMeta>,
}

/// Single-owner watermark capturing [`Environment`] state for O(|delta|) session rollback.
#[derive(Clone, Debug)]
pub struct EnvMark {
    pub(crate) names_mark: usize,
    pub(crate) const_log_len: usize,
    pub(crate) base_expr_nodes: u32,
    pub(crate) level_mark: LevelMark,
    pub(crate) nat_verified: bool,
    pub(crate) bool_verified: bool,
    pub(crate) quot_initialized: bool,
}

#[derive(Default)]
pub(crate) struct CachedTcHolder(pub(crate) Option<Box<SavedTcState>>);

impl Clone for CachedTcHolder {
    fn clone(&self) -> Self {
        Self(None)
    }
}

impl std::fmt::Debug for CachedTcHolder {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("CachedTcHolder")
            .field(&self.0.is_some())
            .finish()
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct DefProjPlan {
    pub(crate) struct_name: NameId,
    pub(crate) fields_start: u32,
    pub(crate) arity: u16,
    pub(crate) num_fields: u16,
    pub(crate) proj_idx: u16,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct StructFieldPlan {
    pub(crate) ctor_name: NameId,
    pub(crate) num_params: u16,
    pub(crate) num_fields: u16,
    pub(crate) always_nonzero_sort: bool,
    pub(crate) fields_start: u32,
}

#[derive(Debug)]
pub(crate) struct SealedPlans {
    pub(crate) pin_ceiling: u32,
    pub(crate) name_to_order: Vec<u32>,
    pub(crate) ind_total_arity: Vec<u16>,
    pub(crate) def_lam_arity: Vec<u8>,
    pub(crate) def_projs: Vec<DefProjPlan>,
    pub(crate) def_proj_fields: Vec<ExprId>,
    pub(crate) struct_plans: Vec<StructFieldPlan>,
    pub(crate) struct_fields: Vec<(ExprId, bool)>,
    pub(crate) rel_state: Vec<AtomicU8>,
    pub(crate) rel_untyped: Vec<AtomicU64>,
    pub(crate) rel_typed: Vec<AtomicU64>,
    pub(crate) mono_ground: Vec<AtomicU64>,
}

/// Verified Lean 4 kernel environment.
#[derive(Clone, Debug)]
pub struct Environment {
    /// Interned names.
    pub names: NameBank,
    /// Interned universe levels.
    pub levels: LevelBank,
    /// Interned expressions.
    pub exprs: ExprArena,
    /// Well-known primitive identifiers.
    pub wk: WellKnownNames,
    pub(crate) const_vec: Vec<ConstantInfo>,
    pub(crate) const_idx: Vec<u32>,
    pub(crate) sigs: FlatMap<NameId, DeclSigMeta>,
    pub(crate) axioms_used: FlatSet<NameId>,
    /// True only after `Nat` has been verified with standard `zero` / `succ` shape.
    pub nat_verified: bool,
    pub(crate) nat_verified_at: u32,
    /// True only after `Bool` has been verified with standard `false` / `true` shape.
    pub bool_verified: bool,
    /// True once `Quot` type has been initialized.
    pub quot_initialized: bool,
    pub(crate) sealed_watermark: Option<(usize, usize)>,
    pub(crate) sealed_plans: Option<Arc<SealedPlans>>,
    pub(crate) tc_saved: CachedTcHolder,
}

impl Default for Environment {
    fn default() -> Self {
        Self::new()
    }
}

use crate::check::state::SavedTcState;

pub use crate::syntax::theory_wf::WfCache;
