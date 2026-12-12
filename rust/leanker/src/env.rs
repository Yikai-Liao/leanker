// SPDX-License-Identifier: BSD-2-Clause

//! Kernel `Environment`, hierarchical `NameArena`, declaration table, and causal `WfCache`.

use std::sync::Arc;
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};
use stria::{FlatMap, FlatSet, InternTable, hash_bytes, hash_u64_pair};

use crate::expr::BankSlice;
use crate::expr::{
    BinderInfo, ExprArena, ExprId, ExprKind, FVarId, TAG_APP, TAG_BVAR, TAG_CONST, TAG_FVAR,
    TAG_LAM, TAG_LET, TAG_NAT, TAG_PI, TAG_PROJ, TAG_SORT, TAG_STR, VT_SORT,
};
use crate::level::{LevelArena, LevelData, LevelId, NameId};

/// Hierarchical Lean `Name` segment view backed by [`NameArena`]'s contiguous string slab.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameData<'a> {
    /// Root anonymous name (`0`).
    Anon,
    /// `prefix.str`.
    Str(NameId, &'a str),
    /// `prefix.num`.
    Num(NameId, u64),
}

const NAME_KIND_ANON: u32 = u32::MAX;
const NAME_KIND_NUM: u32 = u32::MAX - 1;

#[derive(Clone, Copy)]
struct NameEntry {
    hash: u64,
    payload: u64,
    pre: NameId,
    kind_len: u32,
}

#[derive(Clone)]
struct NameStore {
    entries: Vec<NameEntry>,
    text: String,
}

/// Hash-consed hierarchical `Name` table (`0` is always `Anon`) backed by a contiguous UTF-8 slab.
#[derive(Clone)]
pub struct NameArena {
    store: NameStore,
    intern: InternTable,
}

impl Default for NameArena {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for NameArena {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "NameArena(len={})", self.store.entries.len())
    }
}

impl NameArena {
    /// Anonymous root `NameId`.
    pub const ANON: NameId = 0;

    /// Creates a new [`NameArena`] with `0 = Anon`.
    pub fn new() -> Self {
        Self::with_capacity(512)
    }

    /// Creates a [`NameArena`] pre-sized for `cap` unique names.
    pub fn with_capacity(cap: usize) -> Self {
        let cap = cap.max(16);
        let mut entries = Vec::with_capacity(cap);
        let mut intern = InternTable::with_capacity(cap);
        let h = hash_u64_pair(0, 0);
        entries.push(NameEntry {
            hash: h,
            payload: 0,
            pre: 0,
            kind_len: NAME_KIND_ANON,
        });
        intern.insert_unique(h, 0, |i| entries[i as usize].hash);
        Self {
            store: NameStore {
                entries,
                text: String::with_capacity(cap.saturating_mul(10)),
            },
            intern,
        }
    }

    /// Number of interned names (including `0 = Anon`).
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.store.entries.len()
    }

    /// Returns `true` when only `Anon` is present.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.store.entries.len() <= 1
    }

    /// Captures the current watermark for a subsequent [`Self::rewind`].
    #[inline(always)]
    pub fn mark(&self) -> usize {
        self.store.entries.len()
    }

    /// Rewinds any names interned after `mark` in O(|delta|) without tombstones.
    pub fn rewind(&mut self, mark: usize) {
        let target = mark.max(1);
        let mut min_off = self.store.text.len();
        for id in (target..self.store.entries.len()).rev() {
            let e = self.store.entries[id];
            let _ = self.intern.remove_id(e.hash, id as u32);
            if e.kind_len < NAME_KIND_NUM {
                min_off = min_off.min(e.payload as usize);
            }
        }
        self.store.entries.truncate(target);
        self.store.text.truncate(min_off);
    }

    /// Retrieves [`NameData`] for `id`.
    #[inline(always)]
    pub fn get(&self, id: NameId) -> NameData<'_> {
        let e = self.store.entries[id as usize];
        match e.kind_len {
            NAME_KIND_ANON => NameData::Anon,
            NAME_KIND_NUM => NameData::Num(e.pre, e.payload),
            len => NameData::Str(
                e.pre,
                &self.store.text[e.payload as usize..e.payload as usize + len as usize],
            ),
        }
    }

    /// Interns `pre.s`.
    #[inline]
    pub fn mk_str(&mut self, pre: NameId, s: &str) -> NameId {
        let h = hash_u64_pair((pre as u64) ^ 1, hash_bytes(s.as_bytes()));
        let slen = s.len() as u32;
        self.intern.intern_in(
            &mut self.store,
            h,
            |st, i| {
                let e = st.entries[i as usize];
                e.pre == pre
                    && e.kind_len == slen
                    && &st.text[e.payload as usize..e.payload as usize + slen as usize] == s
            },
            |st| {
                let off = st.text.len() as u64;
                st.text.push_str(s);
                let id = st.entries.len() as u32;
                st.entries.push(NameEntry {
                    hash: h,
                    payload: off,
                    pre,
                    kind_len: slen,
                });
                id
            },
            |st, i| st.entries[i as usize].hash,
        )
    }

    /// Interns `pre.num`.
    #[inline]
    pub fn mk_num(&mut self, pre: NameId, num: u64) -> NameId {
        let h = hash_u64_pair((pre as u64) ^ 2, num);
        self.intern.intern_in(
            &mut self.store,
            h,
            |st, i| {
                let e = st.entries[i as usize];
                e.kind_len == NAME_KIND_NUM && e.pre == pre && e.payload == num
            },
            |st| {
                let id = st.entries.len() as u32;
                st.entries.push(NameEntry {
                    hash: h,
                    payload: num,
                    pre,
                    kind_len: NAME_KIND_NUM,
                });
                id
            },
            |st, i| st.entries[i as usize].hash,
        )
    }

    /// Looks up `pre.s` without mutating the arena.
    pub fn lookup_str(&self, pre: NameId, s: &str) -> Option<NameId> {
        let h = hash_u64_pair((pre as u64) ^ 1, hash_bytes(s.as_bytes()));
        let slen = s.len() as u32;
        self.intern.find_id(h, |i| {
            let e = self.store.entries[i as usize];
            e.pre == pre
                && e.kind_len == slen
                && &self.store.text[e.payload as usize..e.payload as usize + slen as usize] == s
        })
    }

    /// Looks up `pre.num` without mutating the arena.
    pub fn lookup_num(&self, pre: NameId, num: u64) -> Option<NameId> {
        let h = hash_u64_pair((pre as u64) ^ 2, num);
        self.intern.find_id(h, |i| {
            let e = self.store.entries[i as usize];
            e.kind_len == NAME_KIND_NUM && e.pre == pre && e.payload == num
        })
    }

    /// Resolves policy names consisting strictly of non-empty string segments.
    pub(crate) fn lookup_policy_name(&self, path: &str) -> Option<NameId> {
        path.split('.').try_fold(Self::ANON, |pre, part| {
            if part.is_empty() {
                None
            } else {
                self.lookup_str(pre, part)
            }
        })
    }

    /// Looks up a dotted path without mutating `self`.
    pub fn lookup_dotted(&self, dotted: &str) -> Option<NameId> {
        let mut cur = Self::ANON;
        for part in dotted.split('.').filter(|p| !p.is_empty()) {
            cur = match part
                .parse::<u64>()
                .ok()
                .and_then(|n| self.lookup_num(cur, n))
            {
                Some(id) => id,
                None => self.lookup_str(cur, part)?,
            };
        }
        Some(cur)
    }

    /// Interns a dotted ASCII path such as `"Nat.add"`.
    pub fn parse_dotted(&mut self, dotted: &str) -> NameId {
        dotted
            .split('.')
            .filter(|p| !p.is_empty())
            .fold(Self::ANON, |c, p| self.mk_str(c, p))
    }

    /// Formats `id` into human-readable dotted notation.
    pub fn display(&self, id: NameId) -> String {
        match self.get(id) {
            NameData::Anon => "[anonymous]".to_owned(),
            NameData::Str(0, s) => s.to_owned(),
            NameData::Num(0, n) => n.to_string(),
            NameData::Str(p, s) => format!("{}.{s}", self.display(p)),
            NameData::Num(p, n) => format!("{}.{n}", self.display(p)),
        }
    }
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
    #[inline]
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
            pub fn new(names: &mut NameArena) -> Self {
                Self { $($field: names.parse_dotted($lit),)* }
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
    names_mark: usize,
    const_log_len: usize,
    base_expr_nodes: u32,
    base_level_len: u32,
    nat_verified: bool,
    bool_verified: bool,
    quot_initialized: bool,
}

#[derive(Default)]
struct CachedTcHolder(Option<Box<SavedTcState>>);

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
    pub names: NameArena,
    /// Interned universe levels.
    pub levels: LevelArena,
    /// Interned expressions.
    pub exprs: ExprArena,
    /// Well-known primitive identifiers.
    pub wk: WellKnownNames,
    pub(crate) const_vec: Vec<ConstantInfo>,
    const_idx: Vec<u32>,
    sigs: FlatMap<NameId, DeclSigMeta>,
    axioms_used: FlatSet<NameId>,
    /// True only after `Nat` has been verified with standard `zero` / `succ` shape.
    pub nat_verified: bool,
    nat_verified_at: u32,
    /// True only after `Bool` has been verified with standard `false` / `true` shape.
    pub bool_verified: bool,
    /// True once `Quot` type has been initialized.
    pub quot_initialized: bool,
    sealed_watermark: Option<(usize, usize)>,
    pub(crate) sealed_plans: Option<Arc<SealedPlans>>,
    tc_saved: CachedTcHolder,
}

impl Default for Environment {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy, Debug)]
struct WfNode {
    params: u32,
    order: u32,
    dep_sum: u32,
}
#[inline(always)]
fn fold_pm(m: u64) -> u32 {
    (m as u32) | (u32::from((m >> 31) != 0) << 31)
}

/// Reusable O(|E|) causal-order & 64-bit universe-parameter well-formedness summary cache.
#[derive(Clone, Debug, Default)]
pub struct WfCache {
    nodes: Vec<WfNode>,
    visited: Vec<u64>,
    touched: Vec<usize>,
    stack: Vec<(ExprId, bool)>,
}

impl WfCache {
    /// Creates an empty [`WfCache`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Pre-allocates exact capacity for `cap` expression nodes.
    pub fn reserve_exact_nodes(&mut self, cap: usize) {
        if cap > self.nodes.capacity() {
            self.nodes.reserve_exact(cap - self.nodes.len());
        }
    }

    /// Number of expression entries recorded in this cache.
    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline(always)]
    pub(crate) fn get_raw(&self, a: ExprId) -> (u32, u32, u32) {
        let n = self.nodes[a as usize];
        (n.order, n.params, n.dep_sum)
    }

    #[inline(always)]
    pub(crate) fn node_one(&self, a: ExprId) -> (u32, u32) {
        let n = self.nodes[a as usize];
        (n.order, n.params)
    }

    #[inline(always)]
    pub(crate) fn node_pair(&self, a: ExprId, b: ExprId) -> (u32, u32) {
        let (na, nb) = (self.nodes[a as usize], self.nodes[b as usize]);
        (na.order.max(nb.order), na.params | nb.params)
    }

    #[inline(always)]
    pub(crate) fn node_triple(&self, a: ExprId, b: ExprId, c: ExprId) -> (u32, u32) {
        let (na, nb, nc) = (
            self.nodes[a as usize],
            self.nodes[b as usize],
            self.nodes[c as usize],
        );
        (
            na.order.max(nb.order).max(nc.order),
            na.params | nb.params | nc.params,
        )
    }

    #[inline(always)]
    pub(crate) fn dep_sum(&self, a: ExprId) -> u32 {
        self.nodes.get(a as usize).map_or(0, |n| n.dep_sum)
    }

    #[inline(always)]
    pub(crate) fn put_dep(&mut self, e: ExprId, (order, params): (u32, u32), dep_sum: u32) {
        let idx = e as usize;
        let nd = WfNode {
            params,
            order,
            dep_sum,
        };
        if idx == self.nodes.len() {
            self.nodes.push(nd);
        } else {
            if idx >= self.nodes.len() {
                self.nodes.resize(
                    idx + 1,
                    WfNode {
                        params: 0,
                        order: u32::MAX,
                        dep_sum: 0,
                    },
                );
            }
            self.nodes[idx] = nd;
        }
    }

    #[inline(always)]
    pub(crate) fn put(&mut self, e: ExprId, wf: (u32, u32)) {
        self.put_dep(e, wf, 0);
    }

    fn ensure_cap(&mut self, expr_len: usize) {
        if self.nodes.len() < expr_len {
            self.nodes.resize(
                expr_len,
                WfNode {
                    params: 0,
                    order: u32::MAX,
                    dep_sum: 0,
                },
            );
        }
        let words = expr_len.div_ceil(64);
        if self.visited.len() < words {
            self.visited.resize(words, 0);
        }
    }

    fn clear_visited(&mut self) {
        for idx in self.touched.drain(..) {
            self.visited[idx] = 0;
        }
        self.stack.clear();
    }
}

impl Environment {
    /// Creates an empty [`Environment`].
    pub fn new() -> Self {
        Self::with_expr_capacity(1024)
    }

    /// Creates an empty [`Environment`] pre-sized for `expr_cap` expression nodes.
    pub fn with_expr_capacity(expr_cap: usize) -> Self {
        let mut names = NameArena::with_capacity((expr_cap / 16).max(512));
        let wk = WellKnownNames::new(&mut names);
        let ccap = (expr_cap / 64).max(256);
        Self {
            names,
            levels: LevelArena::new(),
            exprs: ExprArena::with_node_capacity(expr_cap),
            wk,
            const_vec: Vec::with_capacity(ccap),
            const_idx: vec![u32::MAX; (ccap * 4).max(1024)],
            sigs: FlatMap::new(),
            axioms_used: FlatSet::new(),
            nat_verified: false,
            nat_verified_at: u32::MAX,
            bool_verified: false,
            quot_initialized: false,
            sealed_watermark: None,
            sealed_plans: None,
            tc_saved: CachedTcHolder(None),
        }
    }

    pub(crate) fn for_import(syntax: Option<&Self>, expr_cap: usize) -> Self {
        match syntax {
            Some(base) => {
                let mut exprs = base.exprs.clone();
                exprs.ensure_interned_for_fork();
                let mut levels = base.levels.clone();
                levels.seal_shared();
                Self {
                    names: base.names.clone(),
                    levels,
                    exprs,
                    wk: base.wk,
                    const_vec: Vec::with_capacity(256),
                    const_idx: vec![u32::MAX; base.names.len().max(1024)],
                    sigs: FlatMap::new(),
                    axioms_used: FlatSet::new(),
                    nat_verified: false,
                    nat_verified_at: u32::MAX,
                    bool_verified: false,
                    quot_initialized: false,
                    sealed_watermark: None,
                    sealed_plans: None,
                    tc_saved: CachedTcHolder(None),
                }
            }
            None => Self::with_expr_capacity(expr_cap),
        }
    }

    pub(crate) fn declarations(&self) -> impl Iterator<Item = &ConstantInfo> {
        self.const_vec.iter()
    }

    pub(crate) fn axiom_ids(&self) -> impl Iterator<Item = NameId> + '_ {
        self.axioms_used.iter().copied()
    }

    pub(crate) fn ensure_expr_intern_ready(&mut self) {
        self.exprs.ensure_interned_for_fork();
    }

    pub(crate) fn invalidate_tc_cache(&mut self) {
        self.tc_saved.0 = None;
        self.sealed_plans = None;
    }

    pub(crate) fn remove_constant(&mut self, name: NameId) {
        if let Some(&pos) = self.const_idx.get(name as usize)
            && pos != u32::MAX
        {
            self.const_idx[name as usize] = u32::MAX;
            let _ = self.const_vec.remove(pos as usize);
            for i in (pos as usize)..self.const_vec.len() {
                let nm = self.const_vec[i].name;
                self.const_idx[nm as usize] = i as u32;
            }
            self.tc_saved.0 = None;
            self.sealed_plans = None;
        }
        let _ = self.sigs.remove(&name);
        let _ = self.axioms_used.remove(&name);
    }

    fn build_sealed_plans(&self) -> SealedPlans {
        let n = self.const_vec.len();
        let mut ind_total_arity = vec![u16::MAX; n];
        let mut def_lam_arity = vec![0u8; n];
        let mut def_projs = vec![
            DefProjPlan {
                struct_name: 0,
                fields_start: u32::MAX,
                arity: 0,
                num_fields: 0,
                proj_idx: 0,
            };
            n
        ];
        let mut def_proj_fields = Vec::new();
        let mut struct_plans = vec![
            StructFieldPlan {
                ctor_name: 0,
                num_params: 0,
                num_fields: 0,
                always_nonzero_sort: false,
                fields_start: u32::MAX,
            };
            n
        ];
        let mut struct_fields = Vec::new();
        let mut args_buf = Vec::with_capacity(16);

        for (oid, info) in self.const_vec.iter().enumerate() {
            if let DeclKind::Inductive {
                num_params,
                num_indices,
                ref ctors,
                ref all,
                ..
            } = info.kind
            {
                let tot = num_params.saturating_add(num_indices);
                if tot < u32::from(u16::MAX) {
                    ind_total_arity[oid] = tot as u16;
                }
                if num_indices == 0
                    && num_params <= 16
                    && all.len() == 1
                    && ctors.len() == 1
                    && let Some(cinfo) = self.get(ctors[0])
                    && let DeclKind::Constructor {
                        num_params: c_np,
                        num_fields: nf,
                        ..
                    } = cinfo.kind
                    && c_np == num_params
                    && nf > 0
                    && nf <= 48
                    && cinfo.level_params == info.level_params
                {
                    let mut ity = info.ty;
                    let mut ok_ind = true;
                    for _ in 0..num_params {
                        let ie = self.exprs.entry(ity);
                        if (ie.w0 & 0xF) as u8 != TAG_PI {
                            ok_ind = false;
                            break;
                        }
                        ity = ie.w2;
                    }
                    let ie = self.exprs.entry(ity);
                    let always_nz = ok_ind
                        && (ie.w0 & 0xF) as u8 == TAG_SORT
                        && self.levels.is_always_nonzero(ie.w1);
                    let mut cty = cinfo.ty;
                    let mut ok_c = true;
                    for _ in 0..num_params {
                        let ce = self.exprs.entry(cty);
                        if (ce.w0 & 0xF) as u8 != TAG_PI {
                            ok_c = false;
                            break;
                        }
                        cty = ce.w2;
                    }
                    if ok_c {
                        let sf_start = struct_fields.len() as u32;
                        let mut tmp = Vec::with_capacity(nf as usize);
                        for fi in 0..nf {
                            let ce = self.exprs.entry(cty);
                            if (ce.w0 & 0xF) as u8 != TAG_PI {
                                ok_c = false;
                                break;
                            }
                            let fdom = ce.w1;
                            let non_dep = fi == 0
                                || ((num_params + fi) < 63
                                    && self.exprs.loose_bvar_range(fdom) <= num_params + fi
                                    && self
                                        .exprs
                                        .bvar_mask63(fdom)
                                        .is_some_and(|m| (m & ((1u64 << fi) - 1)) == 0));
                            tmp.push((fdom, non_dep));
                            cty = ce.w2;
                        }
                        if ok_c {
                            struct_fields.extend_from_slice(&tmp);
                            struct_plans[oid] = StructFieldPlan {
                                ctor_name: ctors[0],
                                num_params: num_params as u16,
                                num_fields: nf as u16,
                                always_nonzero_sort: always_nz,
                                fields_start: sf_start,
                            };
                        }
                    }
                }
            } else if info.safety == Safety::Safe
                && !self.is_nat_backed(info.name)
                && let DeclKind::Def {
                    value: Some(body), ..
                } = info.kind
            {
                let mut cur = body;
                let mut r = 0u16;
                while r < 64 && (self.exprs.entry(cur).w0 & 0xF) as u8 == TAG_LAM {
                    cur = self.exprs.entry(cur).w2;
                    r += 1;
                }
                def_lam_arity[oid] = r as u8;
                if r <= 32 {
                    let ce = self.exprs.entry(cur);
                    if (ce.w0 & 0xF) as u8 == TAG_PROJ && ce.w2 < u32::from(u16::MAX) {
                        def_projs[oid] = DefProjPlan {
                            struct_name: ce.w1,
                            fields_start: ce.w3,
                            arity: r,
                            num_fields: 0,
                            proj_idx: ce.w2 as u16,
                        };
                    } else {
                        args_buf.clear();
                        let head = self.exprs.unfold_apps(cur, &mut args_buf);
                        let he = self.exprs.entry(head);
                        if (he.w0 & 0xF) as u8 == TAG_CONST
                            && let Some(cinfo) = self.get(he.w1)
                            && cinfo.order_id < info.order_id
                            && let DeclKind::Constructor {
                                induct,
                                num_params,
                                num_fields,
                                ..
                            } = cinfo.kind
                            && num_fields > 0
                            && args_buf.len() == (num_params + num_fields) as usize
                        {
                            let f_start = def_proj_fields.len() as u32;
                            def_proj_fields.extend_from_slice(&args_buf[num_params as usize..]);
                            def_projs[oid] = DefProjPlan {
                                struct_name: induct,
                                fields_start: f_start,
                                arity: r,
                                num_fields: num_fields as u16,
                                proj_idx: 0,
                            };
                        }
                    }
                }
            }
        }

        let mut rel_state = Vec::with_capacity(n);
        let mut rel_untyped = Vec::with_capacity(n);
        let mut rel_typed = Vec::with_capacity(n);
        let mut mono_ground = Vec::with_capacity(n);
        for _ in 0..n {
            rel_state.push(AtomicU8::new(0));
            rel_untyped.push(AtomicU64::new(0));
            rel_typed.push(AtomicU64::new(0));
            mono_ground.push(AtomicU64::new(0));
        }

        SealedPlans {
            pin_ceiling: self.pin_order_ceiling(),
            name_to_order: self.const_idx.clone(),
            ind_total_arity,
            def_lam_arity,
            def_projs,
            def_proj_fields,
            struct_plans,
            struct_fields,
            rel_state,
            rel_untyped,
            rel_typed,
            mono_ground,
        }
    }

    /// Seals shared arenas for zero-copy parallel worker sessions.
    pub fn seal_shared(&mut self) {
        self.tc_saved.0 = None;
        self.levels.seal_shared();
        self.exprs.seal_shared();
        self.sealed_plans = Some(Arc::new(self.build_sealed_plans()));
    }

    pub(crate) fn pin_order_ceiling(&self) -> u32 {
        let mut pin = if self.nat_verified_at != u32::MAX {
            self.nat_verified_at
        } else {
            0
        };
        let w = &self.wk;
        for nm in [
            w.nat,
            w.nat_zero,
            w.nat_succ,
            w.bool_ty,
            w.bool_false,
            w.bool_true,
            w.string_ty,
            w.string_mk,
            w.string_of_list,
            w.char_ty,
            w.char_of_nat,
            w.list_ty,
            w.list_nil,
            w.list_cons,
        ] {
            if let Some(i) = self.get(nm) {
                pin = pin.max(i.order_id + 1);
            }
        }
        pin
    }

    /// Captures a single-owner [`EnvMark`] watermark for O(|delta|) rollback.
    pub fn checkpoint(&mut self) -> EnvMark {
        if let Some((sc, sn)) = self.sealed_watermark {
            assert!(
                self.const_vec.len() == sc
                    && self.names.len() == sn
                    && self.exprs.overlay_is_empty()
                    && self.levels.overlay_is_empty(),
                "nested checkpoint with dirty overlay is forbidden; rollback first"
            );
        }
        self.seal_shared();
        self.sealed_watermark = Some((self.const_vec.len(), self.names.len()));
        EnvMark {
            names_mark: self.names.mark(),
            const_log_len: self.const_vec.len(),
            base_expr_nodes: self.exprs.base_len(),
            base_level_len: self.levels.base_len(),
            nat_verified: self.nat_verified,
            bool_verified: self.bool_verified,
            quot_initialized: self.quot_initialized,
        }
    }

    pub(crate) fn commit_checkpoint(&mut self) {
        self.sealed_watermark = None;
    }

    /// Rolls the environment back to `mark`.
    pub fn rollback(&mut self, mark: &EnvMark) {
        self.rollback_with(mark, |_| {});
    }

    /// Rolls the environment back to `mark`, invoking `on_remove` for each delta `NameId`.
    pub fn rollback_with(&mut self, mark: &EnvMark, mut on_remove: impl FnMut(NameId)) {
        assert_eq!(self.exprs.base_len(), mark.base_expr_nodes);
        assert_eq!(self.levels.base_len(), mark.base_level_len);
        if mark.const_log_len < self.const_vec.len() {
            for info in self.const_vec.drain(mark.const_log_len..).rev() {
                let name = info.name;
                if let Some(slot) = self.const_idx.get_mut(name as usize) {
                    *slot = u32::MAX;
                }
                let _ = self.sigs.remove(&name);
                let _ = self.axioms_used.remove(&name);
                on_remove(name);
            }
        }
        self.names.rewind(mark.names_mark);
        self.const_idx.truncate(self.names.len());
        self.levels.reset_overlay();
        self.exprs.reset_worker_overlay();
        self.nat_verified = mark.nat_verified;
        if !self.nat_verified {
            self.nat_verified_at = u32::MAX;
        }
        self.bool_verified = mark.bool_verified;
        self.quot_initialized = mark.quot_initialized;
        self.sealed_plans = None;
        if let Some(ref mut s) = self.tc_saved.0 {
            s.reset_all();
        }
    }

    /// Attaches surface binder signature metadata for constant `name`.
    pub fn set_sig_meta(&mut self, name: NameId, meta: DeclSigMeta) {
        if !meta.params.is_empty() || !meta.val_binders.is_empty() {
            self.sigs.insert(name, meta);
        }
    }

    /// Looks up surface binder signature metadata for constant `name`.
    pub fn get_sig_meta(&self, name: NameId) -> Option<&DeclSigMeta> {
        self.sigs.get(&name)
    }

    /// Runs a single-threaded typechecker pass inside a transient expression overlay when sealed.
    pub fn with_transient_tc<R>(
        &mut self,
        f: impl FnOnce(&mut crate::tc::TypeChecker<'_>) -> R,
    ) -> R {
        if !self.exprs.has_base() {
            return self.with_tc(f);
        }
        let scope = self.exprs.begin_transient_scope();
        let res = self.with_tc(f);
        if self.exprs.end_transient_scope(scope)
            && let Some(ref mut s) = self.tc_saved.0
        {
            s.reset_all();
        }
        res
    }

    /// Runs a single-threaded typechecker pass reusing persistent closed-term caches.
    pub fn with_tc<R>(&mut self, f: impl FnOnce(&mut crate::tc::TypeChecker<'_>) -> R) -> R {
        let exprs = std::mem::replace(&mut self.exprs, ExprArena::empty_placeholder());
        let levels = std::mem::replace(&mut self.levels, LevelArena::empty_placeholder());
        let saved = self
            .tc_saved
            .0
            .take()
            .map(|b| *b)
            .unwrap_or_else(SavedTcState::new);
        let ceil = self.const_vec.len() as u32;
        let mut tc = crate::tc::TypeChecker::from_saved(self, exprs, levels, saved, ceil);
        let res = f(&mut tc);
        let (exprs, levels, saved) = tc.into_parts();
        self.exprs = exprs;
        self.levels = levels;
        self.tc_saved.0 = Some(Box::new(saved));
        res
    }

    /// Runs a persistent local-context [`crate::tc::ScopedTcSession`].
    pub fn with_scoped_tc<R>(
        &mut self,
        f: impl FnOnce(&mut crate::tc::ScopedTcSession<'_>) -> R,
    ) -> R {
        let exprs = std::mem::replace(&mut self.exprs, ExprArena::empty_placeholder());
        let levels = std::mem::replace(&mut self.levels, LevelArena::empty_placeholder());
        let saved = self
            .tc_saved
            .0
            .take()
            .map(|b| *b)
            .unwrap_or_else(SavedTcState::new);
        let ceil = self.const_vec.len() as u32;
        let mut sess = crate::tc::ScopedTcSession::from_saved(self, exprs, levels, saved, ceil);
        let res = f(&mut sess);
        let (exprs, levels, saved) = sess.into_parts();
        self.exprs = exprs;
        self.levels = levels;
        self.tc_saved.0 = Some(Box::new(saved));
        res
    }

    /// Number of admitted constants in the environment.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.const_vec.len()
    }

    /// Returns `true` when no constants have been admitted.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.const_vec.is_empty()
    }

    /// Looks up a constant by [`NameId`].
    #[inline(always)]
    pub fn get(&self, name: NameId) -> Option<&ConstantInfo> {
        let idx = *self.const_idx.get(name as usize)?;
        (idx != u32::MAX).then(|| &self.const_vec[idx as usize])
    }

    /// Looks up a constant visible strictly before `order_ceiling`.
    #[inline(always)]
    pub fn get_visible(&self, name: NameId, order_ceiling: u32) -> Option<&ConstantInfo> {
        self.get(name).filter(|info| info.order_id < order_ceiling)
    }

    /// Returns `true` if `name` is already declared.
    #[inline(always)]
    pub fn contains(&self, name: NameId) -> bool {
        self.const_idx
            .get(name as usize)
            .is_some_and(|&i| i != u32::MAX)
    }

    /// Sorted list of axiom names present in the environment.
    pub fn axiom_names(&self) -> Vec<String> {
        let mut out: Vec<String> = self
            .axioms_used
            .iter()
            .map(|&n| self.names.display(n))
            .collect();
        out.sort();
        out
    }

    /// Inserts a newly verified [`ConstantInfo`], rejecting duplicate declarations.
    pub fn insert(&mut self, mut info: ConstantInfo) -> Result<(), KernelError> {
        if self.contains(info.name) {
            return Err(KernelError::new(
                Some(self.names.display(info.name)),
                "duplicate declaration name",
            ));
        }
        let idx = self.const_vec.len() as u32;
        info.order_id = idx;
        if matches!(info.kind, DeclKind::Axiom) {
            self.axioms_used.insert(info.name);
        }
        let is_quot = matches!(info.kind, DeclKind::Quot(_));
        let name = info.name;
        if (name as usize) >= self.const_idx.len() {
            self.const_idx
                .resize((name as usize + 1).next_power_of_two(), u32::MAX);
        }
        self.const_idx[name as usize] = idx;
        self.const_vec.push(info);
        let wk = self.wk;
        if is_quot
            || [
                wk.string_of_list,
                wk.string_mk,
                wk.list_cons,
                wk.list_nil,
                wk.char_ty,
                wk.char_of_nat,
            ]
            .contains(&name)
        {
            self.tc_saved.0 = None;
        }
        if name == wk.nat_succ || name == wk.nat {
            let prev = self.nat_verified;
            self.refresh_nat_verified();
            if self.nat_verified != prev {
                self.tc_saved.0 = None;
            }
        }
        if name == wk.bool_true || name == wk.bool_ty {
            let prev = self.bool_verified;
            self.refresh_bool_verified();
            if self.bool_verified != prev {
                self.tc_saved.0 = None;
            }
        }
        Ok(())
    }

    fn refresh_nat_verified(&mut self) {
        let Some(ind) = self.get(self.wk.nat) else {
            return;
        };
        if ind.safety == Safety::Safe
            && ind.level_params.is_empty()
            && self.exprs.kind(ind.ty) == ExprKind::Sort(LevelArena::ONE)
            && matches!(&ind.kind, DeclKind::Inductive { num_params: 0, num_indices: 0, ctors, all, .. }
                if all.as_slice() == [self.wk.nat] && ctors.as_slice() == [self.wk.nat_zero, self.wk.nat_succ])
            && self.get(self.wk.nat_zero).is_some_and(|z| {
                matches!(
                    z.kind,
                    DeclKind::Constructor {
                        num_fields: 0,
                        cidx: 0,
                        ..
                    }
                )
            })
            && let Some(s) = self.get(self.wk.nat_succ)
            && matches!(
                s.kind,
                DeclKind::Constructor {
                    num_fields: 1,
                    cidx: 1,
                    ..
                }
            )
            && let ExprKind::Pi(_, _, dom, cod) = self.exprs.kind(s.ty)
            && matches!((self.exprs.kind(dom), self.exprs.kind(cod)),
                (ExprKind::Const(dn, ds), ExprKind::Const(cn, cs)) if dn == self.wk.nat && cn == self.wk.nat && ds.is_empty() && cs.is_empty())
        {
            self.nat_verified = true;
            self.nat_verified_at = self.const_vec.len() as u32;
        }
    }

    fn refresh_bool_verified(&mut self) {
        let Some(ind) = self.get(self.wk.bool_ty) else {
            return;
        };
        if ind.safety == Safety::Safe
            && ind.level_params.is_empty()
            && matches!(self.exprs.kind(ind.ty), ExprKind::Sort(u) if self.levels.get(u) == LevelData::Succ(LevelArena::ZERO))
            && matches!(&ind.kind, DeclKind::Inductive { num_params: 0, num_indices: 0, ctors, all, .. }
                if all.as_slice() == [self.wk.bool_ty] && ctors.as_slice() == [self.wk.bool_false, self.wk.bool_true])
            && self.get(self.wk.bool_false).is_some_and(|b| {
                matches!(
                    b.kind,
                    DeclKind::Constructor {
                        num_fields: 0,
                        cidx: 0,
                        ..
                    }
                )
            })
            && self.get(self.wk.bool_true).is_some_and(|b| {
                matches!(
                    b.kind,
                    DeclKind::Constructor {
                        num_fields: 0,
                        cidx: 1,
                        ..
                    }
                )
            })
        {
            self.bool_verified = true;
        }
    }

    #[inline(always)]
    pub(crate) fn nat_wf(&self) -> (u32, u32) {
        (self.nat_verified_at, 0)
    }

    #[inline(always)]
    pub(crate) fn str_wf(&self) -> (u32, u32) {
        let mo = match (self.nat_verified, self.get(self.wk.string_ty)) {
            (true, Some(si)) => self.nat_verified_at.max(si.order_id.saturating_add(1)),
            _ => u32::MAX,
        };
        (mo, 0)
    }

    #[inline(always)]
    pub(crate) fn sort_wf(&self, u: LevelId) -> (u32, u32) {
        (0, fold_pm(self.levels.param_mask(u)))
    }

    #[inline(always)]
    pub(crate) fn const_wf(&self, cname: NameId, us: &[LevelId]) -> (u32, u32) {
        match self.get(cname) {
            Some(i) if i.safety == Safety::Safe && us.len() == i.level_params.len() => {
                let pm = us
                    .iter()
                    .fold(0u32, |m, u| m | fold_pm(self.levels.param_mask(*u)));
                (i.order_id.saturating_add(1), pm)
            }
            _ => (u32::MAX, 0),
        }
    }

    /// Propagates O(1) bottom-up `(safe_max_order, param_mask)` summary when `e` is constructed.
    #[inline(always)]
    pub fn record_expr_wf(&self, cache: &mut WfCache, e: ExprId) {
        let ent = self.exprs.entry(e);
        let wf = match (ent.w0 & 0xF) as u8 {
            TAG_BVAR | TAG_FVAR => (0, 0),
            TAG_NAT => self.nat_wf(),
            TAG_STR => self.str_wf(),
            TAG_SORT => self.sort_wf(ent.w1),
            TAG_CONST => self.const_wf(
                ent.w1,
                if ent.w3 == 0 {
                    &[]
                } else {
                    self.exprs.level_slice(BankSlice::from_raw(ent.w2, ent.w3))
                },
            ),
            TAG_APP | TAG_LAM | TAG_PI => cache.node_pair(ent.w1, ent.w2),
            TAG_LET => cache.node_triple(ent.w1, ent.w2, ent.w3),
            TAG_PROJ => cache.node_one(ent.w3),
            _ => unreachable!(),
        };
        cache.put(e, wf);
    }

    /// Synchronizes `cache` with expressions appended directly to `self.exprs`
    /// outside bottom-up `"ie"` ingestion (such as quotient/inductive synthesis
    /// or pre-populated session arenas).
    #[inline]
    pub fn sync_wf_cache(&self, cache: &mut WfCache) {
        let target = self.exprs.len();
        let start = cache.len();
        if start < target {
            for raw in (start as u32)..(target as u32) {
                self.record_expr_wf(cache, raw);
            }
        }
    }

    /// Monotonic-ceiling well-formedness check sharing an O(|E|) causal & 64-bit universe [`WfCache`].
    pub fn check_expr_wf_monotonic(
        &self,
        e: ExprId,
        level_params: &[NameId],
        caller_safety: Safety,
        order_ceiling: u32,
        allowed_self: &[NameId],
        cache: &mut WfCache,
    ) -> Result<(), KernelError> {
        if self.exprs.loose_bvar_range(e) != 0 {
            return Err(KernelError::new(
                None,
                "expression contains loose bound variables",
            ));
        }
        let allowed_mask = (self.levels.allowed_param_mask(level_params) as u32) & !(1u32 << 31);
        let root_idx = e as usize;
        if let Some(rn) = cache.nodes.get(root_idx)
            && rn.order != u32::MAX
            && rn.order <= order_ceiling
            && (rn.params & !allowed_mask) == 0
        {
            return Ok(());
        }
        cache.ensure_cap(self.exprs.len());
        cache.clear_visited();
        let can_promote = caller_safety == Safety::Safe && allowed_self.is_empty();
        cache.stack.push((e, false));
        let res = (|| -> Result<(), KernelError> {
            while let Some((cur, post)) = cache.stack.pop() {
                let idx = cur as usize;
                if post {
                    if can_promote {
                        self.record_expr_wf(cache, cur);
                    }
                    continue;
                }
                let cn = cache.nodes[idx];
                if cn.order != u32::MAX
                    && cn.order <= order_ceiling
                    && (cn.params & !allowed_mask) == 0
                {
                    continue;
                }
                let (word, bit) = (idx >> 6, 1u64 << (cur & 63));
                if (cache.visited[word] & bit) != 0 {
                    continue;
                }
                if cache.visited[word] == 0 {
                    cache.touched.push(word);
                }
                cache.visited[word] |= bit;
                if can_promote {
                    cache.stack.push((cur, true));
                }
                match self.exprs.kind(cur) {
                    ExprKind::BVar(_) | ExprKind::FVar(_) => {}
                    ExprKind::NatVal(_) if !self.nat_verified => {
                        return Err(KernelError::new(
                            None,
                            "Nat literal used before valid Nat type",
                        ));
                    }
                    ExprKind::StrVal(_)
                        if !self.nat_verified || !self.contains(self.wk.string_ty) =>
                    {
                        return Err(KernelError::new(
                            None,
                            "String literal used before String/Nat types",
                        ));
                    }
                    ExprKind::NatVal(_) | ExprKind::StrVal(_) => {}
                    ExprKind::Sort(u) if !self.levels.check_params(u, level_params) => {
                        return Err(KernelError::new(
                            None,
                            "undeclared universe parameter in Sort",
                        ));
                    }
                    ExprKind::Sort(_) => {}
                    ExprKind::Const(name, sl) => {
                        let Some(info) = self.get(name) else {
                            return Err(KernelError::new(
                                None,
                                format!("unknown constant `{}`", self.names.display(name)),
                            ));
                        };
                        if info.order_id >= order_ceiling && !allowed_self.contains(&name) {
                            return Err(KernelError::new(
                                None,
                                format!(
                                    "forward reference to constant `{}`",
                                    self.names.display(name)
                                ),
                            ));
                        }
                        if caller_safety == Safety::Safe && info.safety == Safety::Partial {
                            return Err(KernelError::new(
                                None,
                                format!(
                                    "safe declaration references partial constant `{}`",
                                    self.names.display(name)
                                ),
                            ));
                        }
                        if caller_safety != Safety::Unsafe && info.safety == Safety::Unsafe {
                            return Err(KernelError::new(
                                None,
                                format!(
                                    "non-unsafe declaration references unsafe constant `{}`",
                                    self.names.display(name)
                                ),
                            ));
                        }
                        let us = self.exprs.level_slice(sl);
                        if us.len() != info.level_params.len() {
                            return Err(KernelError::new(
                                None,
                                format!(
                                    "universe level arity mismatch on `{}`",
                                    self.names.display(name)
                                ),
                            ));
                        }
                        if us
                            .iter()
                            .any(|&u| !self.levels.check_params(u, level_params))
                        {
                            return Err(KernelError::new(
                                None,
                                format!(
                                    "undeclared universe parameter in `{}`",
                                    self.names.display(name)
                                ),
                            ));
                        }
                    }
                    ExprKind::App(f, a) | ExprKind::Lam(_, _, f, a) | ExprKind::Pi(_, _, f, a) => {
                        cache.stack.extend([(a, false), (f, false)]);
                    }
                    ExprKind::Let(_, t, v, b) => {
                        cache.stack.extend([(b, false), (v, false), (t, false)])
                    }
                    ExprKind::Proj(_, _, s) => cache.stack.push((s, false)),
                }
            }
            Ok(())
        })();
        cache.clear_visited();
        res
    }

    /// Checks static well-formedness against all currently admitted constants.
    pub fn check_expr_wf(
        &self,
        e: ExprId,
        level_params: &[NameId],
        caller_safety: Safety,
    ) -> Result<(), KernelError> {
        self.check_expr_wf_monotonic(
            e,
            level_params,
            caller_safety,
            u32::MAX,
            &[],
            &mut WfCache::new(),
        )
    }
}

impl Environment {
    #[inline]
    pub(crate) fn lookup_visible<'a>(
        &'a self,
        local: Option<&'a FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
    ) -> Option<&'a ConstantInfo> {
        if let Some(lc) = local
            && let Some(info) = lc.get(&cname)
        {
            return Some(info);
        }
        self.get_visible(cname, ceil)
    }

    #[inline]
    pub(crate) fn nat_binop(&self, cname: NameId) -> Option<crate::nat::NatOp> {
        use crate::nat::NatOp;
        let wk = &self.wk;
        Some(match cname {
            c if c == wk.nat_add => NatOp::Add,
            c if c == wk.nat_sub => NatOp::Sub,
            c if c == wk.nat_mul => NatOp::Mul,
            c if c == wk.nat_pow => NatOp::Pow,
            c if c == wk.nat_div => NatOp::Div,
            c if c == wk.nat_mod => NatOp::Mod,
            c if c == wk.nat_gcd => NatOp::Gcd,
            c if c == wk.nat_land => NatOp::Land,
            c if c == wk.nat_lor => NatOp::Lor,
            c if c == wk.nat_xor => NatOp::Xor,
            c if c == wk.nat_shl => NatOp::Shl,
            c if c == wk.nat_shr => NatOp::Shr,
            c if c == wk.nat_beq => NatOp::Beq,
            c if c == wk.nat_ble => NatOp::Ble,
            _ => return None,
        })
    }

    #[inline]
    pub(crate) fn is_nat_prim(&self, cname: NameId) -> bool {
        cname == self.wk.nat_succ || self.nat_binop(cname).is_some()
    }

    #[inline]
    pub(crate) fn is_nat_backed(&self, cname: NameId) -> bool {
        self.is_nat_prim(cname)
            || matches!(self.names.get(cname), NameData::Str(p, _) | NameData::Num(p, _) if self.is_nat_prim(p))
    }

    pub(crate) fn single_ctor_struct<'a>(
        &'a self,
        local: Option<&'a FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        ind_name: NameId,
        allow_rec: bool,
    ) -> Option<(&'a ConstantInfo, NameId, u32, u32)> {
        let ind_info = self.lookup_visible(local, ceil, ind_name)?;
        let DeclKind::Inductive {
            num_params,
            num_indices: 0,
            ref ctors,
            is_rec,
            ..
        } = ind_info.kind
        else {
            return None;
        };
        if !allow_rec && is_rec {
            return None;
        }
        let &[ctor_name] = ctors.as_slice() else {
            return None;
        };
        let DeclKind::Constructor {
            num_params: cp,
            num_fields,
            ..
        } = self.lookup_visible(local, ceil, ctor_name)?.kind
        else {
            return None;
        };
        (cp == num_params).then_some((ind_info, ctor_name, num_params, num_fields))
    }

    pub(crate) fn is_partial_eta_cand(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
        len: u32,
    ) -> bool {
        let Some(info) = self.lookup_visible(local, ceil, cname) else {
            return false;
        };
        match &info.kind {
            DeclKind::Constructor {
                induct,
                num_params,
                num_fields,
                ..
            } => {
                len < num_params + num_fields
                    && self
                        .single_ctor_struct(local, ceil, *induct, false)
                        .is_some()
            }
            DeclKind::Recursor {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                k,
                ..
            } => {
                len <= num_params + num_motives + num_minors + num_indices
                    && (*k
                        || (all.len() == 1
                            && self
                                .single_ctor_struct(local, ceil, all[0], false)
                                .is_some()))
            }
            _ => false,
        }
    }

    fn strip_pis(exprs: &ExprArena, mut ty: ExprId, n: usize) -> Option<ExprId> {
        for _ in 0..n {
            let ce = exprs.entry(ty);
            ((ce.w0 & 0xF) as u8 == TAG_PI).then_some(())?;
            ty = ce.w2;
        }
        Some(ty)
    }

    pub(crate) fn const_pos_sort(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprArena,
        levels: &LevelArena,
        cname: NameId,
        len: usize,
    ) -> bool {
        self.lookup_visible(local, ceil, cname)
            .and_then(|i| Self::strip_pis(exprs, i.ty, len))
            .is_some_and(|s| {
                let se = exprs.entry(s);
                (se.w0 & 0xF) as u8 == TAG_SORT && levels.is_always_nonzero(se.w1)
            })
    }

    pub(crate) fn const_not_proof(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprArena,
        levels: &LevelArena,
        cname: NameId,
        len: u32,
    ) -> bool {
        let Some(cod) = self
            .lookup_visible(local, ceil, cname)
            .and_then(|i| Self::strip_pis(exprs, i.ty, len as usize))
        else {
            return false;
        };
        if (exprs.entry(cod).w0 & 0xF) as u8 == TAG_SORT {
            return true;
        }
        let (h, arity) = exprs.app_head_and_arity(cod);
        let he = exprs.entry(h);
        (he.w0 & 0xF) as u8 == TAG_CONST
            && self.const_pos_sort(local, ceil, exprs, levels, he.w1, arity)
    }

    fn codomain_is_prop(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprArena,
        mut cur: ExprId,
        mut rem: usize,
        mut depth: u8,
    ) -> bool {
        loop {
            while rem > 0 && (exprs.entry(cur).w0 & 0xF) as u8 == TAG_PI {
                cur = exprs.entry(cur).w2;
                rem -= 1;
            }
            let ce = exprs.entry(cur);
            let tag = (ce.w0 & 0xF) as u8;
            if rem == 0 && tag == TAG_SORT {
                return ce.w1 == LevelArena::ZERO;
            }
            if tag == TAG_LET {
                cur = ce.w3;
                continue;
            }
            if depth >= 4 {
                return false;
            }
            let (h, app_arity) = exprs.app_head_and_arity(cur);
            let he = exprs.entry(h);
            if (he.w0 & 0xF) as u8 != TAG_CONST {
                return false;
            }
            let Some(&DeclKind::Def {
                value: Some(mut body),
                ..
            }) = self.lookup_visible(local, ceil, he.w1).map(|i| &i.kind)
            else {
                return false;
            };
            for _ in 0..app_arity {
                let be = exprs.entry(body);
                if (be.w0 & 0xF) as u8 != TAG_LAM {
                    return false;
                }
                body = be.w2;
            }
            cur = body;
            depth += 1;
        }
    }

    fn is_syn_prop(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprArena,
        mut e: ExprId,
        doms: &mut Vec<ExprId>,
    ) -> bool {
        let ent = exprs.entry(e);
        let etag = (ent.w0 & 0xF) as u8;
        if etag == TAG_PI || etag == TAG_LET {
            doms.push(ent.w1);
            let next = if etag == TAG_PI { ent.w2 } else { ent.w3 };
            let r = self.is_syn_prop(local, ceil, exprs, next, doms);
            doms.pop();
            return r;
        }
        let mut arity = 0usize;
        while (exprs.entry(e).w0 & 0xF) as u8 == TAG_APP {
            (e, arity) = (exprs.entry(e).w1, arity + 1);
        }
        let he = exprs.entry(e);
        let head_ty = match (he.w0 & 0xF) as u8 {
            TAG_CONST => match self.lookup_visible(local, ceil, he.w1) {
                Some(info) => info.ty,
                None => return false,
            },
            TAG_BVAR => match doms.len().checked_sub(he.w1 as usize + 1) {
                Some(i) => doms[i],
                None => return false,
            },
            _ => return false,
        };
        self.codomain_is_prop(local, ceil, exprs, head_ty, arity, 0)
    }

    #[inline(always)]
    pub(crate) fn valid_nat_def(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
    ) -> bool {
        self.lookup_visible(local, ceil, cname).is_some_and(|i| {
            i.safety == Safety::Safe
                && i.level_params.is_empty()
                && matches!(i.kind, DeclKind::Def { value: Some(_), .. })
        })
    }

    pub(crate) fn val_not_proof(
        &self,
        bank: &ValueBank,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprArena,
        levels: &LevelArena,
        v: ValId,
    ) -> bool {
        let m_ty = bank.memo(v).ty;
        if m_ty != NONE {
            let ty_v = m_ty & !CHECKED_BIT;
            if matches!(bank.decode(ty_v), crate::expr::Val::Sort(_)) {
                return true;
            }
            let s_ty = bank.memo(ty_v).ty;
            if s_ty != NONE
                && let crate::expr::Val::Sort(l) = bank.decode(s_ty & !CHECKED_BIT)
            {
                return levels.is_always_nonzero(l);
            }
        }
        match bank.decode(v) {
            crate::expr::Val::Sort(_)
            | crate::expr::Val::Pi(..)
            | crate::expr::Val::NatSmall(_)
            | crate::expr::Val::NatBig(_)
            | crate::expr::Val::Str(_) => true,
            crate::expr::Val::Neu(Head::Const(cname, _), _, len) => {
                self.const_not_proof(local, ceil, exprs, levels, cname, len)
            }
            crate::expr::Val::Neu(Head::Local(lidx), _, 0) => {
                match bank.decode(bank.locals[lidx as usize].1) {
                    crate::expr::Val::Sort(_) => true,
                    crate::expr::Val::Neu(Head::Const(tc_name, _), _, len) => {
                        self.const_pos_sort(local, ceil, exprs, levels, tc_name, len as usize)
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub(crate) fn const_relevant_mask64(
        &self,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprArena,
        cname: NameId,
        count: usize,
        typed: bool,
    ) -> u64 {
        let capped = count.min(64);
        let mut mask = if capped == 64 {
            u64::MAX
        } else {
            (1u64 << capped) - 1
        };
        if self.is_nat_prim(cname) {
            return mask;
        }
        let Some(info) = self.lookup_visible(local, ceil, cname) else {
            return mask;
        };
        if let DeclKind::Def {
            value: Some(mut body),
            ..
        } = info.kind
        {
            let mut consumed = 0usize;
            while consumed < capped && (exprs.entry(body).w0 & 0xF) as u8 == TAG_LAM {
                (body, consumed) = (exprs.entry(body).w2, consumed + 1);
            }
            if consumed > 0
                && let Some(mut rem) = exprs.bvar_mask63(body)
            {
                mask &= !if consumed == 64 {
                    u64::MAX
                } else {
                    (1u64 << consumed) - 1
                };
                while rem != 0 {
                    let j = rem.trailing_zeros() as usize;
                    rem &= rem - 1;
                    if let Some(arg_i) = consumed.checked_sub(j + 1) {
                        mask |= 1u64 << arg_i;
                    }
                }
            }
        }
        if typed {
            let (mut ty, mut doms) = (info.ty, Vec::new());
            for i in 0..capped {
                let te = exprs.entry(ty);
                if (te.w0 & 0xF) as u8 != TAG_PI {
                    break;
                }
                if ((mask >> i) & 1) != 0 && self.is_syn_prop(local, ceil, exprs, te.w1, &mut doms)
                {
                    mask &= !(1u64 << i);
                }
                doms.push(te.w1);
                ty = te.w2;
            }
        }
        mask
    }
}

/// Persistent local-context [`crate::tc::TypeChecker`] session preserving caches across binder scopes.
pub struct ScopedTcSession<'env> {
    /// Underlying persistent kernel [`crate::tc::TypeChecker`].
    pub tc: crate::tc::TypeChecker<'env>,
    scope_fvars: Vec<FVarId>,
    scope_fvar_exprs: Vec<ExprId>,
}

impl<'env> ScopedTcSession<'env> {
    /// Creates a new [`ScopedTcSession`] over `env`.
    pub fn new(env: &'env Environment) -> Self {
        Self::with_arenas(env, env.exprs.fork(), env.levels.fork())
    }

    /// Creates a [`ScopedTcSession`] taking ownership of explicit `(exprs, levels)` arenas.
    pub fn with_arenas(env: &'env Environment, exprs: ExprArena, levels: LevelArena) -> Self {
        Self {
            tc: crate::tc::TypeChecker::with_arenas(env, exprs, levels),
            scope_fvars: Vec::new(),
            scope_fvar_exprs: Vec::new(),
        }
    }

    pub(crate) fn from_saved(
        env: &'env Environment,
        exprs: ExprArena,
        levels: LevelArena,
        saved: SavedTcState,
        persist_ceiling: u32,
    ) -> Self {
        Self {
            tc: crate::tc::TypeChecker::from_saved(env, exprs, levels, saved, persist_ceiling),
            scope_fvars: Vec::new(),
            scope_fvar_exprs: Vec::new(),
        }
    }

    pub(crate) fn into_parts(self) -> (ExprArena, LevelArena, SavedTcState) {
        self.tc.into_parts()
    }

    /// Current active binder depth `D`.
    pub fn depth(&self) -> usize {
        self.scope_fvars.len()
    }

    /// Active `FVarId`s ordered outermost-to-innermost.
    pub fn fvars(&self) -> &[FVarId] {
        &self.scope_fvars
    }

    /// Active `FVar` expressions ordered outermost-to-innermost.
    pub fn fvar_exprs(&self) -> &[ExprId] {
        &self.scope_fvar_exprs
    }

    /// Replaces loose `BVar(0..D)` in `bvar_expr` with active `FVar`s.
    pub fn open_bvars(&mut self, bvar_expr: ExprId) -> ExprId {
        if self.scope_fvar_exprs.is_empty() || self.tc.exprs.loose_bvar_range(bvar_expr) == 0 {
            bvar_expr
        } else {
            self.tc
                .exprs
                .instantiate_rev(bvar_expr, &self.scope_fvar_exprs)
        }
    }

    /// Abstracts active `FVar`s `[0..D]` back into `BVar(D-1)..BVar(0)`.
    pub fn close_to_bvars(&mut self, open_expr: ExprId) -> ExprId {
        if self.scope_fvars.is_empty() || !self.tc.exprs.has_fvar(open_expr) {
            open_expr
        } else {
            self.tc.exprs.abstract_fvars(open_expr, &self.scope_fvars)
        }
    }

    /// Pushes a binder written in `BVar` form at depth `D`.
    pub fn push_binder_bvar(
        &mut self,
        dom_bvar: ExprId,
        val_bvar: Option<ExprId>,
    ) -> (FVarId, ExprId) {
        let (d, v) = (
            self.open_bvars(dom_bvar),
            val_bvar.map(|x| self.open_bvars(x)),
        );
        self.push_binder_open(d, v)
    }

    /// Pushes a binder whose domain and optional value are already `FVar`-opened.
    pub fn push_binder_open(
        &mut self,
        dom_open: ExprId,
        val_open: Option<ExprId>,
    ) -> (FVarId, ExprId) {
        let (fv, fv_e) = self.tc.push_local_with_id(dom_open, val_open);
        self.scope_fvars.push(fv);
        self.scope_fvar_exprs.push(fv_e);
        (fv, fv_e)
    }

    /// Pops the innermost binder.
    pub fn pop_binder(&mut self) {
        self.scope_fvars.pop();
        self.scope_fvar_exprs.pop();
    }

    /// Truncates the active binder stack back to `saved_depth`.
    pub fn truncate_binders(&mut self, saved_depth: usize) {
        self.scope_fvars.truncate(saved_depth);
        self.scope_fvar_exprs.truncate(saved_depth);
    }

    fn check_bvar_depth(&self, e: ExprId) -> Result<(), KernelError> {
        if self.tc.exprs.loose_bvar_range(e) as usize > self.scope_fvars.len() {
            return Err(KernelError::new(
                None,
                "expression loose_bvar_range exceeds active binder depth",
            ));
        }
        Ok(())
    }

    /// Infers the `FVar`-opened type of `open_expr`.
    pub fn infer_open(&mut self, open_expr: ExprId) -> Result<ExprId, KernelError> {
        self.tc.infer_type(open_expr)
    }

    /// Infers the `BVar`-scoped type of `bvar_expr` at depth `D`.
    pub fn infer_bvar(&mut self, bvar_expr: ExprId) -> Result<ExprId, KernelError> {
        self.check_bvar_depth(bvar_expr)?;
        let open_e = self.open_bvars(bvar_expr);
        let open_ty = self.tc.infer_type(open_e)?;
        Ok(self.close_to_bvars(open_ty))
    }

    /// Weak-head normalizes `open_expr`.
    pub fn whnf_open(&mut self, open_expr: ExprId) -> Result<ExprId, KernelError> {
        self.tc.whnf(open_expr)
    }

    /// Weak-head normalizes `bvar_expr` at depth `D`.
    pub fn whnf_bvar(&mut self, bvar_expr: ExprId) -> Result<ExprId, KernelError> {
        self.check_bvar_depth(bvar_expr)?;
        let open_e = self.open_bvars(bvar_expr);
        let open_w = self.tc.whnf(open_e)?;
        Ok(self.close_to_bvars(open_w))
    }

    /// Checks typed definitional equality on two `FVar`-opened expressions.
    pub fn is_def_eq_open(&mut self, a_open: ExprId, b_open: ExprId) -> Result<bool, KernelError> {
        self.tc.is_def_eq_typed(a_open, b_open)
    }

    /// Checks typed definitional equality on two `BVar`-scoped expressions at depth `D`.
    pub fn is_def_eq_bvar(&mut self, a_bvar: ExprId, b_bvar: ExprId) -> bool {
        if a_bvar == b_bvar {
            return true;
        }
        if self.check_bvar_depth(a_bvar).is_err() || self.check_bvar_depth(b_bvar).is_err() {
            return false;
        }
        let (oa, ob) = (self.open_bvars(a_bvar), self.open_bvars(b_bvar));
        self.tc.is_def_eq_typed(oa, ob).unwrap_or(false)
    }

    /// Ensures `ty_open` is a `Sort(u)` and returns `u`.
    pub fn ensure_sort_open(&mut self, ty_open: ExprId) -> Result<LevelId, KernelError> {
        self.tc.ensure_type_sort(ty_open)
    }
}

pub(crate) const WORKER_QUOTA_BYTES: usize = 32 * 1024 * 1024;
pub(crate) const OPEN_QUOTA_BYTES: usize = 4 * 1024 * 1024;
pub(crate) const EXTENDED_STACK_BUDGET: usize = 10 * 1024 * 1024;
const GLOBAL_HARD_CAP_BYTES: usize = 4 * 1024 * 1024 * 1024;
static ACTIVE_OVERLAY_BYTES: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

#[inline(never)]
pub(crate) fn stack_addr() -> usize {
    let x = 0usize;
    core::ptr::from_ref(core::hint::black_box(&x)).addr()
}

pub(crate) struct MemQuotaGuard(pub(crate) usize);

impl MemQuotaGuard {
    #[inline(always)]
    pub(crate) fn reset(&mut self) {
        if self.0 != 0 {
            ACTIVE_OVERLAY_BYTES.fetch_sub(self.0, std::sync::atomic::Ordering::Relaxed);
            self.0 = 0;
        }
    }

    #[inline]
    pub(crate) fn update(&mut self, cur: usize) -> bool {
        let prev = core::mem::replace(&mut self.0, cur);
        let tot = if cur >= prev {
            ACTIVE_OVERLAY_BYTES.fetch_add(cur - prev, std::sync::atomic::Ordering::Relaxed)
                + (cur - prev)
        } else {
            ACTIVE_OVERLAY_BYTES
                .fetch_sub(prev - cur, std::sync::atomic::Ordering::Relaxed)
                .saturating_sub(prev - cur)
        };
        tot <= GLOBAL_HARD_CAP_BYTES
    }
}

impl Drop for MemQuotaGuard {
    fn drop(&mut self) {
        self.reset();
    }
}

#[cold]
#[inline(never)]
pub(crate) fn run_on_extended_stack<T: Send>(
    f: impl FnOnce(usize) -> T + Send,
) -> Result<T, Option<String>> {
    let mut serr = None;
    let res = std::thread::scope(|sc| {
        match std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(sc, || f(stack_addr()))
        {
            Ok(h) => h.join().map_err(|_| ()),
            Err(e) => {
                serr = Some(format!("stack extension failed: {e}"));
                Err(())
            }
        }
    });
    res.map_err(|()| serr)
}

/// Lifetime-free parallel worker state owning forked arenas and persistent value caches.
pub struct WorkerTcSession {
    exprs: ExprArena,
    levels: LevelArena,
    saved: Option<SavedTcState>,
    stack_top: usize,
    ext_stack: bool,
}

impl WorkerTcSession {
    /// Creates a worker session from a sealed [`Environment`].
    pub fn new(env: &Environment) -> Self {
        Self {
            exprs: env.exprs.fork(),
            levels: env.levels.fork(),
            saved: Some(SavedTcState::new()),
            stack_top: 0,
            ext_stack: false,
        }
    }

    /// Enables 12 MiB stack budget on dedicated 16 MiB worker threads.
    pub fn set_extended_stack(&mut self) {
        self.ext_stack = true;
    }

    /// Snapshots current accumulated [`crate::perf::TcCounters`].
    pub fn counters(&self) -> crate::perf::TcCounters {
        self.saved.as_ref().expect("saved").counters
    }

    /// Executes `f` against `env` at `order_ceiling` with an optional worker-local constant overlay.
    pub fn with_tc<'a, T>(
        &mut self,
        env: &'a Environment,
        order_ceiling: u32,
        local_consts: Option<&'a FlatMap<NameId, ConstantInfo>>,
        allow_quota_reset: bool,
        f: impl FnOnce(&mut crate::tc::TypeChecker<'a>) -> T,
    ) -> T {
        if self.stack_top == 0 {
            self.stack_top = stack_addr();
        }
        let exprs = std::mem::replace(&mut self.exprs, ExprArena::empty_placeholder());
        let levels = std::mem::replace(&mut self.levels, LevelArena::empty_placeholder());
        let mut tc = crate::tc::TypeChecker::enter_worker(
            env,
            (exprs, levels, self.saved.take().expect("saved")),
            (self.stack_top, self.ext_stack),
            (order_ceiling, local_consts, allow_quota_reset),
        );
        let res = f(&mut tc);
        let s;
        (self.exprs, self.levels, s) = tc.into_parts();
        self.saved = Some(s);
        res
    }

    pub(crate) fn finish_inductive_block(&mut self) {
        if let Some(s) = &mut self.saved {
            s.finish_local_consts();
        }
    }
}

use crate::expr::{
    CHECKED_BIT, Clo, DUMMY_VAL, EMPTY_VENV, ExprEntry, FLAG_HAS_LEVEL_PARAM, FVAR_UID_BIT, Head,
    IDX_MASK, NAT0_VAL, NONE, OPEN_BIT, OpenPinMark, SENTINEL_VALS, SMALL_NAT_CAP, SORT1_VAL,
    VENV_FRAME, VEnvId, VEnvNode, VT_LAM, VT_NATB, VT_NATS, VT_NEU, VT_PI, Val, ValId, ValRaw,
    ValTier, ValueBank, pack_open, pack_sym, pack_u64,
};
use crate::level::{EMPTY_LSLICE, LSliceId, SUB_ID, SubBank, SubId};
use crate::nat::NatLit;
use crate::perf::TcCounters;
use stria::{EpochCache, IdTable, WordMap, hash_u32_pair_slices, hash_u32x2, mix64};

pub(crate) const HOT_NEVER: u32 = 1 << 30;
pub(crate) const HOT_RULE: u32 = 1 << 31;
pub(crate) const V_PFAIL: u8 = 16;

#[derive(Clone, Copy)]
pub(crate) enum DNode {
    Fail,
    Leaf(ValId),
    Split(u16, u32, u16),
}

pub(crate) const APP_MEMO_CAP: usize = 4_096;
pub(crate) const APP_MEMO_MASK: usize = APP_MEMO_CAP - 1;
pub(crate) const MONO_CONST_CAP: usize = 2_048;
pub(crate) const MONO_CONST_MASK: usize = MONO_CONST_CAP - 1;
const SEEN_PI_WORDS: usize = 512;
const SEEN_PI_MASK: usize = SEEN_PI_WORDS - 1;

#[derive(Clone, Copy)]
pub(crate) struct MonoConstSlot {
    pub(crate) cname: u32,
    pub(crate) head_val: u32,
    pub(crate) ty_val: u32,
}

impl MonoConstSlot {
    pub(crate) const EMPTY: Self = Self {
        cname: u32::MAX,
        head_val: NONE,
        ty_val: NONE,
    };
}

#[derive(Clone, Copy)]
pub(crate) struct OpenAppSlot {
    pub(crate) expr_id: u32,
    pub(crate) sub: u32,
    pub(crate) val_env: u32,
    pub(crate) val: u32,
    pub(crate) ty_env: u32,
    pub(crate) ty_enc: u32,
}

impl OpenAppSlot {
    pub(crate) const EMPTY: Self = Self {
        expr_id: u32::MAX,
        sub: 0,
        val_env: 0,
        val: NONE,
        ty_env: 0,
        ty_enc: NONE,
    };
}

pub(crate) struct SavedTcState {
    pub(crate) bank: ValueBank,
    pub(crate) subs: SubBank,
    pub(crate) it: [[IdTable; 3]; 2],
    pub(crate) wm: [WordMap<u32>; 3],
    pub(crate) wm64: [WordMap<u64>; 3],
    pub(crate) wm64_1_keys: Vec<u64>,
    pub(crate) verdicts: [WordMap<u8>; 2],
    pub(crate) rec_rules: FlatMap<(NameId, u32, LSliceId), ValId>,
    pub(crate) ec2: [EpochCache<[u32; 2], u32>; 4],
    pub(crate) ec_open: [EpochCache<u64, u32>; 2],
    pub(crate) app_memo: Vec<OpenAppSlot>,
    pub(crate) mono_consts: Vec<MonoConstSlot>,
    pub(crate) seen_pi: [u64; SEEN_PI_WORDS],
    pub(crate) prunes: EpochCache<(VEnvId, u64), VEnvId>,
    pub(crate) checked_lam: EpochCache<[u32; 4], bool>,
    pub(crate) drules: Vec<(u16, u32)>,
    pub(crate) dnodes: Vec<DNode>,
    pub(crate) dbranches: Vec<(NameId, LSliceId, u16, u16, u32)>,
    pub(crate) dnodes_pinned: usize,
    pub(crate) open_pin: OpenPinMark,
    pub(crate) zeta_memo: [WordMap<u32>; 2],
    pub(crate) fvar_decls: Vec<(ExprId, Option<ExprId>, ValId)>,
    pub(crate) fvar_base: u32,
    pub(crate) next_local_uid: u32,
    pub(crate) derivations: u32,
    pub(crate) last_ceiling: u32,
    pub(crate) last_prims: (bool, bool),
    pub(crate) had_local_consts: bool,
    pub(crate) tainted: bool,
    pub(crate) sealed_plans: Option<Arc<SealedPlans>>,
    pub(crate) counters: TcCounters,
}

impl SavedTcState {
    pub(crate) fn new() -> Self {
        let mut s = Self {
            bank: ValueBank::new(),
            subs: SubBank::new(),
            it: [
                [512, 1_024, 128].map(IdTable::with_capacity),
                [512, 1_024, 128].map(IdTable::with_capacity),
            ],
            wm: [1_024, 1_024, 128].map(WordMap::with_capacity),
            wm64: [512, 256, 128].map(WordMap::with_capacity),
            wm64_1_keys: Vec::with_capacity(128),
            verdicts: [WordMap::with_capacity(512), WordMap::with_capacity(512)],
            rec_rules: FlatMap::with_capacity(128),
            ec2: [4_096, 2_048, 4_096, 2_048].map(EpochCache::with_capacity),
            ec_open: core::array::from_fn(|_| EpochCache::with_capacity(512)),
            app_memo: vec![OpenAppSlot::EMPTY; APP_MEMO_CAP],
            mono_consts: vec![MonoConstSlot::EMPTY; MONO_CONST_CAP],
            seen_pi: [0u64; SEEN_PI_WORDS],
            prunes: EpochCache::with_capacity(1_024),
            checked_lam: EpochCache::with_capacity(2_048),
            drules: Vec::new(),
            dnodes: Vec::new(),
            dbranches: Vec::new(),
            dnodes_pinned: 0,
            open_pin: OpenPinMark::default(),
            zeta_memo: [WordMap::new(), WordMap::new()],
            fvar_decls: Vec::new(),
            fvar_base: 0,
            next_local_uid: 1,
            derivations: 0,
            last_ceiling: 0,
            last_prims: (false, false),
            had_local_consts: false,
            tainted: false,
            sealed_plans: None,
            counters: TcCounters::default(),
        };
        s.seed();
        s
    }

    fn seed(&mut self) {
        for (l, id) in [(LevelArena::ZERO, DUMMY_VAL), (LevelArena::ONE, SORT1_VAL)] {
            self.it[0][0].insert_unique(hash_u64_pair((l as u64) << 32, 0), id);
        }
    }

    #[cold]
    #[inline(never)]
    fn compact_dnodes_open(&mut self) {
        let mut dst_tier = ValTier::default();
        let mut dst_locals = Vec::new();
        let mut vmap = vec![NONE; self.bank.tiers[1].raws.len()];
        let mut emap = vec![NONE; self.bank.tiers[1].venvs.len()];
        let mut lmap = vec![NONE; self.bank.locals.len()];
        for nd in &mut self.dnodes {
            if let DNode::Leaf(r) = *nd {
                *nd = DNode::Leaf(remap_open_template(
                    &self.bank,
                    &mut dst_tier,
                    &mut dst_locals,
                    &mut vmap,
                    &mut emap,
                    &mut lmap,
                    r,
                ));
            }
        }
        self.bank.tiers[1] = dst_tier;
        self.bank.locals = dst_locals;
        self.open_pin = self.bank.open_mark();
        self.dnodes_pinned = self.dnodes.len();
    }

    pub(crate) fn reset_open(&mut self) {
        (self.fvar_base, self.next_local_uid, self.derivations) = (0, 1, 0);
        self.had_local_consts = false;
        self.fvar_decls.clear();
        if self.dnodes.is_empty() {
            self.bank.reset_open();
            self.open_pin = OpenPinMark::default();
            self.dnodes_pinned = 0;
        } else if self.dnodes.len() == self.dnodes_pinned {
            self.bank.truncate_open(self.open_pin);
        } else {
            self.compact_dnodes_open();
        }
        self.subs.clear_const_ls();
        for (t, k) in self.it[1].iter_mut().zip([16_384, 65_536, 4_096]) {
            t.clear_shrinking(k);
        }
        self.wm[2].clear_shrinking(2_048);
        self.verdicts[1].clear_shrinking(16_384);
        self.ec2[1].clear_shrinking(2_048);
        self.ec2[2].clear_shrinking(4_096);
        self.ec_open.iter_mut().for_each(|c| c.clear_shrinking(512));
        self.app_memo.fill(OpenAppSlot::EMPTY);
        self.prunes.clear_shrinking(1_024);
        self.checked_lam.clear_shrinking(2_048);
        self.zeta_memo.iter_mut().for_each(WordMap::clear);
    }

    pub(crate) fn reset_all(&mut self) {
        self.tainted = false;
        self.drules.clear();
        self.dnodes.clear();
        self.dbranches.clear();
        self.dnodes_pinned = 0;
        self.open_pin = OpenPinMark::default();
        self.wm64_1_keys.clear();
        self.wm64_1_keys.shrink_to(2_048);
        self.reset_open();
        self.bank.reset();
        self.subs.reset();
        for (t, k) in self.it[0].iter_mut().zip([32_768, 131_072, 8_192]) {
            t.clear_shrinking(k);
        }
        for (m, k) in self.wm[..2].iter_mut().zip([65_536, 65_536]) {
            m.clear_shrinking(k);
        }
        for (m, k) in self.wm64.iter_mut().zip([8_192, 4_096, 1_024]) {
            m.clear_shrinking(k);
        }
        self.verdicts[0].clear_shrinking(16_384);
        self.rec_rules.clear();
        self.ec2[0].clear_shrinking(4_096);
        self.ec2[3].clear_shrinking(2_048);
        self.mono_consts.fill(MonoConstSlot::EMPTY);
        self.seen_pi.fill(0);
        self.seed();
    }

    pub(crate) fn finish_local_consts(&mut self) {
        if self.had_local_consts {
            self.verdicts.iter_mut().for_each(WordMap::clear);
            self.ec_open.iter_mut().for_each(EpochCache::clear);
            self.app_memo.fill(OpenAppSlot::EMPTY);
            self.had_local_consts = false;
        }
    }

    #[inline(always)]
    pub(crate) fn should_fuse_pi(&mut self, p_val: ValId, x: ValId, h: u64) -> bool {
        if ((p_val | x) & OPEN_BIT) != 0 {
            return true;
        }
        let idx = (h as usize) & SEEN_PI_MASK;
        let bit = 1u64 << ((h >> 9) & 63);
        let prev = self.seen_pi[idx];
        if (prev & bit) == 0 {
            self.seen_pi[idx] = prev | bit;
            true
        } else {
            false
        }
    }

    pub(crate) fn open_used_bytes(&self) -> usize {
        self.bank.open_used_bytes()
            + self.it[1]
                .iter()
                .map(IdTable::allocated_bytes)
                .sum::<usize>()
            + self.wm[2].allocated_bytes()
            + self.verdicts[1].allocated_bytes()
            + self.ec2[1].allocated_bytes()
            + self.ec2[2].allocated_bytes()
            + self
                .ec_open
                .iter()
                .map(EpochCache::allocated_bytes)
                .sum::<usize>()
            + self.prunes.allocated_bytes()
            + self.checked_lam.allocated_bytes()
    }

    pub(crate) fn approx_used_bytes(&self) -> usize {
        self.bank.used_bytes()
            + self.subs.bytes()
            + self.it[0]
                .iter()
                .map(IdTable::allocated_bytes)
                .sum::<usize>()
            + self.it[1]
                .iter()
                .map(IdTable::allocated_bytes)
                .sum::<usize>()
            + self.wm64_1_keys.capacity() * 8
            + self.wm.iter().map(WordMap::allocated_bytes).sum::<usize>()
            + self
                .wm64
                .iter()
                .map(WordMap::allocated_bytes)
                .sum::<usize>()
            + self
                .verdicts
                .iter()
                .map(WordMap::allocated_bytes)
                .sum::<usize>()
            + self.rec_rules.allocated_bytes()
            + self
                .ec2
                .iter()
                .map(EpochCache::allocated_bytes)
                .sum::<usize>()
            + self
                .ec_open
                .iter()
                .map(EpochCache::allocated_bytes)
                .sum::<usize>()
            + self.app_memo.capacity() * core::mem::size_of::<OpenAppSlot>()
            + self.mono_consts.capacity() * core::mem::size_of::<MonoConstSlot>()
            + core::mem::size_of::<[u64; SEEN_PI_WORDS]>()
            + self.prunes.allocated_bytes()
            + self.checked_lam.allocated_bytes()
            + self.drules.capacity() * 8
            + self.dnodes.capacity() * 12
            + self.dbranches.capacity() * 20
    }

    #[inline]
    pub(crate) fn hc_intern(&mut self, v: ValRaw, open: bool) -> ValId {
        let t = usize::from(open);
        let h = hash_u64_pair(v.0[0], v.0[1]);
        let raw = self.it[t][0].intern_in(
            &mut self.bank.tiers[t],
            h,
            |tier, id| tier.raws[id as usize] == v,
            |tier| tier.push_raw(v),
        );
        raw | if open { OPEN_BIT } else { 0 }
    }

    #[inline(always)]
    pub(crate) fn mk_sort(&mut self, l: LevelId) -> ValId {
        match l {
            LevelArena::ZERO => DUMMY_VAL,
            LevelArena::ONE => SORT1_VAL,
            _ => self.hc_intern(ValRaw([(l as u64) << 32, 0]), false),
        }
    }

    #[inline(always)]
    pub(crate) fn mk_nat_u64(&mut self, n: u64) -> ValId {
        if n < SMALL_NAT_CAP {
            NAT0_VAL + n as u32
        } else {
            self.hc_intern(ValRaw([VT_NATS, n]), false)
        }
    }

    #[inline]
    pub(crate) fn mk_nat(&mut self, n: NatLit) -> ValId {
        match n {
            NatLit::Small(v) => self.mk_nat_u64(v),
            big => {
                let ni = self.bank.nats.len() as u32;
                self.bank.nats.push(big);
                self.bank
                    .push_val(ValRaw([((ni as u64) << 32) | VT_NATB, 0]), false)
            }
        }
    }

    #[inline]
    pub(crate) fn mk_local_raw(&mut self, uid: u32, ty: ValId, let_val: ValId) -> ValId {
        let li = self.bank.locals.len() as u32;
        self.bank.locals.push((uid, ty, let_val));
        let v = self
            .bank
            .push_val(ValRaw([((li as u64) << 32) | VT_NEU, 0]), true);
        if let_val == NONE && (self.bank.raw(ty).0[0] & 7) == VT_SORT {
            let fp = (mix64(0xD1B5_4A32_D192_ED03 ^ (uid as u64)) as u32) | 1;
            self.bank.set_rigid_fp(v, fp);
        }
        v
    }

    #[inline]
    pub(crate) fn conv_local(&mut self, depth: u32, dom: ValId) -> ValId {
        let key = pack_u64(depth, dom);
        let h = mix64(key);
        if let Some(&v) = self.wm[2].get_with_hash(h, key) {
            return v;
        }
        let uid = self.next_local_uid;
        self.next_local_uid += 1;
        let v = self.mk_local_raw(uid, dom, NONE);
        self.wm[2].insert_with_hash(h, key, v);
        v
    }

    #[inline(always)]
    pub(crate) fn const_lslice(
        &mut self,
        exprs: &ExprArena,
        levels: &mut LevelArena,
        sub: SubId,
        cur: ExprId,
        ce: ExprEntry,
    ) -> LSliceId {
        if ce.w3 == 0 {
            return EMPTY_LSLICE;
        }
        let eff = if (ce.w0 & ((FLAG_HAS_LEVEL_PARAM as u32) << 4)) != 0 {
            sub
        } else {
            SUB_ID
        };
        if ce.w3 == 1 {
            let u = exprs.level_at(ce.w2);
            let l = if eff == SUB_ID {
                u
            } else {
                self.subs.subst_level(levels, eff, u)
            };
            return self.subs.intern_1(l);
        }
        let h = hash_u32x2(cur, eff);
        if let Some(ls) = self.subs.probe_const_ls(h, cur, eff) {
            return ls;
        }
        self.const_lslice_many(exprs, levels, (h, eff, cur), ce.w2, ce.w3)
    }

    #[inline(never)]
    fn const_lslice_many(
        &mut self,
        exprs: &ExprArena,
        levels: &mut LevelArena,
        (h, eff, cur): (u64, SubId, ExprId),
        w2: u32,
        w3: u32,
    ) -> LSliceId {
        let raw = exprs.level_slice(BankSlice::from_raw(w2, w3));
        self.subs.subst_slice(h, levels, eff, cur, raw)
    }

    #[cold]
    #[inline(never)]
    fn alloc_neu(
        b: &mut ValueBank,
        open: bool,
        head: Head,
        tw0: u64,
        st1: u32,
        len1: u32,
        sp2: &[ValId],
    ) -> u32 {
        let t = usize::from(open);
        let obit = if open { OPEN_BIT } else { 0 };
        let n = len1 as usize + sp2.len();
        let st = if n == 0 {
            obit
        } else {
            let s = b.tiers[t].spines.len() as u32;
            if len1 != 0 {
                let t1 = ((st1 >> 30) & 1) as usize;
                let i1 = (st1 & IDX_MASK) as usize;
                if t1 == t {
                    b.tiers[t].spines.extend_from_within(i1..i1 + len1 as usize);
                } else {
                    let (lo, hi) = b.tiers.split_at_mut(1);
                    hi[0]
                        .spines
                        .extend_from_slice(&lo[0].spines[i1..i1 + len1 as usize]);
                }
            }
            b.tiers[t].spines.extend_from_slice(sp2);
            s | obit
        };
        let tier = &mut b.tiers[t];
        let enc = match head {
            Head::Local(_) => ValRaw([tw0, st as u64]),
            Head::Const(_, ls) => ValRaw([tw0, pack_u64(ls, st)]),
            Head::Proj(s, i, x) => {
                let pid = tier.projs.len() as u64;
                tier.projs.push((s, i, x));
                ValRaw([(pid << 32) | tw0, st as u64])
            }
        };
        tier.push_raw(enc)
    }

    #[cold]
    #[inline(never)]
    fn alloc_neu_insert(
        &mut self,
        (open, tw0, h): (bool, u64, u64),
        head: Head,
        st1: u32,
        len1: u32,
        sp2: &[ValId],
    ) -> u32 {
        let t = usize::from(open);
        let n = len1 as usize + sp2.len();
        let id = Self::alloc_neu(&mut self.bank, open, head, tw0, st1, len1, sp2);
        let vid = id | if open { OPEN_BIT } else { 0 };
        if let Head::Const(cname, _) = head
            && !self.had_local_consts
            && let Some(ref plans) = self.sealed_plans
            && let Some(&oid) = plans.name_to_order.get(cname as usize)
            && oid < self.last_ceiling
            && let Some(&ar) = plans.ind_total_arity.get(oid as usize)
            && ar as usize == n
        {
            let st = (self.bank.tiers[t].raws[id as usize].0[1] as u32) as usize;
            let mut rfp = mix64(0x94D0_49BB_1331_11EB ^ pack_u64(cname, n as u32));
            let mut all_rigid = true;
            for k in 0..n {
                let afp = self.bank.rigid_fp(self.bank.spine_at(st + k));
                if afp == 0 {
                    all_rigid = false;
                    break;
                }
                rfp = hash_u64_pair(rfp, u64::from(afp));
            }
            if all_rigid {
                self.bank.set_rigid_fp(vid, (rfp as u32) | 1);
            }
        }
        self.it[t][1].insert_unique(h, id);
        vid
    }

    #[inline(always)]
    fn neu_tw0_and_hash(
        head: Head,
        open_base: bool,
        s1: &[ValId],
        s2: &[ValId],
    ) -> (u64, bool, u64) {
        let (m, n) = (s1.len(), s1.len() + s2.len());
        let lbits = (n as u64) << 5;
        let (tw0, seed) = match head {
            Head::Local(li) => {
                let w = ((li as u64) << 32) | lbits | VT_NEU;
                (w, w)
            }
            Head::Const(c, ls) => {
                let w = ((c as u64) << 32) | lbits | 8 | VT_NEU;
                (w, w ^ ((ls as u64) << 19))
            }
            Head::Proj(s, i, x) => (
                lbits | 16 | VT_NEU,
                pack_u64(s, i) ^ ((x as u64) << 17) ^ lbits,
            ),
        };
        let (open, h) = match (m, s2) {
            (0, []) => (open_base, mix64(seed)),
            (0, &[a0]) => (
                open_base || (a0 & OPEN_BIT) != 0,
                hash_u64_pair(seed, a0 as u64),
            ),
            (0, &[a0, a1]) => (
                open_base || ((a0 | a1) & OPEN_BIT) != 0,
                hash_u64_pair(seed, pack_u64(a0, a1)),
            ),
            (0, &[a0, a1, a2]) => (
                open_base || ((a0 | a1 | a2) & OPEN_BIT) != 0,
                hash_u64_pair(hash_u64_pair(seed, pack_u64(a0, a1)), a2 as u64),
            ),
            (0, &[a0, a1, a2, a3]) => (
                open_base || ((a0 | a1 | a2 | a3) & OPEN_BIT) != 0,
                hash_u64_pair(hash_u64_pair(seed, pack_u64(a0, a1)), pack_u64(a2, a3)),
            ),
            _ if n <= 4 => {
                let mut a = [0u32; 4];
                let mut bits = 0u32;
                let mut i = 0;
                while i < m {
                    a[i] = s1[i];
                    bits |= s1[i];
                    i += 1;
                }
                let mut j = 0;
                while j < s2.len() {
                    a[m + j] = s2[j];
                    bits |= s2[j];
                    j += 1;
                }
                let ob = open_base || (bits & OPEN_BIT) != 0;
                let hv = match n {
                    0 => mix64(seed),
                    1 => hash_u64_pair(seed, a[0] as u64),
                    2 => hash_u64_pair(seed, pack_u64(a[0], a[1])),
                    3 => hash_u64_pair(hash_u64_pair(seed, pack_u64(a[0], a[1])), a[2] as u64),
                    _ => hash_u64_pair(
                        hash_u64_pair(seed, pack_u64(a[0], a[1])),
                        pack_u64(a[2], a[3]),
                    ),
                };
                (ob, hv)
            }
            _ => (
                open_base || (s2.iter().fold(0u32, |o, &a| o | a) & OPEN_BIT) != 0,
                hash_u32_pair_slices(seed, s1, s2),
            ),
        };
        (tw0, open, h)
    }

    pub(crate) fn mk_neu_core(
        &mut self,
        head: Head,
        open_base: bool,
        st1: u32,
        len1: u32,
        sp2: &[ValId],
    ) -> ValId {
        let (m, n) = (len1 as usize, len1 as usize + sp2.len());
        let s1 = if len1 == 0 {
            &[]
        } else {
            self.bank.spine(st1, len1)
        };
        let (tw0, open, h) = Self::neu_tw0_and_hash(head, open_base, s1, sp2);
        let t = usize::from(open);
        let bank = &self.bank;
        let tier = &bank.tiers[t];
        if let Some(hit) = self.it[t][1].find_id(h, |sid| {
            let [w0, w1] = tier.raws[sid as usize].0;
            let h_ok = match head {
                Head::Local(_) => w0 == tw0,
                Head::Const(_, ls) => w0 == tw0 && (w1 >> 32) as u32 == ls,
                Head::Proj(s, i, x) => {
                    (w0 as u32) == (tw0 as u32) && tier.projs[(w0 >> 32) as usize] == (s, i, x)
                }
            };
            h_ok && if n == 0 {
                true
            } else if m == 0 {
                crate::level::eq_u32(bank.spine(w1 as u32, n as u32), sp2)
            } else {
                let sl = bank.spine(w1 as u32, n as u32);
                crate::level::eq_u32(&sl[..m], bank.spine(st1, len1))
                    && crate::level::eq_u32(&sl[m..], sp2)
            }
        }) {
            return hit | if open { OPEN_BIT } else { 0 };
        }
        self.alloc_neu_insert((open, tw0, h), head, st1, len1, sp2)
    }

    #[inline]
    pub(crate) fn mk_neu(&mut self, head: Head, args: &[ValId]) -> ValId {
        let ob = match head {
            Head::Local(_) => true,
            Head::Const(_, _) => false,
            Head::Proj(_, _, x) => (x & OPEN_BIT) != 0,
        };
        self.mk_neu_core(head, ob, 0, 0, args)
    }

    #[inline(always)]
    pub(crate) fn try_mono_const_ty(&self, cname: NameId) -> Option<ValId> {
        let slot = self.mono_consts[(cname as usize) & MONO_CONST_MASK];
        (slot.cname == cname && slot.ty_val != NONE).then_some(slot.ty_val)
    }

    #[inline(always)]
    pub(crate) fn put_mono_const_pair(&mut self, cname: NameId, hd: u32, ty: u32) {
        let slot = &mut self.mono_consts[(cname as usize) & MONO_CONST_MASK];
        if slot.cname == cname {
            if hd != NONE {
                slot.head_val = hd;
            }
            if ty != NONE {
                slot.ty_val = ty;
            }
        } else {
            *slot = MonoConstSlot {
                cname,
                head_val: hd,
                ty_val: ty,
            };
        }
    }

    #[inline(always)]
    pub(crate) fn mono_const_head(&mut self, cname: NameId) -> ValId {
        let idx = (cname as usize) & MONO_CONST_MASK;
        let slot = self.mono_consts[idx];
        if slot.cname == cname && slot.head_val != NONE {
            return slot.head_val;
        }
        self.mono_const_head_miss(cname, idx)
    }

    #[inline(never)]
    fn mono_const_head_miss(&mut self, cname: NameId, idx: usize) -> ValId {
        let key = pack_u64(cname, EMPTY_LSLICE);
        let h = mix64(key);
        if let Some(&w) = self.wm64[0].get_with_hash(h, key) {
            let (hd, ty) = ((w >> 32) as u32, w as u32);
            if hd != NONE {
                self.mono_consts[idx] = MonoConstSlot {
                    cname,
                    head_val: hd,
                    ty_val: ty,
                };
                return hd;
            }
        }
        let v = self.mk_neu(Head::Const(cname, EMPTY_LSLICE), &[]);
        let e = self.wm64[0].get_or_insert_with_hash(h, key, || u64::MAX);
        let ty = *e as u32;
        *e = pack_u64(v, ty);
        self.mono_consts[idx] = MonoConstSlot {
            cname,
            head_val: v,
            ty_val: ty,
        };
        v
    }

    #[inline(always)]
    pub(crate) fn mk_const_head(&mut self, cname: NameId, ls: LSliceId) -> ValId {
        if ls == EMPTY_LSLICE {
            return self.mono_const_head(cname);
        }
        self.poly_const_head(cname, ls)
    }

    #[inline(never)]
    fn poly_const_head(&mut self, cname: NameId, ls: LSliceId) -> ValId {
        let key = pack_u64(cname, ls);
        let h = mix64(key);
        if let Some(&w) = self.wm64[0].get_with_hash(h, key)
            && (w >> 32) as u32 != NONE
        {
            return (w >> 32) as u32;
        }
        let v = self.mk_neu(Head::Const(cname, ls), &[]);
        let e = self.wm64[0].get_or_insert_with_hash(h, key, || u64::MAX);
        *e = pack_u64(v, *e as u32);
        v
    }

    #[inline(always)]
    pub(crate) fn push_env(&mut self, env: VEnvId, v: ValId) -> VEnvId {
        let open = ((env | v) & OPEN_BIT) != 0;
        let slot = if open { 2 } else { 0 };
        let (key, h) = ([env, v], hash_u32x2(env, v));
        if let Some(id) = self.ec2[slot].get_with_hash(h, key) {
            return id;
        }
        self.push_env_miss(env, v, open, slot, h)
    }

    #[inline(never)]
    fn push_env_miss(&mut self, env: VEnvId, v: ValId, open: bool, slot: usize, h: u64) -> VEnvId {
        let VEnvNode(_, _, nbase, meta) = self.bank.venv_node(env);
        let (base, depth) = if (meta & VENV_FRAME) == 0 && (meta & 0xFFFF) != 0 {
            (nbase, (meta & 0xFFFF) as u16)
        } else {
            (env, 0)
        };
        let id = if depth >= 64 {
            let mut vals = Vec::with_capacity(self.bank.env_size(env) + 1);
            vals.push(v);
            let mut cur = env;
            while cur != EMPTY_VENV {
                let VEnvNode(a, b, _, cm) = self.bank.venv_node(cur);
                if (cm & VENV_FRAME) != 0 {
                    vals.extend_from_slice(self.bank.frame_slice(cur, a, b));
                    break;
                }
                vals.push(a);
                cur = b;
            }
            self.mk_frame_in(&vals, open)
        } else {
            let t = usize::from(open);
            let raw = self.bank.tiers[t].venvs.len() as u32;
            self.bank.tiers[t]
                .venvs
                .push(VEnvNode(v, env, base, (depth + 1) as u32));
            raw | if open { OPEN_BIT } else { 0 }
        };
        self.ec2[slot].insert_with_hash(h, [env, v], id);
        id
    }

    pub(crate) fn mk_frame_in(&mut self, vals: &[ValId], open: bool) -> VEnvId {
        if vals.is_empty() {
            return EMPTY_VENV;
        }
        let t = usize::from(open);
        let raw = self.it[t][2].intern_in(
            &mut self.bank.tiers[t],
            hash_u32_pair_slices(30, vals, &[]),
            |tier, id| {
                let VEnvNode(a, len, _, m) = tier.venvs[id as usize];
                (m & VENV_FRAME) != 0 && &tier.frames_buf[a as usize..(a + len) as usize] == vals
            },
            |tier| {
                let st = tier.frames_buf.len() as u32;
                tier.frames_buf.extend_from_slice(vals);
                let id = tier.venvs.len() as u32;
                tier.venvs
                    .push(VEnvNode(st, vals.len() as u32, 0, VENV_FRAME));
                id
            },
        );
        raw | if open { OPEN_BIT } else { 0 }
    }

    pub(crate) fn trim_env(&mut self, env: VEnvId, w0: u32, mask: u64) -> Option<VEnvId> {
        if (w0 >> 8) == 0 || mask == 0 {
            return Some(EMPTY_VENV);
        }
        if mask == u64::MAX {
            return Some(env);
        }
        if mask == 1 {
            let v0 = self.bank.venv_get(env, 0)?;
            return Some(self.push_env(EMPTY_VENV, v0));
        }
        let n = (64 - mask.leading_zeros()) as usize;
        if mask.count_ones() as usize == n
            && self.bank.env_size(env) == n
            && (self.bank.venv_node(env).3 & 0xFFFF) <= 8
        {
            return Some(env);
        }
        let h = hash_u64_pair(env as u64, mask);
        if let Some(id) = self.prunes.get_with_hash(h, (env, mask)) {
            return Some(id);
        }
        let (mut buf, mut open, mut rem, mut cur, mut at) = ([DUMMY_VAL; 64], false, mask, env, 0);
        while rem != 0 {
            let bit = rem.trailing_zeros();
            rem &= rem - 1;
            let v = self.bank.adv_venv(&mut cur, &mut at, bit)?;
            buf[bit as usize] = v;
            open |= (v & OPEN_BIT) != 0;
        }
        let framed = self.mk_frame_in(&buf[..n], open);
        self.prunes.insert_with_hash(h, (env, mask), framed);
        Some(framed)
    }

    pub(crate) fn env_projects(&self, a: VEnvId, b: VEnvId, mask: u64) -> Option<bool> {
        if a == b || mask == 0 {
            return Some(true);
        }
        if mask == u64::MAX {
            return None;
        }
        if (mask & 1) == 0 {
            let (na, nb) = (self.bank.venv_node(a), self.bank.venv_node(b));
            if ((na.3 | nb.3) & VENV_FRAME) == 0
                && (na.3 & 0xFFFF) != 0
                && (nb.3 & 0xFFFF) != 0
                && na.1 == nb.1
            {
                return Some(true);
            }
        }
        if (mask & (mask - 1)) == 0 {
            let i = mask.trailing_zeros();
            return Some(self.bank.venv_get(a, i) == self.bank.venv_get(b, i));
        }
        let (mut rem, mut ca, mut aa, mut cb, mut ab) = (mask, a, 0u32, b, 0u32);
        while rem != 0 {
            if ca == cb && aa == ab {
                return Some(true);
            }
            let bit = rem.trailing_zeros();
            rem &= rem - 1;
            if self.bank.adv_venv(&mut ca, &mut aa, bit)
                != self.bank.adv_venv(&mut cb, &mut ab, bit)
            {
                return Some(false);
            }
        }
        Some(true)
    }

    #[inline(always)]
    pub(crate) fn get_inst_pi(&self, h: u64, p_val: ValId, x: ValId) -> Option<ValId> {
        let slot = if ((p_val | x) & OPEN_BIT) == 0 { 3 } else { 1 };
        self.ec2[slot].get_with_hash(h, [p_val, x])
    }

    #[inline(always)]
    pub(crate) fn put_inst_pi(&mut self, h: u64, p_val: ValId, x: ValId, v: ValId) {
        let open_key = ((p_val | x) & OPEN_BIT) != 0;
        if !open_key && (v & OPEN_BIT) != 0 {
            return;
        }
        let slot = if open_key { 1 } else { 3 };
        self.ec2[slot].insert_with_hash(h, [p_val, x], v);
    }

    #[inline(always)]
    pub(crate) fn lookup_verdict(&self, t: ValId, s: ValId, typed: bool) -> Option<bool> {
        let tier = usize::from(((t | s) & OPEN_BIT) != 0);
        let key = pack_sym(t, s);
        let b = *self.verdicts[tier].get_with_hash(mix64(key), key)?;
        let (tb, fb) = if typed { (1 | 2, 4) } else { (2, 4 | 8) };
        if (b & tb) != 0 {
            Some(true)
        } else if (b & fb) != 0 {
            Some(false)
        } else {
            None
        }
    }

    #[inline]
    pub(crate) fn record_verdict(
        &mut self,
        deriving: bool,
        t: ValId,
        s: ValId,
        typed: bool,
        eq: bool,
    ) {
        if !eq
            && (deriving
                || (self.bank.raw(t).0[0] & 7) == VT_LAM
                || (self.bank.raw(s).0[0] & 7) == VT_LAM)
        {
            return;
        }
        let bits = match (typed, eq) {
            (true, true) => 1u8,
            (false, true) => 3u8,
            (true, false) => 12u8,
            (false, false) => 8u8,
        };
        let tier = usize::from(((t | s) & OPEN_BIT) != 0);
        let key = pack_sym(t, s);
        *self.verdicts[tier].get_or_insert_with_hash(mix64(key), key, || 0) |= bits;
    }

    pub(crate) fn push_dleaf(&mut self, r: ValId) -> u32 {
        let mut cnt = 0usize;
        let nd = if self.bank.template_size(r, &mut cnt) > 256 {
            DNode::Fail
        } else {
            DNode::Leaf(r)
        };
        let id = self.dnodes.len() as u32;
        self.dnodes.push(nd);
        id
    }

    pub(crate) fn flush_fvars(&mut self, env: &Environment) {
        if !self.fvar_decls.is_empty() {
            self.fvar_base = self.fvar_base.saturating_add(self.fvar_decls.len() as u32);
            self.fvar_decls.clear();
            self.app_memo.fill(OpenAppSlot::EMPTY);
        }
        let prims = (env.nat_verified, env.bool_verified);
        if self.tainted || self.last_prims != prims || self.fvar_base >= (1 << 29) {
            self.reset_all();
            self.last_prims = prims;
        }
    }

    pub(crate) fn sync_session(
        &mut self,
        env: &Environment,
        exprs: &mut ExprArena,
        levels: &mut LevelArena,
        order_ceiling: u32,
    ) -> bool {
        self.derivations = 0;
        self.flush_fvars(env);
        let total_b = self.approx_used_bytes() + levels.overlay_bytes();
        let open_b = self.open_used_bytes();
        let ovl_over = exprs.has_base() && exprs.overlay_bytes() >= OPEN_QUOTA_BYTES;
        let tier1_over = self.bank.tiers[1].raws.len() > 8_192 && open_b >= OPEN_QUOTA_BYTES;
        let tot_over = self.bank.tiers[1].raws.len() > 8_192 && total_b >= WORKER_QUOTA_BYTES;
        let uid_over = self.next_local_uid >= (1 << 29);
        let over_open = ovl_over || tier1_over || tot_over || uid_over;
        let non_mono_reset = order_ceiling < self.last_ceiling
            && env
                .sealed_plans
                .as_deref()
                .is_none_or(|p| order_ceiling < p.pin_ceiling || self.last_ceiling < p.pin_ceiling);
        if non_mono_reset {
            if exprs.has_base() {
                exprs.reset_worker_overlay();
                levels.reset_overlay();
            }
            self.reset_all();
            self.last_prims = (env.nat_verified, env.bool_verified);
        } else if over_open {
            if exprs.has_base() {
                exprs.reset_worker_overlay();
            }
            self.reset_open();
            self.last_prims = (env.nat_verified, env.bool_verified);
        }
        const CLOSED_QUOTA_BYTES: usize = WORKER_QUOTA_BYTES - 4 * 1024 * 1024;
        let closed_b = self
            .approx_used_bytes()
            .saturating_sub(self.open_used_bytes())
            + levels.overlay_bytes();
        let over_closed = self.bank.tiers[0].raws.len() > SENTINEL_VALS + 32_768
            && closed_b >= CLOSED_QUOTA_BYTES;
        if over_closed {
            if exprs.has_base() {
                exprs.reset_worker_overlay();
                levels.reset_overlay();
            }
            self.reset_all();
            self.last_prims = (env.nat_verified, env.bool_verified);
        }
        self.sealed_plans = env.sealed_plans.clone();
        self.last_ceiling = order_ceiling;
        over_open || over_closed
    }

    pub(crate) fn relevant_mask64(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprArena,
        (cname, count, typed): (NameId, usize, bool),
    ) -> u64 {
        let capped = count.min(64);
        if local.is_some() {
            return env.const_relevant_mask64(local, ceil, exprs, cname, capped, typed);
        }
        if let Some(ref plans) = env.sealed_plans
            && let Some(&oid) = plans.name_to_order.get(cname as usize)
            && oid < ceil
            && (oid as usize) < plans.def_lam_arity.len()
            && capped >= plans.def_lam_arity[oid as usize] as usize
        {
            let bit = if typed { 2u8 } else { 1u8 };
            let slot = if typed {
                &plans.rel_typed[oid as usize]
            } else {
                &plans.rel_untyped[oid as usize]
            };
            let mask_cap = if capped == 64 {
                u64::MAX
            } else {
                (1u64 << capped) - 1
            };
            if (plans.rel_state[oid as usize].load(Ordering::Acquire) & bit) != 0 {
                return slot.load(Ordering::Relaxed) & mask_cap;
            }
            let full = env.const_relevant_mask64(None, ceil, exprs, cname, 64, typed);
            slot.store(full, Ordering::Relaxed);
            plans.rel_state[oid as usize].fetch_or(bit, Ordering::Release);
            return full & mask_cap;
        }
        let key = pack_u64(cname, (capped as u32) | (u32::from(typed) << 16));
        let h = mix64(key);
        if let Some(&m) = self.wm64[2].get_with_hash(h, key) {
            return m;
        }
        let m = env.const_relevant_mask64(None, ceil, exprs, cname, capped, typed);
        self.wm64[2].insert_with_hash(h, key, m);
        m
    }

    pub(crate) fn mk_proj_val(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        (sname, idx, sv): (NameId, u32, ValId),
        proj_steps: &mut u64,
    ) -> ValId {
        let m = self.bank.memo(sv);
        let t = if m.whnf != NONE {
            m.whnf
        } else if m.whnf_core != NONE {
            m.whnf_core
        } else {
            sv
        };
        if let Val::Neu(Head::Const(c, _), st, len) = self.bank.decode(t)
            && let Some(DeclKind::Constructor { num_params, .. }) =
                env.lookup_visible(local, ceil, c).map(|i| &i.kind)
        {
            let pos = num_params.saturating_add(idx);
            if pos < len {
                *proj_steps += 1;
                return self.bank.spine_at((st + pos) as usize);
            }
        }
        self.mk_neu(Head::Proj(sname, idx, sv), &[])
    }

    pub(crate) fn nat_pred_val(&mut self, env: &Environment, v: ValId) -> Option<ValId> {
        match self.bank.decode(v) {
            Val::NatSmall(n) if n > 0 => Some(self.mk_nat_u64(n - 1)),
            Val::NatBig(ni) => {
                let p = self.bank.nats[ni as usize].pred_checked()?;
                Some(self.mk_nat(p))
            }
            Val::Neu(Head::Const(c, EMPTY_LSLICE), st, 1)
                if env.nat_verified && c == env.wk.nat_succ =>
            {
                Some(self.bank.spine_at(st as usize))
            }
            _ => None,
        }
    }

    pub(crate) fn nat_to_ctor(&mut self, env: &Environment, v: ValId) -> ValId {
        match self.nat_pred_val(env, v) {
            Some(p) => self.mk_neu(Head::Const(env.wk.nat_succ, EMPTY_LSLICE), &[p]),
            None => self.mk_const_head(env.wk.nat_zero, EMPTY_LSLICE),
        }
    }

    pub(crate) fn str_to_ctor(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        exprs: &ExprArena,
        sid: u32,
    ) -> Option<ValId> {
        let wk = &env.wk;
        if !env.nat_verified
            || [wk.list_cons, wk.list_nil, wk.char_ty]
                .iter()
                .any(|&c| env.lookup_visible(local, ceil, c).is_none())
        {
            return None;
        }
        let s = exprs.string(sid);
        if !s.is_empty() && env.lookup_visible(local, ceil, wk.char_of_nat).is_none() {
            return None;
        }
        let wrap_c = if env.lookup_visible(local, ceil, wk.string_of_list).is_some() {
            wk.string_of_list
        } else if matches!(
            env.lookup_visible(local, ceil, wk.string_mk)
                .map(|i| &i.kind),
            Some(DeclKind::Constructor { num_fields: 1, .. })
        ) {
            wk.string_mk
        } else {
            return None;
        };
        let l0 = self.subs.intern_1(LevelArena::ZERO);
        let ch_ty = self.mk_const_head(wk.char_ty, EMPTY_LSLICE);
        let mut out = self.mk_neu(Head::Const(wk.list_nil, l0), &[ch_ty]);
        for ch in s.chars().rev() {
            let code = self.mk_nat_u64(ch as u64);
            let cv = self.mk_neu(Head::Const(wk.char_of_nat, EMPTY_LSLICE), &[code]);
            out = self.mk_neu(Head::Const(wk.list_cons, l0), &[ch_ty, cv, out]);
        }
        Some(self.mk_neu(Head::Const(wrap_c, EMPTY_LSLICE), &[out]))
    }

    pub(crate) fn check_nat_bin(
        &self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        cname: NameId,
        st: u32,
    ) -> Option<(crate::nat::NatOp, ValId, ValId)> {
        let op = env.nat_binop(cname)?;
        if (matches!(op, crate::nat::NatOp::Beq | crate::nat::NatOp::Ble) && !env.bool_verified)
            || !env.valid_nat_def(local, ceil, cname)
        {
            return None;
        }
        let [a0, a1] = [
            self.bank.spine_at(st as usize),
            self.bank.spine_at(st as usize + 1),
        ];
        for x in [a0, a1] {
            if matches!(self.bank.decode(x), Val::Neu(Head::Local(li), _, _) if self.bank.locals[li as usize].2 == NONE)
            {
                return None;
            }
        }
        Some((op, a0, a1))
    }

    #[inline(always)]
    pub(crate) fn store_eval(
        &mut self,
        (e, sub): (ExprId, SubId),
        (h_key, ko): (u64, u64),
        (closed, no_local): (bool, bool),
        v: ValId,
    ) {
        if closed {
            if no_local && (v & OPEN_BIT) == 0 {
                self.wm[1].insert_with_hash(h_key, pack_u64(e, sub), v);
            }
        } else if ko != u64::MAX {
            self.ec_open[1].insert_with_hash(h_key, ko, v);
        }
    }

    pub(crate) fn probe_open_infer(
        &mut self,
        (e, sub, raw_env, env): (ExprId, SubId, VEnvId, VEnvId),
        h_raw: u64,
        only_ok: bool,
    ) -> Option<ValId> {
        let (ko_raw, ko_env) = (pack_open(e, sub, raw_env), pack_open(e, sub, env));
        let h_env = if env == raw_env { h_raw } else { mix64(ko_env) };
        if env != raw_env
            && ko_env != u64::MAX
            && let Some(cached) = self.ec_open[0].get_with_hash(h_env, ko_env)
            && ((cached & CHECKED_BIT) != 0 || only_ok)
        {
            if ko_raw != u64::MAX {
                self.ec_open[0].insert_with_hash(h_raw, ko_raw, cached);
            }
            return Some(cached & !CHECKED_BIT);
        }
        None
    }

    #[inline(always)]
    pub(crate) fn store_infer(
        &mut self,
        (e, sub, raw_env, env): (ExprId, SubId, VEnvId, VEnvId),
        h_raw: u64,
        (closed, no_local): (bool, bool),
        enc: u32,
    ) {
        if closed {
            if no_local && (enc & OPEN_BIT) == 0 {
                let kc = pack_u64(e, sub);
                let prev = self.wm[0].get_with_hash(h_raw, kc).copied().unwrap_or(0) & CHECKED_BIT;
                self.wm[0].insert_with_hash(h_raw, kc, enc | prev);
            }
            return;
        }
        let (ko_raw, ko_env) = (pack_open(e, sub, raw_env), pack_open(e, sub, env));
        let h_env = if env == raw_env { h_raw } else { mix64(ko_env) };
        let prev_o = if ko_env != u64::MAX {
            self.ec_open[0].get_with_hash(h_env, ko_env).unwrap_or(0) & CHECKED_BIT
        } else {
            0
        };
        let full = enc | prev_o;
        if ko_env != u64::MAX {
            self.ec_open[0].insert_with_hash(h_env, ko_env, full);
        }
        if env != raw_env && ko_raw != u64::MAX {
            self.ec_open[0].insert_with_hash(h_raw, ko_raw, full);
        }
    }

    pub(crate) fn prep_derive_ctors(
        &mut self,
        env: &Environment,
        local: Option<&FlatMap<NameId, ConstantInfo>>,
        ceil: u32,
        (ind_name, rec_ls, slots_len): (NameId, LSliceId, usize),
        out: &mut [(NameId, usize); 8],
    ) -> Option<(LSliceId, usize)> {
        let ind_info = env.lookup_visible(local, ceil, ind_name)?;
        let DeclKind::Inductive { ref ctors, .. } = ind_info.kind else {
            return None;
        };
        if ctors.len() > 8 {
            return None;
        }
        let cls = self
            .subs
            .strip_motive_level(rec_ls, ind_info.level_params.len())?;
        for (dst, &c) in out.iter_mut().zip(ctors) {
            let DeclKind::Constructor {
                num_params,
                num_fields,
                ..
            } = &env.lookup_visible(local, ceil, c)?.kind
            else {
                return None;
            };
            let n = (*num_params + *num_fields) as usize;
            if slots_len + n > 64 {
                return None;
            }
            *dst = (c, n);
        }
        Some((cls, ctors.len()))
    }

    pub(crate) fn step_dbranch(
        &mut self,
        env: &Environment,
        (start, blen): (u32, u16),
        w: ValId,
        slot_vals: &mut [ValId; 64],
    ) -> Option<u32> {
        let (wc, wls, wlen, pred_or_st) = match self.bank.decode(w) {
            Val::NatSmall(_) | Val::NatBig(_) if env.nat_verified => {
                match self.nat_pred_val(env, w) {
                    Some(pv) => (env.wk.nat_succ, EMPTY_LSLICE, 1u32, Ok(pv)),
                    None => (env.wk.nat_zero, EMPTY_LSLICE, 0, Ok(NONE)),
                }
            }
            Val::Neu(Head::Const(c, ls), bst, bl) => (c, ls, bl, Err(bst)),
            _ => return None,
        };
        let &(_, bls, nargs, slot0, next) = self.dbranches
            [start as usize..start as usize + blen as usize]
            .iter()
            .find(|b| b.0 == wc)?;
        if bls != wls || wlen != nargs as u32 {
            return None;
        }
        match pred_or_st {
            Ok(pv) if pv != NONE => slot_vals[slot0 as usize] = pv,
            Ok(_) => {}
            Err(bst) => slot_vals[slot0 as usize..slot0 as usize + wlen as usize]
                .copy_from_slice(self.bank.spine(bst, wlen)),
        }
        Some(next)
    }

    pub(crate) fn quote_atom(
        &self,
        exprs: &mut ExprArena,
        levels: &LevelArena,
        v: ValId,
        depth: u32,
        binds: &[(u32, u32)],
    ) -> Option<ExprId> {
        Some(match self.bank.decode(v) {
            Val::Sort(l) => exprs.mk_sort(levels, l),
            Val::NatSmall(n) => exprs.intern_nat(NatLit::Small(n)),
            Val::NatBig(ni) => exprs.intern_nat(self.bank.nats[ni as usize].clone()),
            Val::Str(sid) => {
                let s = String::from(exprs.string(sid));
                exprs.intern_str(&s)
            }
            Val::Neu(Head::Const(cname, ls), _, 0) => {
                exprs.mk_const(levels, cname, self.subs.slice(ls))
            }
            Val::Neu(Head::Local(lidx), _, 0) => {
                let (uid, _, _) = self.bank.locals[lidx as usize];
                if (uid & FVAR_UID_BIT) != 0 {
                    exprs.mk_fvar(uid & !FVAR_UID_BIT)
                } else if let Some((_, lvl)) = binds.iter().rev().find(|p| p.0 == uid) {
                    exprs.mk_bvar(depth - 1 - *lvl)
                } else {
                    return None;
                }
            }
            _ => return None,
        })
    }
}

fn remap_open_venv(
    bank: &ValueBank,
    dst: &mut ValTier,
    dst_locals: &mut Vec<(u32, ValId, ValId)>,
    vmap: &mut [u32],
    emap: &mut [u32],
    lmap: &mut [u32],
    env: VEnvId,
) -> VEnvId {
    if (env & OPEN_BIT) == 0 {
        return env;
    }
    let idx = (env & IDX_MASK) as usize;
    if emap[idx] != NONE {
        return emap[idx];
    }
    let VEnvNode(a, b, base, meta) = bank.tiers[1].venvs[idx];
    let raw = if (meta & VENV_FRAME) != 0 {
        let mut vals = Vec::with_capacity(b as usize);
        for &v in &bank.tiers[1].frames_buf[a as usize..(a + b) as usize] {
            vals.push(remap_open_template(
                bank, dst, dst_locals, vmap, emap, lmap, v,
            ));
        }
        let st = dst.frames_buf.len() as u32;
        dst.frames_buf.extend_from_slice(&vals);
        let id = dst.venvs.len() as u32;
        dst.venvs.push(VEnvNode(st, b, 0, VENV_FRAME));
        id
    } else {
        let nv = remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, a);
        let nt = remap_open_venv(bank, dst, dst_locals, vmap, emap, lmap, b);
        let nb = if base == 0 {
            0
        } else {
            remap_open_venv(bank, dst, dst_locals, vmap, emap, lmap, base)
        };
        let id = dst.venvs.len() as u32;
        dst.venvs.push(VEnvNode(nv, nt, nb, meta));
        id
    };
    let out = raw | OPEN_BIT;
    emap[idx] = out;
    out
}

fn remap_open_template(
    bank: &ValueBank,
    dst: &mut ValTier,
    dst_locals: &mut Vec<(u32, ValId, ValId)>,
    vmap: &mut [u32],
    emap: &mut [u32],
    lmap: &mut [u32],
    v: ValId,
) -> ValId {
    if (v & OPEN_BIT) == 0 {
        return v;
    }
    let idx = (v & IDX_MASK) as usize;
    if vmap[idx] != NONE {
        return vmap[idx];
    }
    let raw = match bank.decode(v) {
        Val::Pi(dom, clo) => {
            let nd = remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, dom);
            let ne = remap_open_venv(bank, dst, dst_locals, vmap, emap, lmap, clo.env);
            dst.push_raw(ValRaw::binder(VT_PI, nd, Clo { env: ne, ..clo }))
        }
        Val::Lam(de, clo) => {
            let ne = remap_open_venv(bank, dst, dst_locals, vmap, emap, lmap, clo.env);
            dst.push_raw(ValRaw::binder(VT_LAM, de, Clo { env: ne, ..clo }))
        }
        Val::Neu(head, st, len) => {
            let nhead = match head {
                Head::Const(c, ls) => Head::Const(c, ls),
                Head::Proj(s, i, x) => {
                    let nx = remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, x);
                    Head::Proj(s, i, nx)
                }
                Head::Local(li) => {
                    let nli = if lmap[li as usize] != NONE {
                        lmap[li as usize]
                    } else {
                        let (uid, ty, lv) = bank.locals[li as usize];
                        let nty = remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, ty);
                        let nlv = if lv == NONE {
                            NONE
                        } else {
                            remap_open_template(bank, dst, dst_locals, vmap, emap, lmap, lv)
                        };
                        let id = dst_locals.len() as u32;
                        dst_locals.push((uid, nty, nlv));
                        lmap[li as usize] = id;
                        id
                    };
                    Head::Local(nli)
                }
            };
            let n = len as usize;
            let nst = if n == 0 {
                OPEN_BIT
            } else {
                let mut args = Vec::with_capacity(n);
                for &a in bank.spine(st, len) {
                    args.push(remap_open_template(
                        bank, dst, dst_locals, vmap, emap, lmap, a,
                    ));
                }
                let s = dst.spines.len() as u32;
                dst.spines.extend_from_slice(&args);
                s | OPEN_BIT
            };
            let lbits = (n as u64) << 5;
            let enc = match nhead {
                Head::Local(li) => ValRaw([((li as u64) << 32) | lbits | VT_NEU, nst as u64]),
                Head::Const(c, ls) => {
                    ValRaw([((c as u64) << 32) | lbits | 8 | VT_NEU, pack_u64(ls, nst)])
                }
                Head::Proj(s, i, x) => {
                    let pid = dst.projs.len() as u64;
                    dst.projs.push((s, i, x));
                    ValRaw([(pid << 32) | lbits | 16 | VT_NEU, nst as u64])
                }
            };
            dst.push_raw(enc)
        }
        _ => return v,
    };
    let out = raw | OPEN_BIT;
    vmap[idx] = out;
    out
}
