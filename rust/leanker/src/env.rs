// SPDX-License-Identifier: BSD-2-Clause

//! Kernel `Environment`, hierarchical `NameArena`, declaration table, safety
//! tracking, and structural verification of built-in primitive types.

use dct8::{BankId, BankMark, TypedBank};
use stria::{FlatMap, FlatSet, InternTable, hash_bytes, hash_u64_pair};

use crate::expr::{BinderInfo, ExprArena, ExprId, ExprKind};
use crate::level::{LevelArena, LevelData, NameId};

/// Hierarchical Lean `Name` segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NameData {
    /// Root anonymous name (`0`).
    Anon,
    /// `prefix.str`.
    Str(NameId, String),
    /// `prefix.num`.
    Num(NameId, u64),
}

struct NameEntry {
    data: NameData,
    hash: u64,
}

/// Hash-consed hierarchical `Name` table (`0` is always `Anon`).
#[derive(Default)]
pub struct NameArena {
    entries: TypedBank<NameEntry>,
    intern: InternTable,
}

impl std::fmt::Debug for NameArena {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "NameArena(len={})", self.entries.len())
    }
}

impl Clone for NameArena {
    fn clone(&self) -> Self {
        let mut out = Self::new();
        for i in 1..self.entries.len() as u32 {
            match self.get(i).clone() {
                NameData::Anon => {}
                NameData::Str(p, s) => {
                    let _ = out.mk_str(p, &s);
                }
                NameData::Num(p, n) => {
                    let _ = out.mk_num(p, n);
                }
            }
        }
        out
    }
}

impl NameArena {
    /// Anonymous root `NameId`.
    pub const ANON: NameId = 0;

    /// Creates a new [`NameArena`] with `0 = Anon`.
    pub fn new() -> Self {
        let mut entries: TypedBank<NameEntry> =
            TypedBank::with_limits(1024, TypedBank::<NameEntry>::DEFAULT_MAX_ITEMS);
        let mut intern = InternTable::with_capacity(1024);
        let h = hash_u64_pair(0, 0);
        let id = intern.intern_in(
            &mut entries,
            h,
            |b, i| b.get(BankId::from_raw(i)).data == NameData::Anon,
            |b| {
                b.push(NameEntry {
                    data: NameData::Anon,
                    hash: h,
                })
                .expect("name cap")
                .raw()
            },
            |b, i| b.get(BankId::from_raw(i)).hash,
        );
        debug_assert_eq!(id, Self::ANON);
        Self { entries, intern }
    }

    /// Number of interned names (including `0 = Anon`).
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when only `Anon` is present.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.len() <= 1
    }

    /// Captures the current watermark for a subsequent [`Self::rewind`].
    #[inline]
    pub fn mark(&self) -> BankMark {
        self.entries.mark()
    }

    /// Rewinds any names interned after `mark` in O(|delta|) without tombstones.
    pub fn rewind(&mut self, mark: BankMark) {
        debug_assert!(!mark.is_empty());
        let cur = self.entries.len() as u32;
        let target = (mark.len() as u32).max(1);
        if target >= cur {
            return;
        }
        for id in (target..cur).rev() {
            let h = self.entries.get(BankId::from_raw(id)).hash;
            let removed = self.intern.remove_id(h, id);
            debug_assert!(removed);
        }
        self.entries.rewind(mark);
    }

    /// Retrieves [`NameData`] for `id`.
    #[inline(always)]
    pub fn get(&self, id: NameId) -> &NameData {
        &self.entries.get(BankId::from_raw(id)).data
    }

    /// Interns `pre.s`.
    pub fn mk_str(&mut self, pre: NameId, s: &str) -> NameId {
        let h = hash_u64_pair(hash_u64_pair(1, pre as u64), hash_bytes(s.as_bytes()));
        self.intern.intern_in(
            &mut self.entries,
            h,
            |b, i| matches!(&b.get(BankId::from_raw(i)).data, NameData::Str(p, x) if *p == pre && x == s),
            |b| {
                b.push(NameEntry {
                    data: NameData::Str(pre, s.to_owned()),
                    hash: h,
                })
                .expect("name cap")
                .raw()
            },
            |b, i| b.get(BankId::from_raw(i)).hash,
        )
    }

    /// Interns `pre.num`.
    pub fn mk_num(&mut self, pre: NameId, num: u64) -> NameId {
        let h = hash_u64_pair(hash_u64_pair(2, pre as u64), num);
        self.intern.intern_in(
            &mut self.entries,
            h,
            |b, i| matches!(b.get(BankId::from_raw(i)).data, NameData::Num(p, n) if p == pre && n == num),
            |b| {
                b.push(NameEntry {
                    data: NameData::Num(pre, num),
                    hash: h,
                })
                .expect("name cap")
                .raw()
            },
            |b, i| b.get(BankId::from_raw(i)).hash,
        )
    }

    /// Looks up `pre.s` without mutating the arena.
    #[inline]
    pub fn lookup_str(&self, pre: NameId, s: &str) -> Option<NameId> {
        let h = hash_u64_pair(hash_u64_pair(1, pre as u64), hash_bytes(s.as_bytes()));
        self.intern.find_id(h, |i| {
            matches!(&self.entries.get(BankId::from_raw(i)).data, NameData::Str(p, x) if *p == pre && x == s)
        })
    }

    /// Looks up `pre.num` without mutating the arena.
    #[inline]
    pub fn lookup_num(&self, pre: NameId, num: u64) -> Option<NameId> {
        let h = hash_u64_pair(hash_u64_pair(2, pre as u64), num);
        self.intern.find_id(h, |i| {
            matches!(self.entries.get(BankId::from_raw(i)).data, NameData::Num(p, n) if p == pre && n == num)
        })
    }

    /// Looks up a dotted path (supporting both string and numeric segments) without mutating `self`.
    pub fn lookup_dotted(&self, dotted: &str) -> Option<NameId> {
        if dotted.is_empty() {
            return Some(Self::ANON);
        }
        let mut cur = Self::ANON;
        for part in dotted.split('.') {
            if part.is_empty() {
                continue;
            }
            cur = if let Ok(num) = part.parse::<u64>()
                && let Some(id) = self.lookup_num(cur, num)
            {
                id
            } else {
                self.lookup_str(cur, part)?
            };
        }
        Some(cur)
    }

    /// Interns a dotted ASCII path such as `"Nat.add"` or `"Quot.lift"`.
    pub fn parse_dotted(&mut self, dotted: &str) -> NameId {
        let mut cur = Self::ANON;
        for part in dotted.split('.') {
            if !part.is_empty() {
                cur = self.mk_str(cur, part);
            }
        }
        cur
    }

    /// Formats `id` into human-readable dotted notation.
    pub fn display(&self, id: NameId) -> String {
        match self.get(id) {
            NameData::Anon => "[anonymous]".to_owned(),
            NameData::Str(0, s) => s.clone(),
            NameData::Num(0, n) => n.to_string(),
            NameData::Str(p, s) => format!("{}.{s}", self.display(*p)),
            NameData::Num(p, n) => format!("{}.{n}", self.display(*p)),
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
    /// Unrestricted (`unsafe`), forbidden inside `Safe` and `Partial` declarations.
    Unsafe,
}

/// Reducibility hint controlling lazy $\delta$-unfolding order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reducibility {
    /// Transparent abbreviation (`abbrev`).
    Abbrev,
    /// Standard semireducible definition with unfolding height `h`.
    Regular(u32),
    /// Never unfolded (`opaque`, `thm`, `partial`).
    Opaque,
}

/// Recursor computation rule for one constructor.
#[derive(Clone, Debug)]
pub struct RecRule {
    /// Constructor constant name.
    pub ctor: NameId,
    /// Number of non-parameter constructor fields.
    pub nfields: u32,
    /// Right-hand side expression applied to `(params, motives, minors, fields)`.
    pub rhs: ExprId,
}

/// Quotient constant role.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    /// `Quot : {α : Sort u} -> (α -> α -> Prop) -> Sort u`.
    Type,
    /// `Quot.mk`.
    Mk,
    /// `Quot.lift`.
    Lift,
    /// `Quot.ind`.
    Ind,
}

/// Admitted declaration payload inside [`Environment`].
#[derive(Clone, Debug)]
pub enum DeclKind {
    /// Postulated axiom.
    Axiom,
    /// Definition (`value` present when `Safe` and non-opaque).
    Def {
        /// Optional reducible body (`None` for opaque/partial definitions).
        value: Option<ExprId>,
        /// Unfolding priority hint.
        reducibility: Reducibility,
    },
    /// Proved theorem (proof irrelevance: body is NEVER stored for unfolding!).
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
        /// Constructor ordinal `0..ctors.len()`.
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
        /// K-like reduction enabled (singleton syntactic Prop eliminator).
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
    /// Monotonic admission order stamp (`0..`), enforcing strict causal order in parallel checks.
    pub order_id: u32,
    /// Kind-specific metadata.
    pub kind: DeclKind,
}

/// Pre-interned well-known names used for structurally-verified kernel primitives.
#[derive(Clone, Debug)]
pub struct WellKnownNames {
    /// `Nat`
    pub nat: NameId,
    /// `Nat.zero`
    pub nat_zero: NameId,
    /// `Nat.succ`
    pub nat_succ: NameId,
    /// `Nat.add`
    pub nat_add: NameId,
    /// `Nat.sub`
    pub nat_sub: NameId,
    /// `Nat.mul`
    pub nat_mul: NameId,
    /// `Nat.pow`
    pub nat_pow: NameId,
    /// `Nat.div`
    pub nat_div: NameId,
    /// `Nat.mod`
    pub nat_mod: NameId,
    /// `Nat.gcd`
    pub nat_gcd: NameId,
    /// `Nat.beq`
    pub nat_beq: NameId,
    /// `Nat.ble`
    pub nat_ble: NameId,
    /// `Nat.land`
    pub nat_land: NameId,
    /// `Nat.lor`
    pub nat_lor: NameId,
    /// `Nat.xor`
    pub nat_xor: NameId,
    /// `Nat.shiftLeft`
    pub nat_shl: NameId,
    /// `Nat.shiftRight`
    pub nat_shr: NameId,
    /// `Bool`
    pub bool_ty: NameId,
    /// `Bool.false`
    pub bool_false: NameId,
    /// `Bool.true`
    pub bool_true: NameId,
    /// `String`
    pub string_ty: NameId,
    /// `String.mk`
    pub string_mk: NameId,
    /// `String.ofList`
    pub string_of_list: NameId,
    /// `Char`
    pub char_ty: NameId,
    /// `Char.ofNat`
    pub char_of_nat: NameId,
    /// `List`
    pub list_ty: NameId,
    /// `List.nil`
    pub list_nil: NameId,
    /// `List.cons`
    pub list_cons: NameId,
    /// `Quot`
    pub quot: NameId,
    /// `Quot.mk`
    pub quot_mk: NameId,
    /// `Quot.lift`
    pub quot_lift: NameId,
    /// `Quot.ind`
    pub quot_ind: NameId,
    /// `outParam`
    pub out_param: NameId,
    /// `semiOutParam`
    pub semi_out_param: NameId,
    /// `optParam`
    pub opt_param: NameId,
    /// `autoParam`
    pub auto_param: NameId,
}

impl WellKnownNames {
    /// Interns all well-known names in `names`.
    pub fn new(names: &mut NameArena) -> Self {
        Self {
            nat: names.parse_dotted("Nat"),
            nat_zero: names.parse_dotted("Nat.zero"),
            nat_succ: names.parse_dotted("Nat.succ"),
            nat_add: names.parse_dotted("Nat.add"),
            nat_sub: names.parse_dotted("Nat.sub"),
            nat_mul: names.parse_dotted("Nat.mul"),
            nat_pow: names.parse_dotted("Nat.pow"),
            nat_div: names.parse_dotted("Nat.div"),
            nat_mod: names.parse_dotted("Nat.mod"),
            nat_gcd: names.parse_dotted("Nat.gcd"),
            nat_beq: names.parse_dotted("Nat.beq"),
            nat_ble: names.parse_dotted("Nat.ble"),
            nat_land: names.parse_dotted("Nat.land"),
            nat_lor: names.parse_dotted("Nat.lor"),
            nat_xor: names.parse_dotted("Nat.xor"),
            nat_shl: names.parse_dotted("Nat.shiftLeft"),
            nat_shr: names.parse_dotted("Nat.shiftRight"),
            bool_ty: names.parse_dotted("Bool"),
            bool_false: names.parse_dotted("Bool.false"),
            bool_true: names.parse_dotted("Bool.true"),
            string_ty: names.parse_dotted("String"),
            string_mk: names.parse_dotted("String.mk"),
            string_of_list: names.parse_dotted("String.ofList"),
            char_ty: names.parse_dotted("Char"),
            char_of_nat: names.parse_dotted("Char.ofNat"),
            list_ty: names.parse_dotted("List"),
            list_nil: names.parse_dotted("List.nil"),
            list_cons: names.parse_dotted("List.cons"),
            quot: names.parse_dotted("Quot"),
            quot_mk: names.parse_dotted("Quot.mk"),
            quot_lift: names.parse_dotted("Quot.lift"),
            quot_ind: names.parse_dotted("Quot.ind"),
            out_param: names.parse_dotted("outParam"),
            semi_out_param: names.parse_dotted("semiOutParam"),
            opt_param: names.parse_dotted("optParam"),
            auto_param: names.parse_dotted("autoParam"),
        }
    }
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
    /// Original binder name (`NameArena::ANON` if anonymous).
    pub name: NameId,
    /// Original Lean binder info (`Default`, `Implicit`, `StrictImplicit`, `InstImplicit`).
    pub bi: BinderInfo,
}

/// Surface signature metadata attached to a [`ConstantInfo`] (outside 16B `ExprEntry`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeclSigMeta {
    /// Outer `Pi` telescope parameter names and `BinderInfo`s (`outer -> inner`).
    pub params: Vec<ParamMeta>,
    /// Outer `Lam` + leading `Let` binder names/infos on the body (`outer -> inner`).
    pub val_binders: Vec<ParamMeta>,
}

/// Single-owner watermark capturing [`Environment`] state for O(|delta|) session rollback.
#[derive(Clone, Debug)]
pub struct EnvMark {
    names_mark: BankMark,
    const_log_len: usize,
    base_expr_nodes: u32,
    base_level_len: u32,
    nat_verified: bool,
    bool_verified: bool,
    quot_initialized: bool,
}

#[derive(Default)]
struct CachedTcHolder(Option<Box<crate::tc::SavedTcState>>);

impl Clone for CachedTcHolder {
    #[inline]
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

/// Verified Lean 4 kernel environment.
#[derive(Clone, Debug)]
pub struct Environment {
    /// Interned names.
    pub names: NameArena,
    /// Interned universe levels.
    pub levels: LevelArena,
    /// Interned expressions (environment types + reducible bodies; theorem proofs excluded!).
    pub exprs: ExprArena,
    /// Well-known primitive identifiers.
    pub wk: WellKnownNames,
    constants: FlatMap<NameId, ConstantInfo>,
    const_log: Vec<NameId>,
    sigs: FlatMap<NameId, DeclSigMeta>,
    axioms_used: FlatSet<NameId>,
    /// True only after `Nat` has been verified with standard `zero` / `succ` shape.
    pub nat_verified: bool,
    /// True only after `Bool` has been verified with standard `false` / `true` shape.
    pub bool_verified: bool,
    /// True once `Quot` type has been initialized.
    pub quot_initialized: bool,
    sealed_watermark: Option<(usize, usize)>,
    tc_saved: CachedTcHolder,
    tc_persist_ceiling: u32,
}

impl Default for Environment {
    fn default() -> Self {
        Self::new()
    }
}

/// Reusable O(|E|) causal-order & polymorphic well-formedness summary cache.
#[derive(Clone, Debug, Default)]
pub struct WfCache {
    safe_max_order: Vec<u32>,
    poly_ok_mask: Vec<u8>,
    lp_dict: Vec<Vec<NameId>>,
    visited: Vec<u64>,
    touched: Vec<usize>,
    post_order: Vec<ExprId>,
}

impl WfCache {
    /// Creates an empty [`WfCache`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Pre-allocates exact capacity for `cap` expression nodes to avoid realloc fragmentation.
    pub fn reserve_exact_nodes(&mut self, cap: usize) {
        if cap > self.safe_max_order.capacity() {
            self.safe_max_order
                .reserve_exact(cap - self.safe_max_order.len());
            self.poly_ok_mask
                .reserve_exact(cap - self.poly_ok_mask.len());
            let words = cap.div_ceil(64);
            if words > self.visited.capacity() {
                self.visited.reserve_exact(words - self.visited.len());
            }
        }
    }

    fn ensure_cap(&mut self, expr_len: usize) {
        if self.safe_max_order.len() < expr_len {
            self.safe_max_order.resize(expr_len, u32::MAX);
            self.poly_ok_mask.resize(expr_len, 0);
        }
        let words = expr_len.div_ceil(64);
        if self.visited.len() < words {
            self.visited.resize(words, 0);
        }
    }

    fn intern_lparams(&mut self, lparams: &[NameId]) -> u8 {
        if lparams.is_empty() {
            return 0;
        }
        if let Some(pos) = self.lp_dict.iter().position(|x| x.as_slice() == lparams) {
            return 1u8 << pos;
        }
        if self.lp_dict.len() < 8 {
            let bit = 1u8 << self.lp_dict.len();
            self.lp_dict.push(lparams.to_vec());
            bit
        } else {
            0
        }
    }

    fn clear_visited(&mut self) {
        for idx in self.touched.drain(..) {
            self.visited[idx] = 0;
        }
        self.post_order.clear();
    }
}

impl Environment {
    /// Creates an empty [`Environment`].
    #[inline]
    pub fn new() -> Self {
        Self::with_expr_capacity(4096)
    }

    /// Creates an empty [`Environment`] pre-sized for `expr_cap` expression nodes.
    pub fn with_expr_capacity(expr_cap: usize) -> Self {
        let mut names = NameArena::new();
        let wk = WellKnownNames::new(&mut names);
        Self {
            names,
            levels: LevelArena::new(),
            exprs: ExprArena::with_node_capacity(expr_cap),
            wk,
            constants: FlatMap::with_capacity(1024),
            const_log: Vec::with_capacity(1024),
            sigs: FlatMap::with_capacity(256),
            axioms_used: FlatSet::new(),
            nat_verified: false,
            bool_verified: false,
            quot_initialized: false,
            sealed_watermark: None,
            tc_saved: CachedTcHolder(None),
            tc_persist_ceiling: u32::MAX,
        }
    }

    /// Sets the maximum `order_id + 1` allowed to enter persistent closed-term caches.
    #[inline]
    pub(crate) fn set_tc_persist_ceiling(&mut self, ceiling: u32) -> u32 {
        std::mem::replace(&mut self.tc_persist_ceiling, ceiling)
    }

    /// Drops cached single-threaded typechecker state.
    #[inline]
    pub(crate) fn invalidate_tc_cache(&mut self) {
        self.tc_saved.0 = None;
    }

    /// Removes a temporary constant pre-inserted during inductive block checking.
    #[inline]
    pub(crate) fn remove_constant(&mut self, name: NameId) {
        if let Some(removed) = self.constants.remove(&name) {
            if removed.order_id < self.tc_persist_ceiling {
                self.tc_saved.0 = None;
            }
            if let Some(pos) = self.const_log.iter().rposition(|&n| n == name) {
                self.const_log.remove(pos);
            }
        }
        let _ = self.sigs.remove(&name);
        let _ = self.axioms_used.remove(&name);
    }

    /// Seals expression and level arenas into immutable `Arc` bases for O(1) worker forks.
    pub fn seal_shared(&mut self) {
        self.tc_saved.0 = None;
        self.levels.seal_shared();
        self.exprs.seal_shared();
    }

    /// Captures a single-owner [`EnvMark`] watermark so subsequent declarations and arena
    /// allocations can be rolled back in O(|delta|) via [`Self::rollback`].
    pub fn checkpoint(&mut self) -> EnvMark {
        if let Some((sc, sn)) = self.sealed_watermark {
            assert!(
                self.const_log.len() == sc
                    && self.names.len() == sn
                    && self.exprs.overlay_is_empty()
                    && self.levels.overlay_is_empty(),
                "nested checkpoint with dirty overlay is forbidden; rollback first"
            );
        }
        self.seal_shared();
        self.sealed_watermark = Some((self.const_log.len(), self.names.len()));
        EnvMark {
            names_mark: self.names.mark(),
            const_log_len: self.const_log.len(),
            base_expr_nodes: self.exprs.base_len(),
            base_level_len: self.levels.base_len(),
            nat_verified: self.nat_verified,
            bool_verified: self.bool_verified,
            quot_initialized: self.quot_initialized,
        }
    }

    /// Rolls the environment back to `mark`, removing delta constants/signatures/names
    /// without tombstones and resetting `levels` + `exprs` overlays in O(1).
    pub fn rollback(&mut self, mark: &EnvMark) {
        self.rollback_with(mark, |_| {});
    }

    /// Rolls the environment back to `mark`, invoking `on_remove` for each delta `NameId`.
    pub fn rollback_with(&mut self, mark: &EnvMark, mut on_remove: impl FnMut(NameId)) {
        assert_eq!(
            self.exprs.base_len(),
            mark.base_expr_nodes,
            "cannot rollback past a nested seal_shared/checkpoint"
        );
        assert_eq!(
            self.levels.base_len(),
            mark.base_level_len,
            "cannot rollback past a nested level seal_shared/checkpoint"
        );
        if mark.const_log_len < self.const_log.len() {
            for name in self.const_log.drain(mark.const_log_len..).rev() {
                let _ = self.constants.remove(&name);
                let _ = self.sigs.remove(&name);
                let _ = self.axioms_used.remove(&name);
                on_remove(name);
            }
        }
        self.names.rewind(mark.names_mark);
        self.levels.reset_overlay();
        self.exprs.reset_worker_overlay();
        self.nat_verified = mark.nat_verified;
        self.bool_verified = mark.bool_verified;
        self.quot_initialized = mark.quot_initialized;
        self.tc_saved.0 = None;
    }

    /// Attaches surface binder signature metadata for constant `name`.
    #[inline]
    pub fn set_sig_meta(&mut self, name: NameId, meta: DeclSigMeta) {
        if !meta.params.is_empty() || !meta.val_binders.is_empty() {
            self.sigs.insert(name, meta);
        }
    }

    /// Looks up surface binder signature metadata for constant `name`.
    #[inline]
    pub fn get_sig_meta(&self, name: NameId) -> Option<&DeclSigMeta> {
        self.sigs.get(&name)
    }

    /// Runs a single-threaded typechecker pass inside a transient expression overlay
    /// when sealed, or reuses the primary arena directly during unsealed ingestion.
    #[inline]
    pub fn with_transient_tc<R>(
        &mut self,
        f: impl FnOnce(&mut crate::tc::TypeChecker<'_>) -> R,
    ) -> R {
        if !self.exprs.has_base() {
            return self.with_tc(f);
        }
        let unseal = self.exprs.begin_transient_scope();
        let res = self.with_tc(f);
        if self.exprs.end_transient_scope(unseal) {
            self.tc_saved.0 = None;
        }
        res
    }
    /// Runs a single-threaded typechecker pass mutating `self.exprs` and `self.levels` in place,
    /// reusing persistent closed-term caches across sequential calls.
    #[inline]
    pub fn with_tc<R>(&mut self, f: impl FnOnce(&mut crate::tc::TypeChecker<'_>) -> R) -> R {
        let exprs = std::mem::replace(&mut self.exprs, ExprArena::empty_placeholder());
        let levels = std::mem::replace(&mut self.levels, LevelArena::empty_placeholder());
        let saved = self
            .tc_saved
            .0
            .take()
            .unwrap_or_else(|| Box::new(crate::tc::SavedTcState::new()));
        let persist_ceil = self.tc_persist_ceiling.min(self.constants.len() as u32);
        let mut tc = crate::tc::TypeChecker::from_saved(self, exprs, levels, saved, persist_ceil);
        let res = f(&mut tc);
        let (exprs, levels, saved) = tc.into_parts();
        self.exprs = exprs;
        self.levels = levels;
        self.tc_saved.0 = Some(saved);
        res
    }

    /// Runs a persistent local-context [`crate::tc::ScopedTcSession`] mutating `self.exprs` and `self.levels` in place.
    #[inline]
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
            .unwrap_or_else(|| Box::new(crate::tc::SavedTcState::new()));
        let persist_ceil = self.tc_persist_ceiling.min(self.constants.len() as u32);
        let mut sess =
            crate::tc::ScopedTcSession::from_saved(self, exprs, levels, saved, persist_ceil);
        let res = f(&mut sess);
        let (exprs, levels, saved) = sess.into_parts();
        self.exprs = exprs;
        self.levels = levels;
        self.tc_saved.0 = Some(saved);
        res
    }

    /// Number of admitted constants in the environment.
    #[inline]
    pub fn len(&self) -> usize {
        self.constants.len()
    }

    /// Returns `true` when no constants have been admitted.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.constants.is_empty()
    }

    /// Looks up a constant by [`NameId`].
    #[inline(always)]
    pub fn get(&self, name: NameId) -> Option<&ConstantInfo> {
        self.constants.get(&name)
    }

    /// Looks up a constant visible strictly before `order_ceiling`.
    #[inline(always)]
    pub fn get_visible(&self, name: NameId, order_ceiling: u32) -> Option<&ConstantInfo> {
        self.get(name).filter(|info| info.order_id < order_ceiling)
    }

    /// Returns `true` if `name` is already declared.
    #[inline(always)]
    pub fn contains(&self, name: NameId) -> bool {
        self.constants.contains_key(&name)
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

    /// Inserts a newly verified [`ConstantInfo`], rejecting duplicate declarations
    /// and stamping `order_id` monotonically.
    pub fn insert(&mut self, mut info: ConstantInfo) -> Result<(), KernelError> {
        if self.contains(info.name) {
            return Err(KernelError::new(
                Some(self.names.display(info.name)),
                "duplicate declaration name",
            ));
        }
        info.order_id = self.constants.len() as u32;
        if matches!(info.kind, DeclKind::Axiom) {
            self.axioms_used.insert(info.name);
        }
        let is_quot = matches!(info.kind, DeclKind::Quot(_));
        let name = info.name;
        self.constants.insert(name, info);
        self.const_log.push(name);
        if is_quot
            || name == self.wk.string_of_list
            || name == self.wk.string_mk
            || name == self.wk.list_cons
            || name == self.wk.list_nil
            || name == self.wk.char_ty
            || name == self.wk.char_of_nat
        {
            self.tc_saved.0 = None;
        }
        if name == self.wk.nat_succ || name == self.wk.nat {
            let prev = self.nat_verified;
            self.refresh_nat_verified();
            if self.nat_verified != prev {
                self.tc_saved.0 = None;
            }
        }
        if name == self.wk.bool_true || name == self.wk.bool_ty {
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
        if ind.safety != Safety::Safe || !ind.level_params.is_empty() {
            return;
        }
        if self.exprs.kind(ind.ty) != ExprKind::Sort(LevelArena::ONE) {
            return;
        }
        let DeclKind::Inductive {
            num_params: 0,
            num_indices: 0,
            ref ctors,
            ref all,
            ..
        } = ind.kind
        else {
            return;
        };
        if all.as_slice() != [self.wk.nat]
            || ctors.as_slice() != [self.wk.nat_zero, self.wk.nat_succ]
        {
            return;
        }
        let Some(z) = self.get(self.wk.nat_zero) else {
            return;
        };
        let Some(s) = self.get(self.wk.nat_succ) else {
            return;
        };
        if matches!(
            z.kind,
            DeclKind::Constructor {
                num_fields: 0,
                cidx: 0,
                ..
            }
        ) && matches!(
            s.kind,
            DeclKind::Constructor {
                num_fields: 1,
                cidx: 1,
                ..
            }
        ) {
            // Verify `Nat.succ : Nat -> Nat`
            if let ExprKind::Pi(_, _, dom, cod) = self.exprs.kind(s.ty)
                && let ExprKind::Const(dn, dsl) = self.exprs.kind(dom)
                && let ExprKind::Const(cn, csl) = self.exprs.kind(cod)
                && dn == self.wk.nat
                && cn == self.wk.nat
                && dsl.is_empty()
                && csl.is_empty()
            {
                self.nat_verified = true;
            }
        }
    }

    fn refresh_bool_verified(&mut self) {
        let Some(ind) = self.get(self.wk.bool_ty) else {
            return;
        };
        if ind.safety != Safety::Safe || !ind.level_params.is_empty() {
            return;
        }
        if let ExprKind::Sort(u) = self.exprs.kind(ind.ty)
            && self.levels.get(u) == LevelData::Succ(LevelArena::ZERO)
            && let DeclKind::Inductive {
                num_params: 0,
                num_indices: 0,
                ref ctors,
                ref all,
                ..
            } = ind.kind
            && all.as_slice() == [self.wk.bool_ty]
            && ctors.as_slice() == [self.wk.bool_false, self.wk.bool_true]
            && let (Some(bf), Some(bt)) =
                (self.get(self.wk.bool_false), self.get(self.wk.bool_true))
            && matches!(
                bf.kind,
                DeclKind::Constructor {
                    num_fields: 0,
                    cidx: 0,
                    ..
                }
            )
            && matches!(
                bt.kind,
                DeclKind::Constructor {
                    num_fields: 0,
                    cidx: 1,
                    ..
                }
            )
        {
            self.bool_verified = true;
        }
    }

    /// Checks static well-formedness of expression `e` against constants admitted strictly
    /// before `order_ceiling` (plus `allowed_self` for `Unsafe` mutual definitions).
    pub fn check_expr_wf_upto(
        &self,
        e: ExprId,
        level_params: &[NameId],
        caller_safety: Safety,
        order_ceiling: u32,
        allowed_self: &[NameId],
    ) -> Result<(), KernelError> {
        let mut scratch = WfCache::new();
        self.check_expr_wf_monotonic(
            e,
            level_params,
            caller_safety,
            order_ceiling,
            allowed_self,
            &mut scratch,
        )
    }

    /// Monotonic-ceiling well-formedness check sharing an O(|E|) causal & polymorphic [`WfCache`].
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
        cache.ensure_cap(self.exprs.len());
        cache.clear_visited();
        let can_promote = caller_safety == Safety::Safe && allowed_self.is_empty();
        let lp_bit = cache.intern_lparams(level_params);
        let mut stack: Vec<(ExprId, bool)> = vec![(e, false)];
        let res = (|| -> Result<(), KernelError> {
            while let Some((cur, post)) = stack.pop() {
                if post {
                    let mo = match self.exprs.kind(cur) {
                        ExprKind::BVar(_)
                        | ExprKind::FVar(_)
                        | ExprKind::NatVal(_)
                        | ExprKind::StrVal(_)
                        | ExprKind::Sort(_) => 0,
                        ExprKind::Const(name, _) => self
                            .get(name)
                            .map_or(u32::MAX, |i| i.order_id.saturating_add(1)),
                        ExprKind::App(a, b)
                        | ExprKind::Lam(_, _, a, b)
                        | ExprKind::Pi(_, _, a, b) => {
                            cache.safe_max_order[a as usize].max(cache.safe_max_order[b as usize])
                        }
                        ExprKind::Let(_, t, v, b) => cache.safe_max_order[t as usize]
                            .max(cache.safe_max_order[v as usize])
                            .max(cache.safe_max_order[b as usize]),
                        ExprKind::Proj(_, _, s) => cache.safe_max_order[s as usize],
                        ExprKind::Subst(inner, env_id) => self
                            .exprs
                            .env_slice(env_id)
                            .iter()
                            .fold(cache.safe_max_order[inner as usize], |acc, &v| {
                                acc.max(cache.safe_max_order[v as usize])
                            }),
                    };
                    if mo != u32::MAX {
                        cache.safe_max_order[cur as usize] = mo;
                        if self.exprs.has_level_param(cur) {
                            cache.poly_ok_mask[cur as usize] |= lp_bit;
                        }
                    }
                    continue;
                }

                let idx = cur as usize;
                let has_lp = self.exprs.has_level_param(cur);
                let mo = cache.safe_max_order[idx];
                if mo != u32::MAX
                    && mo <= order_ceiling
                    && (!has_lp || (cache.poly_ok_mask[idx] & lp_bit) != 0)
                {
                    continue;
                }
                let word = idx >> 6;
                let bit = 1u64 << (cur & 63);
                if (cache.visited[word] & bit) != 0 {
                    continue;
                }
                if cache.visited[word] == 0 {
                    cache.touched.push(word);
                }
                cache.visited[word] |= bit;
                if can_promote {
                    stack.push((cur, true));
                }

                match self.exprs.kind(cur) {
                    ExprKind::BVar(_) | ExprKind::FVar(_) => {}
                    ExprKind::NatVal(_) => {
                        if !self.nat_verified {
                            return Err(KernelError::new(
                                None,
                                "Nat literal used before valid Nat type",
                            ));
                        }
                    }
                    ExprKind::StrVal(_) => {
                        if !self.nat_verified || !self.contains(self.wk.string_ty) {
                            return Err(KernelError::new(
                                None,
                                "String literal used before String/Nat types",
                            ));
                        }
                    }
                    ExprKind::Sort(u) => {
                        if !self.levels.check_params(u, level_params) {
                            return Err(KernelError::new(
                                None,
                                "undeclared universe parameter in Sort",
                            ));
                        }
                    }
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
                                    "universe level arity mismatch on `{}`: expected {}, got {}",
                                    self.names.display(name),
                                    info.level_params.len(),
                                    us.len()
                                ),
                            ));
                        }
                        for &u in us {
                            if !self.levels.check_params(u, level_params) {
                                return Err(KernelError::new(
                                    None,
                                    format!(
                                        "undeclared universe parameter in `{}`",
                                        self.names.display(name)
                                    ),
                                ));
                            }
                        }
                    }
                    ExprKind::App(f, a) => {
                        stack.push((a, false));
                        stack.push((f, false));
                    }
                    ExprKind::Lam(_, _, t, b) | ExprKind::Pi(_, _, t, b) => {
                        stack.push((b, false));
                        stack.push((t, false));
                    }
                    ExprKind::Let(_, t, v, b) => {
                        stack.push((b, false));
                        stack.push((v, false));
                        stack.push((t, false));
                    }
                    ExprKind::Proj(_, _, s) => {
                        stack.push((s, false));
                    }
                    ExprKind::Subst(inner, env_id) => {
                        for &v in self.exprs.env_slice(env_id) {
                            stack.push((v, false));
                        }
                        stack.push((inner, false));
                    }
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
        self.check_expr_wf_upto(e, level_params, caller_safety, u32::MAX, &[])
    }
}
