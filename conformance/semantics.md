# Conformance and Soundness Specification

`leanker` implements the Calculus of Inductive Constructions (CIC) of Lean 4 (`v4.35.0` binary `.olean` and NDJSON wire compatibility) under a `#![forbid(unsafe_code)]` stratified narrow-waist architecture:

- **Soundness TCB (`S0 syntax/`, `S1 nbe/`, `S2 check/` — migrating from `expr`, `env`, `induct`, `tc`; target `<= 5,400` Production SLOC)**: deterministic, pure safe Rust with zero upward imports from I/O, tactics, or surface frontends; sole trust anchor for well-formedness, universe algebra, NbE operational reduction, definitional equality, and inductive positivity/elimination.
- **Certifying Toolchain and Differential Auditors (`S3 io/`, `open/`, `solve/`, `lang/`, plus `driver` and `perf` — migrating from `import`, `olean`, `io`, `solve`, `lang`)**: untrusted term producers, wire decoders, and external anti-masking equivalence auditors (`io/equiv.rs`); every declaration must pass TCB well-formedness and CIC typing before admission.

## 1. Universe Algebra (`syntax/level.rs`, `nbe/memo.rs`, `tc.rs`)

1. **Non-cumulativity**: `Sort u : Sort (u + 1)` with no subtyping `Sort u <= Sort (u + 1)`. In particular, `Sort u : Sort u` (Girard self-containment) is rejected for every `u` including `Prop` (`Sort 0`).
2. **Impredicative `Prop` via `imax`**:
   - `imax(u, 0) = 0` for all `u`; `imax(0, v) = v`; `imax(u, succ v) = max(u, succ v)`.
   - For polymorphic `Pi (x : A) -> B` with `A : Sort u` and `B : Sort v`, the product inhabits `Sort (imax u v)`. A polymorphic level expression `l1 <= l2` holds iff normalization and assignment check pass across concrete substitutions (preventing `imax(u, v)` from collapsing to `0` while `v` may instantiate to `succ _`).
3. **Closed universe parameter discipline**: every `LevelView::Param(p)` occurring in a declaration's type or value must belong to that declaration's deduplicated `level_params` list.

## 2. Closed-Term Admission, Hierarchical Names, Safety Lattice, and Acyclicity (`syntax/name.rs`, `env.rs`, `expr.rs`)

1. **Zero loose De Bruijn variables at admission**: `Environment::check_expr_wf` rejects any root expression with `loose_bvar_range > 0` or any lingering `ExprKind::FVar` (`has_fvar == true`).
2. **Hierarchical `NameBank` discipline (`syntax/name.rs`)**: `NameId(0)` (`ANON_NAME`) is permanently reserved for `NameView::Anon`; policy name lookups (`lookup_policy_name`) require strictly non-empty string segments so numeric segments (`Nat.0`) cannot spoof policy identifiers, and string segment lengths are guarded below the `u32` kind sentinel ceiling.
3. **Safety lattice (`Safe < Partial < Unsafe`)**:
   - `Safety::Safe` declarations (and all `Theorem`s) may only reference `Safety::Safe` constants.
   - `Safety::Partial` declarations may not reference `Safety::Unsafe` constants.
4. **Topological `order_id` acyclicity**: constants receive strictly monotonic `order_id`s upon `Environment::insert` (except mutual inductive blocks checked atomically by `induct.rs`); any constant reference outside the admitted environment or violating `order_id` ordering is rejected.

## 3. Inductive Types, Strict Positivity, and Large Elimination (`induct.rs`)

1. **Strict positivity**: in every constructor telescope of an inductive family `I`, recursive occurrences of `I` may appear only strictly positively in parameter domains—never to the left of an arrow inside a constructor argument (`(I -> False) -> I` Curry paradox and `((I -> Prop) -> Prop) -> I` Cantor nested non-positivity are rejected).
2. **`Prop` large elimination restriction**: an inductive type `I : ... -> Prop` may eliminate into `Sort u` with `u != 0` (`Type _`) only when `I` has zero constructors (`False`), or `I` has exactly one constructor and every non-parameter field of that constructor either inhabits `Prop` or appears as an index of `I` (syntactic subsingleton criterion; e.g., `Eq`, `Acc`). Multi-constructor `Prop` inductives (`Or`) and existential wrappers carrying data (`Exists`, `PBoxNat`) cannot eliminate or project (`ExprKind::Proj`) into `Type _`.
3. **Canonical recursor synthesis**: `induct.rs` synthesizes canonical eliminator signatures and reduction rules (`RecRule`); imported recursors whose type or iota-rules diverge from the synthesized signature are rejected.

## 4. Definitional Equality, Proof Irrelevance, and Anti-Masking (`tc.rs`, `io/equiv.rs`)

1. **Reduction and proof irrelevance**: `is_def_eq` decides beta, delta (respecting `Reducibility` hints and `Theorem`/`Opaque` opacity barriers), zeta (`let`), iota (recursor rules), structure eta, `Proj` reduction, `Quot.lift` (`Quot.mk`), kernel `Nat` literal arithmetic, and **proof irrelevance** (any two inhabitants `p, q : P` where `P : Prop` are definitionally equal).
2. **Dual-tier open/closed NbE isolation**: Closed global declarations evaluate in `Tier 0` (`OPEN_BIT == 0`), while binder-opened local variables and tentative inductive block constants route at birth to `Tier 1` (`OPEN_BIT == 1`) and truncate in `O(1)` at declaration boundaries without polluting closed caches or conversion verdicts.
3. **Anti-masking equivalence auditing (`io/equiv.rs`)**:
   - `audit_against_challenge_ndjson` loads the trusted challenge environment independently, imports the candidate's target type into the verified solution environment, checks `is_def_eq(candidate_ty, target_ty)` across a fresh `TypeChecker`, verifies `DeclKind::Theorem` and `Safety::Safe`, and checks that the transitive axiom bitmask is a subset of `permitted_axioms` (`sorryAx` and `UNSAFE_OR_PARTIAL_BIT` are unconditionally rejected).
   - `audit_strict_olean_equivalence` decodes upstream Lean 4 `.olean` binaries directly and certifies `typeDefEq` and `valueDefEq` for every target and withheld declaration.

## 5. Claim Audits and Driver Error Classification

The public `ClaimSet` contract is shared by standalone exports (`audit.rs`) and Python specifications (`io/claims.rs` with equivalence checks in `io/equiv.rs`). Audits pin referenced definitions, inductive constructors, and allowed-axiom types so candidate imports cannot silently change their meaning. With an empty `require`, the specification's theorems become the required claims. A `Session`'s `allowed_axioms` policy only narrows: later requests intersect with the session policy and cannot widen it.

Driver failures map deterministically to five categories: `ProofRejectedError`, `PolicyViolationError`, `UnsupportedFormatError`, `MissingImportError`, and `EngineInternalError`. Each is a `VerifyError` / `LeankerError` subtype. The trusted computing boundary is `S0..S2` above; drivers, decoders, and producers do not extend it.
