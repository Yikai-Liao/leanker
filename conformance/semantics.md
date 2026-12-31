# Conformance and Soundness Specification

`leanker` implements the Calculus of Inductive Constructions (CIC) of Lean 4 (`v4.35.0` binary `.olean` and NDJSON wire compatibility) under a `#![forbid(unsafe_code)]` stratified narrow-waist architecture:

- **Soundness TCB (`S0 syntax/`, `S1 nbe/`, `S2 check/`, plus remaining root `expr.rs` and `induct.rs`, targeting `<= 5,400` Production SLOC)**. Safe Rust admission, well-formedness, universe algebra, reduction, conversion, and inductive checking form the trust anchor. `policy.toml` records `phase = "refactor"`. Stateful compatibility modules are explicitly listed in `[code.legacy].globs` while the passive-store P3 architecture is completed.
- **Certifying toolchain and differential auditors (`S3 io/`, `solve/`, plus `driver` and `perf`)**. These are untrusted producers and decoders. Every declaration must pass TCB well-formedness and CIC typing before admission.

The root monoliths `import.rs`, `olean.rs`, `env.rs`, and `tc.rs` have been deleted. Readers live in `io/import/` and `io/olean/`, environment implementation in `syntax/theory*.rs`, and checking/reduction in `check/` and `nbe/`. Directory-wide b8/b9 rules track P3 and purity requirements alongside the explicit compatibility inventory. See the [engine reference](../docs/design/engine.md) for migration ownership and exit criteria.

## 1. Universe Algebra (`syntax/level.rs`, `nbe/memo.rs`, `check/`)

1. **Non-cumulativity**: `Sort u : Sort (u + 1)` with no subtyping `Sort u <= Sort (u + 1)`. In particular, `Sort u : Sort u` (Girard self-containment) is rejected for every `u` including `Prop` (`Sort 0`).
2. **Impredicative `Prop` via `imax`**:
   - `imax(u, 0) = 0` for all `u`; `imax(0, v) = v`; `imax(u, succ v) = max(u, succ v)`.
   - For polymorphic `Pi (x : A) -> B` with `A : Sort u` and `B : Sort v`, the product inhabits `Sort (imax u v)`. A polymorphic level expression `l1 <= l2` holds iff normalization and assignment check pass across concrete substitutions (preventing `imax(u, v)` from collapsing to `0` while `v` may instantiate to `succ _`).
3. **Closed universe parameter discipline**: every `LevelView::Param(p)` occurring in a declaration's type or value must belong to that declaration's deduplicated `level_params` list.

## 2. Closed-Term Admission, Hierarchical Names, Safety Lattice, and Acyclicity (`syntax/name.rs`, `syntax/theory*.rs`, `expr.rs`)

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

## 4. Definitional Equality, Proof Irrelevance, and Anti-Masking (`check/`, `nbe/`, `io/equiv.rs`)

1. **Reduction and proof irrelevance**: `is_def_eq` decides beta, delta (respecting `Reducibility` hints and `Theorem`/`Opaque` opacity barriers), zeta (`let`), iota (recursor rules), structure eta, `Proj` reduction, `Quot.lift` (`Quot.mk`), kernel `Nat` literal arithmetic, and **proof irrelevance** (any two inhabitants `p, q : P` where `P : Prop` are definitionally equal).
2. **Dual-tier open/closed NbE isolation**: Closed global declarations evaluate in `Tier 0` (`OPEN_BIT == 0`), while binder-opened local variables and tentative inductive block constants route at birth to `Tier 1` (`OPEN_BIT == 1`) and truncate in `O(1)` at declaration boundaries without polluting closed caches or conversion verdicts.
3. **Anti-masking equivalence auditing (`io/equiv.rs`)**:
   - `audit_against_challenge_ndjson` loads the trusted challenge environment independently, transfers the reference target type into the checked candidate environment, checks `is_def_eq(candidate_ty, target_ty)` across a fresh `TypeChecker`, requires a safe proven theorem in the candidate, and checks its complete, exact transitive axiom footprint against `permitted_axioms` and the pinned oracle signatures. Definition targets require safe definitions with retained values on both sides, compare type and body, and pass the same footprint policy. Incomplete footprints, non-safe dependencies, `sorryAx`, and `__lk.todoAx` are rejected.
   - `audit_strict_olean_equivalence` checks candidates against decoded `.olean` or independently retained declarations. A certificate distinguishes definitional equality, structural alpha-equivalence, and exact expression identity. Strict comparison rejects prohibited footprints; proof irrelevance alone cannot certify body identity.

## 5. Claim Audits and Driver Error Classification

`ClaimSet` checks an independent reference and candidate. Audits pin non-goal declarations and allowed-axiom types, require a safe proved theorem for each named proposition, and default to no candidate axioms. With no explicit `require`, the JSON/CLI driver infers a nonempty goal set from the reference, never from the candidate. Sessions share checked syntax without making previous declarations visible to new candidates. Request policy intersects with session policy; the leased environment is rolled back on success and failure.

The JSON driver reports `proof_rejected`, `policy_violation`, `unsupported_format`, `missing_import`, or `engine_internal`. Empty work, unknown commands and fields, and retired source formats fail closed. The trusted computing boundary is S0..S2; drivers, decoders and term producers do not extend it.

## 6. Rust Surface

`leanker` with no default features can be used in `no_std` crates. The crate-root `lk::specs!` invocation selects where contract attributes run: detached test-only modes ignore dependency feature unification, detached runtime mode uses the defining crate's test configuration or its own `runtime-contracts` feature, and inline mode uses the test configuration or `leanker/runtime-contracts` unless explicitly set to test only. A `Proof<P>` witness represents checked concrete operands, not static program verification or a CIC theorem. Source correspondence and external checker replay are not supplied by these interfaces.
