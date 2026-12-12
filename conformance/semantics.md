# Conformance and Soundness Specification

`leanker` implements the Calculus of Inductive Constructions (CIC) of Lean 4 (`v4.35.0` binary `.olean` and NDJSON wire compatibility) under a strict two-tier De Bruijn architecture:

- **Layer 0 Soundness TCB (`nat`, `level`, `expr`, `env`, `induct`, `tc`, and `io/equiv.rs`)**: `#![forbid(unsafe_code)]`, zero external `crates.io` dependencies, responsible for well-formedness, universe algebra, inductive positivity/elimination, definitional equality, and anti-masking equivalence auditing.
- **Layer 1 Certifying Toolchain (`lang`, `solve`, `io/lift`, `io/resugar`, `olean`, `import`, `driver`)**: untrusted term producers and format readers; every constant produced by Layer 1 must pass Layer 0 before admission into `Environment`.

## 1. Universe Algebra (`level.rs`, `tc.rs`)

1. **Non-cumulativity**: `Sort u : Sort (u + 1)` with no subtyping `Sort u <= Sort (u + 1)`. In particular, `Sort u : Sort u` (Girard self-containment) is rejected for every `u` including `Prop` (`Sort 0`).
2. **Impredicative `Prop` via `imax`**:
   - `imax(u, 0) = 0` for all `u`; `imax(0, v) = v`; `imax(u, succ v) = max(u, succ v)`.
   - For polymorphic `Pi (x : A) -> B` with `A : Sort u` and `B : Sort v`, the product inhabits `Sort (imax u v)`. A polymorphic level expression `l1 <= l2` holds iff normalization and assignment check pass across concrete substitutions (preventing `imax(u, v)` from collapsing to `0` while `v` may instantiate to `succ _`).
3. **Closed universe parameter discipline**: every `LevelData::Param(p)` occurring in a declaration's type or value must belong to that declaration's deduplicated `level_params` list.

## 2. Closed-Term Admission, Safety Lattice, and Acyclicity (`env.rs`, `expr.rs`)

1. **Zero loose De Bruijn variables at admission**: `Environment::check_expr_wf` rejects any root expression with `loose_bvar_range > 0` or any lingering `ExprKind::FVar` (`has_fvar == true`).
2. **Safety lattice (`Safe < Partial < Unsafe`)**:
   - `Safety::Safe` declarations (and all `Theorem`s) may only reference `Safety::Safe` constants.
   - `Safety::Partial` declarations may not reference `Safety::Unsafe` constants.
3. **Topological `order_id` acyclicity**: constants receive strictly monotonic `order_id`s upon `Environment::insert` (except mutual inductive blocks checked atomically by `induct.rs`); any constant reference outside the admitted environment or violating `order_id` ordering is rejected.

## 3. Inductive Types, Strict Positivity, and Large Elimination (`induct.rs`)

1. **Strict positivity**: in every constructor telescope of an inductive family `I`, recursive occurrences of `I` may appear only strictly positively in parameter domains—never to the left of an arrow inside a constructor argument (`(I -> False) -> I` Curry paradox and `((I -> Prop) -> Prop) -> I` Cantor nested non-positivity are rejected).
2. **`Prop` large elimination restriction**: an inductive type `I : ... -> Prop` may eliminate into `Sort u` with `u != 0` (`Type _`) only when `I` has zero constructors (`False`), or `I` has exactly one constructor and every non-parameter field of that constructor either inhabits `Prop` or appears as an index of `I` (syntactic subsingleton criterion; e.g., `Eq`, `Acc`). Multi-constructor `Prop` inductives (`Or`) and existential wrappers carrying data (`Exists`, `PBoxNat`) cannot eliminate or project (`ExprKind::Proj`) into `Type _`.
3. **Canonical recursor synthesis**: `induct.rs` synthesizes canonical eliminator signatures and reduction rules (`RecRule`); imported recursors whose type or iota-rules diverge from the synthesized signature are rejected.

## 4. Definitional Equality, Proof Irrelevance, and Anti-Masking (`tc.rs`, `io/equiv.rs`)

1. **Reduction and proof irrelevance**: `is_def_eq` decides beta, delta (respecting `Reducibility` hints and `Theorem`/`Opaque` opacity barriers), zeta (`let`), iota (recursor rules), structure eta, `Proj` reduction, `Quot.lift` (`Quot.mk`), kernel `Nat` literal arithmetic, and **proof irrelevance** (any two inhabitants `p, q : P` where `P : Prop` are definitionally equal).
2. **Scoped open-term invariance (`ScopedTcSession`)**: `TypeChecker` public entry points require `loose_bvar_range == 0`. `ScopedTcSession` opens bound variables into fresh high-bit `FVarId`s (`1 << 31 | slot`) when pushing binders and abstracts them back on exit while preserving `closed_whnf`, `closed_infer`, and `equiv` caches across scopes (`FVar`-free terms remain valid across `pop_binder`).
3. **Anti-masking equivalence auditing (`io/equiv.rs`)**:
   - `audit_against_challenge_ndjson` loads the trusted challenge environment independently, imports the candidate's target type into the verified solution environment, checks `is_def_eq(candidate_ty, target_ty)` across a fresh `TypeChecker`, verifies `DeclKind::Theorem` and `Safety::Safe`, and checks that the transitive axiom bitmask is a subset of `permitted_axioms` (`sorryAx` and `UNSAFE_OR_PARTIAL_BIT` are unconditionally rejected).
   - `audit_strict_olean_equivalence` decodes upstream Lean 4 `.olean` binaries directly and certifies `typeDefEq` and `valueDefEq` for every target and withheld declaration.
