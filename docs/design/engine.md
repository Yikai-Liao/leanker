# Engine Architecture

`leanker` separates its formal verification engine into a frozen **Layer 0 Soundness TCB** (`~10k` Production SLOC, `#![forbid(unsafe_code)]`, zero `crates.io` dependencies) and a modular **Layer 1 Certifying Toolchain**.

## 1. Layer 0 + `dct8::gc`: 16-Byte Kernel Banks, Single-Table `EnvMark`, and `Send + !Sync` Tracing GC

- **16-Byte Alpha-Invariant `ExprEntry` (`expr.rs`)**: Every admitted CIC node (`BVar`, `FVar`, `Sort`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Lit`, `Proj`, `Subst`) occupies 16 bytes in `ExprArena` (`dct8::TypedBank` + `stria` 64B SIMD intern tables) with precomputed `loose_bvar_range`, `has_fvar`, and `has_param` summary bits. Binder names are intentionally erased from `Lam`/`Pi`/`Let` hash-consing keys so alpha-equivalent expressions share one `u32` `ExprId` (`O(1)` equality and zero-relocation `.leanker` frames).
- **Single-Table `NameArena`, `Environment`, and `EnvMark` Rollback (`env.rs`, `driver.rs`)**: `NameArena`, `ConstantInfo`, and `DeclSigMeta` remain flat single-table `stria` structures with zero `Arc` base-layer dual-map overhead. Once a foundation library is verified, `env.checkpoint() -> EnvMark` captures a single-owner watermark; interactive `lk.check` / `lk.verify` sessions mutate the resident `VerifierSession` in place and roll back delta constants, signatures, and interned names via tombstone-free `stria::InternTable::remove_id` + `env.rollback(&base_mark)` in microseconds.
- **`dct8::Heap` (`Send + !Sync` Generational Tracing GC)**: Layer 1 compiler scopes (`lang/`) and certifying algebraic solvers (`solve/ring.rs` recursive Horner DAGs `Gc<'s, HPoly>` / 8B generational `Edge<HPoly>` with 512B Card-Table write barriers) allocate transient graph structures inside `dct8::Heap` (`heap.scope(|s| ...)` + `heap.collect_minor()`), keeping `leanker` 100% `#![forbid(unsafe_code)]` while eliminating `Box<HPoly>` deep-tree cloning.

## 2. `ScopedTcSession`: Persistent Open-Term Typechecking (`tc.rs`)

Instead of wrapping open subexpressions in $D$ transient `mk_lam` nodes and creating/dropping a fresh `TypeChecker` per operator (`O(N * D)` work with 100% cache loss), `ScopedTcSession<'env>` holds a single long-lived `TypeChecker<'env>` across an entire declaration or certifying tactic run:

- Pushing a binder allocates a fresh monotonic scoped `FVarId` (`SCOPED_FVAR_BIT | next_id`) in `tc.fvar_types` and opens `BVar(0)` in $O(1)$.
- Popping a binder removes the `FVarId` from the active stack without clearing any of `TypeChecker`'s 21 WHNF, type-inference, or equivalence hash tables (`closed_whnf` and `closed_infer` apply exclusively to `!has_fvar` terms, and monotonic `FVarId`s prevent stale collisions).

## 3. Layer 1: Orthogonal 21-Primitive Python Frontend, Certifying Solvers, and Single-Pass Resugarer

- **Domain-Agnostic Python 3.12+ Frontend (`lang/`)**: Compiles restricted `lk.Struct` records, closed `type U = A | B` unions + `match/case` (`@Ind.rec`), `@lk.prop` closed `Pi` propositions, `@lk.theorem(implements=...)`, `lk.param`/`lk.requires` sequential telescopes, lexical `with lk.using(dict):` dictionary activation, generalized `<HeadTy>.<attr>` dot dispatch, bidirectional numeric literal coercion, and `DeclSigMeta`-backed 1-step implicit/instance synthesis.
- **Certifying Algebraic & Linear Solvers (`solve/`)**: `prove_refl`, `prove_simp` (`HashMap` node index + DAG-memoized AST cost + worklist congruence closure), `prove_ring` (`AlgebraicCtx` over `ScopedTcSession` + $\Theta(M \log M)$ balanced merge-tree normalization over abstract `[CommRing R]` and concrete rings), and `prove_linarith` (min-product Fourier-Motzkin pivot + Chernikov minimal-support pruning + integer Farkas certificate reconstruction). Every tactic emits an explicit CIC `ExprId` verified by `TypeChecker`.
- **Direct-on-`ExprArena` Resugarer & `.pyi` Stubgen (`io/resugar.rs`)**: Single-pass depth-indexed DAG CSE and structural resugaring directly over `ExprArena` + `DeclSigMeta` (zero secondary IR copy), folding verbose Lean 4 proof terms and emitting `# pyright: strict`-compatible `.pyi` declaration stubs.
