# Engine Architecture

`leanker` separates its formal verification engine into a `#![forbid(unsafe_code)]` **Soundness TCB** (`nat.rs`, `level.rs`, `expr.rs`, `env.rs`, `induct.rs`, `tc.rs`) and a modular **Certifying Toolchain** (`import.rs`, `olean.rs`, `lang/`, `solve/`, `io/`).

## 1. Compact De Bruijn Syntax Arena and Dual-Tier NbE Value Bank

- **16-Byte Alpha-Invariant `ExprEntry` + 63-Bit Free-`BVar` Mask (`expr.rs`)**: Every admitted CIC syntax node (`BVar`, `FVar`, `Sort`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Lit`, `Proj`) occupies 16 bytes in `ExprArena` (`stria` SIMD intern tables) paired with an 8-byte exact free-`BVar` bitmask (`bvar_mask63`) and precomputed `loose_bvar_range`, `has_fvar`, and `has_level_param` summary bits. Binder names are erased from `Lam`/`Pi`/`Let` hash-consing keys so alpha-equivalent sub-DAGs share one `u32` `ExprId`.
- **Dual-Tier Normalization-by-Evaluation (`ValueBank` with `OPEN_BIT`, `expr.rs` & `env.rs`)**: Closed values (`Tier 0`) persist across declarations within a worker session, while open/binder-scoped values (`Tier 1`, tagged by bit 30 `OPEN_BIT`) recycle in `O(1)` when the `4 MiB` per-scope open watermark triggers without invalidating closed values or closed conversion verdicts.
- **Single-Table `Environment` and `EnvMark` Rollback (`env.rs`, `driver.rs`)**: `NameArena`, `ConstantInfo`, and `DeclSigMeta` use flat `stria` tables. Once a foundation library is verified and sealed (`seal_shared`), interactive `lk.check` / `lk.verify` sessions roll back delta constants and names via `env.rollback(&base_mark)` in microseconds.

## 2. Unified Batched Verification and Zero-Distortion Kirchhoff Telemetry (`import.rs`, `perf.rs`)

- **Single Batched Execution Loop**: Single-threaded (`-j1`), multi-worker (`-jN`), and profiled (`--profile`) runs execute one identical batched verification loop (`worker.with_tc` for bodies/axioms and an isolated `ind_worker` session for inductive blocks so temporary local constants never trigger global `verdicts` clears).
- **Kirchhoff Flow-Conserved NbE Gates (`--features tc-stats`)**: Compile-time boundary counters partition every `eval_raw`, `infer_raw`, `check_term`, and `env_projects` transition into mutually exclusive, exhaustive buckets verified by `TcCounters::assert_conservation()` (`0` residual), surfacing derived diagnostic ratios (`ptr_eq` 1-cycle hit rate, `OpenAppSlot` environment-mismatch thrash, neutral hash-consing hit rate, and spine copy amplification) with zero overhead in default release builds.

## 3. Certifying Python Frontend, Algebraic Solvers, and Resugarer (`lang/`, `solve/`, `io/`)

- **Domain-Agnostic Python 3.12+ Frontend (`lang/`)**: Lowers restricted `lk.Struct` records, closed `type U = A | B` unions + `match/case`, `@lk.prop` propositions, `@lk.theorem(implements=...)`, lexical `with lk.using(dict):` dictionary scopes, and `DeclSigMeta`-backed implicit/instance synthesis into explicit CIC terms over `ScopedTcSession`.
- **Certifying Solvers (`solve/`)**: `prove_refl`, `prove_simp`, `prove_ring`, and `prove_linarith` emit explicit CIC proof terms (`ExprId`) verified end-to-end by the kernel `TypeChecker`.
- **Direct-on-`ExprArena` Resugarer (`io/resugar.rs`)**: Performs single-pass DAG CSE and structural resugaring directly over `ExprArena` + `DeclSigMeta` and emits `# pyright: strict`-compatible `.pyi` stubs.
