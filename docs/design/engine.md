# Engine Architecture

`leanker` separates its `#![forbid(unsafe_code)]` formal verification engine into a **Soundness TCB** (`<= 5,400` target Production SLOC) and an untrusted **Certifying Toolchain**, governed mechanically by [`policy.toml`](../../policy.toml) under **Paradigm P3 (Algebraic Data-Oriented Functional Core)**.

## 1. Stratified Narrow-Waist Architecture and Paradigm P3

Every newly extracted module conforms to the 4-stratum DAG (`S0 -> S1 -> S2 -> S3`), while remaining flat root modules (`env.rs`, `induct.rs`, `tc.rs`, `import.rs`, `olean.rs`) sit under strictly decreasing `legacy-quarantine-*` SLOC ratchets in `policy.toml` until emptied and deleted:

1. **`S0 syntax/` (`mod, nat, level, name, expr, theory`; TCB `<= 1,800` SLOC, `<= 550` SLOC/file)**:
   - Pure 10-tag `'static`, `Arc`-free closed De Bruijn `ExprBank` (`syntax/expr.rs`, valid `ExprId <= 0x7FFF_FFFF` with `16`-byte alpha-invariant `ExprEntry`, `8`-byte `bvar_mask63`, `loose_bvar_range`, and `O(|delta|)` `rewind_exprs`), private-representation TLS-free `NatLit` BigNat algebra (`syntax/nat.rs`), contiguous UTF-8 slab hierarchical `NameBank` (`syntax/name.rs` with iterative `O(depth)` `format_name` and tombstone-free `rewind_names`), `Arc`-free `LevelBank` + disjoint worker `LevelScratch` universe algebra (`syntax/level.rs`), and append-only `Theory`.
   - Entry-validated `WfExpr` (`mint_wf_expr`) and sealed `VerifiedDecl` (`seal_verified`, callable only by `check/checker.rs`).
2. **`S1 nbe/` (`mod, val, stack, memo, whnf, dtree`; TCB `<= 1,700` SLOC, `<= 550` SLOC/file)**:
   - Policy-free operational reduction VM over read-only `&Theory` and worker-local `NbeState` (zero CIC typing judgments, zero upward `perf` imports).
   - Unboxed `ValId` sentinels + birth-time private `OPEN_BIT` (`bit 30`) `[ValTier; 2]` `ValBank` (`nbe/val.rs`, sole `OPEN_BIT` authority), `FrameId` environment trees/slices and `MAX_EXPR_ID`-guarded `template_size` (`nbe/stack.rs`), `LevelSubTable` + `MonoConstSlot` / `OpenAppSlot` NbE memoization (`nbe/memo.rs`), and 6-condition `verify_dtree` bytecode validator.
3. **`S2 check/` (`mod, conv, infer, induct, recursor, checker`; TCB `<= 1,900` SLOC, `<= 550` SLOC/file)**:
   - Defines **zero** mutable state structs of its own. Pure CIC judgments ordered acyclically (`conv <- infer <- {induct, recursor} <- checker`), with tentative inductive blocks isolated in `Tier 1` (`OPEN_BIT = 1`) and purged on rollback.
4. **`S3` Peer Subsystems (`<= 6,000` SLOC total, `<= 750` SLOC/file)**:
   - `io/` (NDJSON, `.olean`, packed `.leanker`, causal-cone DAG scheduler, `dtree` compiler, and `equiv.rs` external differential auditor; `io -> {S0..S2}`), `open/` (thread-local MSB-tagged `OpenExprBank` + commit-time `zonk` lowering; `open -> {S0..S2}`), `solve/` (certifying `simp`, `ring`, `linarith` tactics over `u32` scratch arenas; `solve -> {S0..S2, open}`), and `lang/` (Python 3.12+ frontend and surface resugar/lifter; `lang -> {S0..S2, open, solve}`).

### Paradigm P3 Grammar (Values + Passive Lifetime-Free Stores + Module Free Functions)

- **Values (`Copy` `u32` handles and `*View<'a>` enums)**: Expose only `const fn` / by-value bit projections (`val.is_open()`, `ValId::const0(decl)`).
- **Passive Stores (`Theory`, `NbeState`, `OpenCtx`)**: Carry **zero** lifetime parameters (`struct Foo<'a>` engine/cursor wrappers are banned) and hold no nested store references.
- **Stateless Module Free Functions**: Every multi-table lookup, reduction, universe decision, and CIC judgment is a module-scoped free function `stratum::verb(theory: &Theory, st: &mut NbeState, ...)` over explicit disjoint borrows.

## 2. Deterministic Zero-GC Memory Lifetimes

`leanker` uses **zero** tracing GC or `mmap` virtual cages (`0` `unsafe` lines across the workspace):

- **Permanent Closed Theory (`S0`)**: Immutable hash-consed `stria` tables with prefix-watermark rollback (`EnvMark` / `TheoryMark`) for interactive sessions.
- **Dual-Tier Worker NbE Arena (`S1`)**: Closed evaluations (`Tier 0`, `OPEN_BIT == 0`) satisfy Closed Subject Reduction (`0` `Tier 0 -> Tier 1` edges) and persist up to a `32 MiB` per-worker epoch cap; binder-dependent values (`Tier 1`, `OPEN_BIT == 1`) never escape declaration verification and truncate in `O(1)` at declaration boundaries once exceeding `4 MiB`.
- **MSB-Isolated Worker Open-Expression Overlay (`OpenExprScratch` + `TcExprs`)**: Scoped `TAG_FVAR` and binder-opened terms reside exclusively in worker-local `OpenExprScratch` (`OPEN_EXPR_BIT = 0x8000_0000`, backed by an embedded `ExprBank`) and can enter permanent `ExprBank` only through `commit_closed` zonk lowering (which traps on any unabstracted `TAG_FVAR`).
- **Tactic Scratch Arenas (`S3`)**: Algebraic solvers (`ring`, `linarith`, `simp`) run on flat `u32`-indexed `Vec` tables cleared in `O(1)` after emitting a closed kernel proof term.

## 3. Distortion-Free Batched Verification and Kirchhoff Telemetry (`--profile`, `--features tc-stats`)

- **Identical Batched Execution Path**: Single-threaded (`-j1`), multi-worker (`-jN`), and profiled (`--profile`) verification share one batched execution loop (`ind_worker` isolates tentative inductive blocks from main worker caches), eliminating Heisenberg profiling distortion.
- **Conserved NbE Flow Accounting (`--features tc-stats`)**: Passive write-only `u64` counters partition every `eval`, `infer`, `check_term`, and `env_projects` transition into mutually exclusive, exhaustive buckets verified by `TcCounters::assert_conservation()` (`residual == 0`), with zero overhead in default release builds.
