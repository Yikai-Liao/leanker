# Roadmap

This roadmap owns unfinished work and acceptance gates. See the [Rust surface and LkIR design](docs/design/rust-surface-and-lkir.md) for architecture, the [getting-started guide](docs/guide/getting-started.md) for current use, and [`policy.toml`](policy.toml) for active mechanical rules.

## North Star: Rattle for Stock Rust

Write contracts in stable Rust, Edition 2024, using `use leanker as lk;`. Keep the facade dependency-free and `no_std`, with zero release tax in uninstrumented builds. Opt-in `runtime-contracts` checks executions synchronously with fail-fast `assert!` semantics. A minimal, zero-unsafe Lean 4 CIC kernel checks proofs; `LkIR` is the narrow waist from source frontends to CIC, with standard `.olean` artifacts in both directions.

**Self-bootstrap first, then verify external libraries.** Prove our own core Rust code before asking sibling libraries to trust it. Require independent three-engine replay even for self-verification, so leanker is never the sole judge of proofs about its own code.

## Permanent hard CI gates

These gates are mandatory in every cycle. See `policy.toml` for the checks already enforced; the items below also specify what those gates must cover as the project hardens.

- **G1 — Seal live TCB soundness doors.** Implement real `VerifiedDecl` and `WfExpr` tokens, restrict `Environment::insert` to S2, and seal `DeferredInductive` and the mutable `Environment` flags `nat_verified`, `bool_verified`, and `quot_initialized`. Audit `stria` as a TCB dependency: require `#![forbid(unsafe_code)]`, a pinned revision, and visible SLOC accounting. Keep regressions for rejected soundness violations in checked-admission and conformance suites.
- **G2 — Enforce anti-bloat governance.** Use `foundry@7b22cd1` to enforce `enforce_max_loc = true`, legacy monotonicity via `--base`, `workflow_sha = true`, and `anti_specialization`. Establish two tiers of per-module budgets in protected `governance/budgets.toml`: `core_tcb`, re-baselined above measured P3-pure floors, and `s3_subsystems`. Auto-sum the totals from config; never set budgets in source comments. Retire the old 5,400-SLOC paper target. Close escape routes through `build.rs`, C/C++, `*-sys` crates, and scripts.
- **Budget grants are not soundness waivers.** Raise module budgets only through the two-stage council in [`AGENTS.md`](AGENTS.md#governance--buy-before-build), with Stage 1 recorded in `governance/grants/` and Stage 2 audited before merge. No grant waives an S0–S2 soundness rule.
- **P0 circuit breaker — Re-examine and adjust OKRs on consecutive distinct P0s.** If distinct P0 defects (soundness, admission/replay integrity, or security escapes) keep surfacing consecutively mid-cycle, pause feature KRs, run root-cause triage, and explicitly re-examine and adjust the active cycle OKRs before resuming.

## Cycle 1 — Standard artifacts and self-bootstrap

### C1-O1 · M2: Bidirectional `.olean` interop and live replay

1. **KR1.1 — Pin Lean and verify deterministic export.** Use one Lean 4 toolchain version across conformance, tests, and CI. Extend the landed binary `.olean` emitter (`lk export-olean`) with CI-verified byte-identical output across `jobs=1` and `jobs=N`.
2. **KR1.2 — Load the standard prelude.** Decouple `lkir/prelude.rs` from custom `Nat.rec` `struct_eq` checks. Build LkIR on precompiled Lean `Init`, `Std.BitVec`, and Mathlib `.olean` slices using pure-Rust cone loading. No `.lean` parsing or Lean compiler invocation on hot paths. Exercise both computable and symbolic bindings.
3. **KR1.3 — Bind the exported proof.** Retain checked proof terms through export. Compute artifact-level `claim_digest` and `iface_digest` from exported CIC declarations and `file_digest` from the exported bytes, not from the input AST. Reopen the archive and check declaration and digest parity.
4. **KR1.4 — Replay in live CI.** Require acceptance of the same `.olean` from leanker, built-in `lake env leanchecker`, and native-`.olean` `lean4lean`. Cross-check `lean4export -> nanoda_bin` via `ClaimSet` for NDJSON. Pass all four [anti-gaming negative controls](docs/design/rust-surface-and-lkir.md#claim-and-coverage-evidence).

### C1-O2 · M3-Core: Rust MIR to LkIR v1.1 and the first self-bootstrap

1. **KR2.1 — Account for every selected MIR site.** Isolate `cargo-lk` on a pinned nightly using `rustc_public` (Stable MIR); consumers stay on stable Rust Edition 2024 with zero release tax. Enumerate the full MIR CFG independently for `GapReceipt` at `(DefId, BB, StmtIdx)` granularity. Reject operation-substitution mutants.
2. **KR2.2 — Extend LkIR v1.1 in S3.** Add signed and checked `BitVec(w)` operations, finite algebraic `Enum`/`Option`/`Result` types and `Match`, and certifying discharge for symbolic `BitVec` using `cases` and lemmas imported from precompiled `Init` and `Std.BitVec` `.olean` files. Replace payload-less `LkReject` with structured JSON `LkDiagnostic` errors. Add no S0–S2 intrinsics.
3. **KR2.3 — Self-bootstrap Batch 1: verify real kernel Rust.** Verify the six bit-packing primitives in `rust/leanker/src/nbe/val.rs` (`is_open`, `open_tag`, `tier_index`, `pack_u64`, `pack_sym`, `pack_open`), the scalar guard `can_memo`, and a packing roundtrip theorem. Run `cargo-lk -> LkIR -> CIC -> .olean -> 3-engine replay`, all four negative controls, differential correspondence tests comparing compiled Rust with CIC `whnf`, and matched release builds to establish release neutrality.
4. **KR2.4 — Deepen self-bootstrap.** Extend LkIR to begin verifying canonicalization and arithmetic in `syntax/nat.rs`, substitution in `syntax/expr_subst.rs`, and capability logic in `lkir/cap.rs`.

## Cycle 2 — External proving grounds, semantic cache, and P3 retirement

### C2-O1 · First external proving grounds: `tessera-order` and `v16`

- **`tessera-order`:** prove signed `RadixKey::{encode,decode}` form a bijection and preserve signed order when keys are compared as unsigned.
- **`v16` Batch 1 — Landed zero-`f64` JIT core:** verify `py_divmod_i64` in `v16-ir/src/algebra.rs`; `flip_pred` and `CmpPred::eval_i64` in `v16-codegen/src/ra.rs`; and i64 algebraic peephole folds and `PrimOp::is_pure_for_operands` in `v16-ir/src/opt.rs`.
- **`v16` Batch 2 — LkIR v1.2:** add typed exits (`Normal`, `Deopt`, `Trap`), value-carrying linear `Cap`, and bounded `LkTy::Seq`. Verify SSA and dominance bounds in `v16-ir/src/verify.rs`, half-open `[start_pc, end_pc)` non-overlap in `v16-codepool/src/sym_table.rs`, and deopt frame-state and refcount conservation.
- **Next:** verify `stria`, `flexser`, `amphion`, and `sutura`. Add thin M4 frontends for C/C++20, Python, and TypeScript behind the same LkIR boundary. For each frontend, replay a real program's proof and reject an unsupported operation without extending the kernel.

### C2-O2 · Cross-process semantic-cone cache

Record per-declaration semantic delta-unfolding cones in `check/delta.rs` with reducibility and policy identities. Demonstrate sound reuse on an unchanged run in a new process and dependency-sensitive invalidation after a change.

### C2-O3 · Staged P3 legacy retirement and ratchet

Retire the 26 `[code.legacy]` files in two stages: the nine S0 and S1 files, then the 17 S2 files. Each file must meet the [P3 migration rules](docs/design/engine.md#paradigm-p3-migration) and pass the boundary and regression suites under the re-baselined TCB caps. Only then advance `policy.toml` to `phase = "ratchet"`.

## Non-goals

- No async or shadow runtime verification framework in leanker or `leanker-macros`.
- No `f64` modeling in Cycle 1.
- No compression or TCB outsourcing to meet the retired 5,400-SLOC target.
