# Engine Architecture

`leanker` separates its `#![forbid(unsafe_code)]` verification engine from the untrusted certifying toolchain. [`policy.toml`](../../policy.toml) records `phase = "refactor"`. The four-stratum architecture and Paradigm P3 remain migration targets. Directory placement alone does not establish purity or completion of the production SLOC targets.

## Current module ownership

All six flat root monoliths (`import.rs`, `olean.rs`, `env.rs`, `tc.rs`, `expr.rs`, and `induct.rs`) have been deleted. Their implementations now live in the following directories. `compat.rs` re-exports the supported kernel interfaces at their original paths when `engine` is enabled.

| Stratum | Current responsibilities | Migration state |
|---|---|---|
| S0 `syntax/` | Names, universe levels, natural literals, hash-consed expression DAG (`ExprBank`), declaration metadata, environment storage and well-formedness | `theory_wf.rs`, `expr_build.rs`, and `expr_subst.rs` are `b8`/`b9` pure; `expr.rs` (`Arc` fork base) and `theory.rs`, `theory_plans.rs`, and `theory_storage.rs` (checker cache) remain in `[code.legacy]` while expressions stay upward-blind (`b1b`). |
| S1 `nbe/` | Dual-tier NbE values (`ValBank`/`Val`/`Clo` in `val.rs`), memoization, evaluation, application, reduction and recursors | `val.rs` and `memo.rs` are `b8`/`b9` pure; operational reduction modules retain `TypeChecker` state coupling. |
| S2 `check/` | Admission (including quotient primitives), inductive/nested-inductive/recursor verification (`induct.rs`, `induct_nested.rs`, `recursor.rs`), typing, conversion, contexts, checker state and value operations | `neutral.rs`, `state_cache.rs`, `state_reset.rs`, `value_env.rs`, and `values.rs` are `b8`/`b9` pure; remaining stateful compatibility modules stay in `[code.legacy]`. |
| S3 `io/` | NDJSON and `.olean` import, checked module export and prelude construction | Readers and producers must pass checked kernel admission; `ClaimSet` audits candidate exports against pinned references. |
| S3 `lkir/` | Host-neutral models, capability and coverage checks, CIC elaboration, proof replay, and model digests | Untrusted producer. Only checked declarations enter the environment. |
| S3 peers | `solve/`, the language-neutral driver, and telemetry | Untrusted term producers and adapters. |
| Rust facade | `surface.rs` and the dependency-free `leanker-macros` crate | Runtime Rust checks only; no authority to admit CIC declarations. |

## Paradigm P3 migration

The target uses value handles, passive lifetime-free stores, and module free functions over explicit disjoint borrows. The earlier 5,400-SLOC paper target is retired; the counting authority and active file budgets belong to `policy.toml`, with two-tier per-module budgets (`core_tcb` and `s3_subsystems`) planned in [the roadmap](../../ROADMAP.md#permanent-hard-ci-gates).

The b8 and b9 boundaries currently cover selected foundational modules within syntax/, nbe/, and check/. `[code.legacy].globs` explicitly inventories the remaining stateful compatibility modules observed to violate these rules during the refactor phase. The S0..S2 migration owns this inventory. Each entry exits when its implementation satisfies b8/b9 and passes boundary checks and existing regression tests. Frontend firewalls, safe checked admission, file budgets, and the independent out-of-line test rule continue to apply throughout migration. Merged Foundry lifecycle governance supports this refactor-phase schema. S3 has per-file caps and explicit legacy ratchets, with no enforced aggregate ceiling. Production accounting excludes proof fixtures, Rust examples, and out-of-line Rust tests. Production code outside the core strata remains visible as uncounted production LOC. No open/ subsystem currently exists.

## Checked claims and Rust contracts

`add_decl_checked` validates signatures and definitions. `add_theorem_checked` validates propositions and their proof terms. See [checked claims](checked-claims.md) for the independent reference and candidate policy. The default `engine` feature includes the readers and tactics; without it the facade exposes only the `no_std`-capable contract surface.

The core prelude proves natural order laws by induction and equality transport, with no axioms. Symbolic upper bounds stay in order form: the solver can lift a bound through addition, decide closed endpoints, and compose kernel proof terms. It declines expensive open subtraction instead of using reduction fuel as a search budget.

`CheckedModule` owns the post-base declaration boundary and checked bodies for binary export. Artifact export consumes the existing readers' verified body tasks, without changing the zero-retention checking path. The writer owns compacted-region layout and caches, and does not participate in admission or reduction.

## LkIR transactions

With `engine`, `lkir::verify_lkir_module` starts from the core prelude. The custom-base path consumes an already checked environment. Both validate base policy and structural receipts before issuing any claim. `prelude.rs` checks computational helpers and supplies proofs of additive laws by induction. `lower.rs` interns inferred product types separately from CIC syntax, so repeated pairs share children without losing word widths. `obligation.rs` gives each goal its own parameters, hypotheses and result context.

`verify.rs` seals the reference expression arena before the candidate forks its syntax. The candidate retains only base declarations, not reference axioms, worker caches or rollback marks. It rebuilds definitions and seals goal syntax before proof search. Worker resets may discard scratch terms but never the reference prefix. Checked theorem admission and [claim auditing](checked-claims.md#lkir-models) precede publication of the report.

## Memory and telemetry

Closed theory uses hash-consed tables with prefix-watermark rollback for interactive sessions. Worker evaluation separates closed and binder-dependent values, while tactic scratch tables are cleared after producing kernel proof terms. These mechanisms remain covered by the existing ownership and regression tests during module migration.

Single-worker, multi-worker, and profiled verification share the batched execution path. With `tc-stats`, write-only counters account for evaluation and checking transitions through `TcCounters::assert_conservation()`. Profiling must preserve production execution semantics.
