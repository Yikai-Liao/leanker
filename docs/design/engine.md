# Engine Architecture

`leanker` separates its `#![forbid(unsafe_code)]` verification engine from the untrusted certifying toolchain. [`policy.toml`](../../policy.toml) records `phase = "refactor"`. The four-stratum architecture and Paradigm P3 remain migration targets. Directory placement alone does not establish purity or completion of the production SLOC targets.

## Current module ownership

The root monoliths `import.rs`, `olean.rs`, `env.rs`, and `tc.rs` have been deleted. Their implementations now live in the following directories. Public `lib.rs` exports retain the supported kernel interfaces.

| Stratum | Current responsibilities | Migration state |
|---|---|---|
| S0 `syntax/` | Names, universe levels, natural literals, declaration metadata, environment storage and well-formedness | `theory.rs` and its storage/planning helpers retain stateful compatibility code. Root `expr.rs` still owns expression representation. |
| S1 `nbe/` | Values, memoization, evaluation, application, reduction and recursors | Operational modules retain `TypeChecker` state coupling. |
| S2 `check/` | Admission, typing, conversion, contexts, checker state and value operations | Stateful compatibility modules remain during migration. Root `induct.rs` retains inductive checking. |
| S3 `io/` | Modular `import/` and `olean/` readers, prelude construction, claim handling, lifting and equivalence auditing | Readers and producers must pass checked kernel admission. |
| S3 `polyglot/` | Restricted source extraction, PrimIR validation, artifact hashes and VC verification | Extractor/compiler correspondence and machine arithmetic correctness remain outside the kernel guarantee. |
| S3 peers | `solve/`, `lang/`, plus driver and telemetry | Untrusted term producers and adapters. |

## Paradigm P3 migration

The target uses value handles, passive lifetime-free stores, and module free functions over explicit disjoint borrows. Soundness TCB targets are at most 5,400 production SLOC, split across syntax (1,800), reduction (1,700), and checking (1,900). The counting authority and file budgets belong to `policy.toml`.

The b8 and b9 boundaries currently cover selected foundational modules within syntax/, nbe/, and check/. `[code.legacy].globs` explicitly inventories the remaining stateful compatibility modules observed to violate these rules during the refactor phase. The S0..S2 migration owns this inventory. Each entry exits when its implementation satisfies b8/b9 and passes boundary checks and existing regression tests. Frontend firewalls, safe checked admission, file budgets, and the independent out-of-line test rule continue to apply throughout migration. Merged Foundry lifecycle governance supports this refactor-phase schema. S3 has per-file caps and explicit legacy ratchets, with no enforced aggregate ceiling. Production accounting excludes Python tests, proof suites, Rust examples, and out-of-line Rust unit tests. Production code outside the core strata remains visible as uncounted production LOC. No open/ subsystem currently exists.

## Checked claims and polyglot verification

`add_decl_checked` validates reference signatures. `add_theorem_checked` validates candidate propositions and proof terms. `ClaimSet` checks required theorem kinds, proposition equivalence, safe declarations, universe parameters, pinned definitions, and reference axiom membership through one shared environment verification implementation.

The core prelude proves natural order laws by induction and equality transport, with no axioms. Symbolic upper bounds stay in order form rather than unfolding to Boolean equalities in the solver. For a matching upper-bound premise, the solver can lift it through addition, decide the closed endpoints and compose the proofs by transitivity. It declines expensive open subtraction instead of using the reduction fuel as a search budget. PrimIR width goals select `omega` directly to avoid speculative simplification against unrelated hypotheses.

On the polyglot `prove` path, each VC batch starts from independent candidate and reference copies of the checked core prelude. The reference goals are checked axiom signatures under artifact-bound names. The candidate admits proofs under those same names. Syntax tables share IDs, while reference declarations are built separately. `kernel_admitted` becomes true only after checked theorem admission and the shared `ClaimSet` verification both succeed. Standalone receipts always set `guard_elision_authorized` to false. Supplied PrimIR uses `correspondence_tier == "caller_supplied_primir_unauthenticated"`, while source-only receipts use `surface_source_unverified`. Receipts bind `source_sha256`, `ir_sha256`, and `vc_sha256`. Instance and concolic modes cannot authorize it.

Rust and C++ surface extraction uses a fail-closed lexer, recursive-descent AST parser, and typed lowering. The grammar accepts one function, immutable locals, terminal returns, and complete value-returning `if/else` branches. Contracts use the same expression parser. Accepted native types are Rust `u8/u16/u32/u64`, C++ `uint8_t/uint16_t/uint32_t/uint64_t`, and `bool`. Unsigned operands are checked, and unsigned addition and multiplication generate overflow obligations. Signed fixed-width and platform integer types fail closed, including parameters used only in comparisons or identity returns. Mutable state, shadowing, loops, calls, casts, pointers, references, unknown comments, malformed attributes, and trailing items are rejected. These surface checks remain outside the source/compiler correspondence guarantee.

Caller-supplied PrimIR is unauthenticated. Its receipt tier is `caller_supplied_primir_unauthenticated`, and guard elision is always unauthorized. PrimIR structure validation does not establish compiler provenance or source correspondence. Every explicit `guard_pred` must match a normalized source obligation or an unsigned SSA addition/multiplication overflow obligation. Every source obligation must be covered by one of those predicates or overflow obligations. Normalization preserves parentheses separating operands and strips only complete enclosing pairs. Compiler-lowering overflow obligations are added to the guards for kernel proof without requiring Python `int` source to predeclare them. A guard-terminated SSA stream is rejected, and the final SSA value must satisfy a proof obligation equating it to the extracted source return. See the [single-source verification contract](polyglot-single-source-verification.md) for the restricted correspondence checks and remaining trust assumptions.

## Memory and telemetry

Closed theory uses hash-consed tables with prefix-watermark rollback for interactive sessions. Worker evaluation separates closed and binder-dependent values, while tactic scratch tables are cleared after producing kernel proof terms. These mechanisms remain covered by the existing ownership and regression tests during module migration.

Single-worker, multi-worker, and profiled verification share the batched execution path. With `tc-stats`, write-only counters account for evaluation and checking transitions through `TcCounters::assert_conservation()`. Profiling must preserve production execution semantics.

## Native typed CFG boundary

The optional C-ABI verifier consumes v16-primir-cfg-v1 without linking Rust into the C++ build. Its typed request, canonical digest, control-flow validation, dominance analysis, scalar lowering, and checked proof admission are separate S3 modules. Only internal guards proved from unclobbered dominating guards can appear in the authorization set. Entry guards remain executable. The native compiler must match the receipt to its build and artifact. A self-supplied hash establishes content binding only. See the native contract in [single-source verification](polyglot-single-source-verification.md).
