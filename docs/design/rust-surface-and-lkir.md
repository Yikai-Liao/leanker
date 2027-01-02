# Rust surface and LkIR

## First-principles pursuit

**Rattle for Stock Rust**: make ordinary Rust a first-class, formally verifiable language using tools and code that developers and coding agents already know. Back it with a minimal Lean 4 Calculus of Inductive Constructions (CIC) kernel in Rust under `#![forbid(unsafe_code)]`. Checking a proof is the kernel's job. Connecting it to a real program is the frontend's job and needs separate evidence.

Self-bootstrap first: verify leanker’s own core Rust primitives and independently replay the proofs with all three engines below. Then verify `tessera-order` and `v16` as the first external proving grounds, with `v16` proceeding in two stages, followed by `stria`, `flexser`, `amphion`, and `sutura`. Keep external verification dependencies one-way: each harness depends on leanker and the library under test, never the reverse. The kernel has no domain-specific intrinsics; library models and laws are ordinary checked terms.

- **Short term:** harden artifact checking and establish a standard artifact path and a shared verification representation.
- **Mid term:** close the loop from a selected Rust build to independently replayed proofs of real library code, with verified interfaces that can be reused across runs.
- **Long term:** make checked contracts routine in ordinary Rust development and reuse the same proof boundary for other languages.

## Five axioms

1. **Stock Rust, no production tax.** Write stable Rust, Edition 2024, with no custom compiler syntax or full-module wrapper macros. Stock Cargo, rustfmt, Clippy, and rust-analyzer remain usable. The `no_std` facade has no third-party dependencies. Uninstrumented release builds pay no runtime cost for contracts or proofs. The opt-in `runtime-contracts` feature is synchronous only: a failed check panics at the check site, like `assert!`. Neither leanker nor `leanker-macros` embeds an async or shadow runtime monitoring framework. Verified functions default to total correctness: under the precondition, prove termination, the contract, and freedom from panic, unintended overflow, and undefined behavior. `#[lk::partial]` waives the termination obligation only.
2. **One orthogonal facade.** Consumers write `use leanker as lk;` and use one primitive for each contract role. Keep production code in `src`, nontrivial predicates in `specs`, and proofs in `proofs`. Function headers use one-line clauses: `#[lk::requires(...)]` for entry conditions, `#[lk::ensures(...)]` for results and post-state conditions with explicit pre-state `old(...)` snapshots, and `#[lk::refines(...)]` for reference models. Computable predicates can run in tests; symbolic predicates do not pretend to execute.
3. **Proof search cannot set its own acceptance criteria.** Use forward, structured proofs with no mutable tactic goal state. Reject dead steps: every supplied proof step must contribute to a required conclusion. Pin the claims independently of the proof search, bind each checked artifact exactly, and require a coverage receipt. See [claim and coverage evidence](#claim-and-coverage-evidence).
4. **Standard Lean artifacts in both directions.** Import Mathlib `.olean` declarations into strongly typed bindings for definitions, theorems, and typeclass instances. Computable algebra can execute in Rust tests beside non-computable `Real` and `Matrix<Real, ...>` specifications that remain symbolic, without a float approximation. Export each verified type, function model, specification, and theorem deterministically to its corresponding standard Lean 4 CIC declaration under a canonical name. No custom kernel extensions or substitute archive format. Require independent replay of the same `.olean` artifact by leanker, Lean 4’s built-in `lake env leanchecker`, and native-`.olean` `lean4lean`. Where NDJSON is used, cross-check the `lean4export` to `nanoda_bin` path via `ClaimSet`.
5. **One verification narrow waist.** LkIR is a typed, language-agnostic intermediate representation between host frontends and standard CIC. It carries functional models, explicit effects, and obligation sites, not compiler internals. Rust MIR is the first-class input; C/C++20, Python, and TypeScript may follow as thin frontends. Frontends, solvers, and archive adapters have no authority to admit declarations to the S0-S2 trusted computing base (TCB).

## Three pillars of mathematical modeling

### Validity

Keep proof validity in the minimal, zero-unsafe CIC kernel. At the S1/S2 seam, S1 performs partial reduction and leaves residual terms when it cannot decide a result by reduction. S2 discharges the remaining typing and conversion checks; an unresolved check is not evidence of equality. Solvers produce terms for checked admission, not assertions the kernel must trust. See the [engine reference](engine.md) for current boundaries and [semantics](../../conformance/semantics.md) for the soundness contract.

### Composition

Verify modules separately against checked dependency interfaces. Use **dependency-sensitive weakening**: unrelated additions to the environment do not invalidate an existing proof, but changes to dependencies needed for typing or reduction can. Distinguish three judgments:

- **Conversion equivalence:** two terms are definitionally equal in a checked environment.
- **Interface equivalence:** two interfaces supply the same checked dependency facts for a consumer, including definitions it needs for conversion.
- **Audit equivalence:** a candidate preserves independently pinned statements, models, and assumption policy. Replaying that candidate also requires exact artifact identity.

Persist verified interfaces across runs. Reuse one only when its recorded dependencies and checking context still match; otherwise recheck the affected work. Neither a cache hit nor a matching artifact digest substitutes for establishing the relevant equivalence.

### Correspondence

Translate the selected Rust build's MIR to LkIR, then to standard CIC. Use ownership to model exclusive `&mut` loans as explicit state transitions and frame conditions. Preserve machine widths, control-flow exits, and resource obligations. Enumerate required sites independently of the proof-producing translation so the translator cannot silently omit an unsupported operation. A checked theorem establishes a fact about the encoded model; correspondence evidence connects that fact to the actual program and build.

## Claim and coverage evidence

The target dual-digest `ClaimSet` separates a reviewed `claim_digest`, which pins statements, definitions, models, and their identities but excludes theorem proof bodies, from `iface_digest`, which binds the exact proof-bearing interface. The accompanying `file_digest` binds the exported bytes. A better proof may keep the same claim pin, but its new artifact must be checked and replayed. All three engines must cover the same declaration inventory, report acceptance for the same interface and file identities, and admit no unapproved assumptions.

Together, `ClaimSet`, checked admission, and `GapReceipt` close four ways to game a verification result:

| Shortcut | Required evidence |
|---|---|
| Weaken a specification | Check the candidate against statements fixed by an independent reference. |
| Shadow or replace a definition | Bind declaration identities and model definitions to that reference. |
| Smuggle in an axiom or `sorry` | Check proof terms and audit transitive assumptions against the reference policy; `sorry` is never admitted as evidence. |
| Silently drop unsupported MIR | Match `GapReceipt` to a complete obligation inventory generated independently from the selected build. Missing sites, unsupported sites, and undischarged obligations block a verified result. |

For self-bootstrap and each external proving ground, fix the build, claims, and acceptance evidence before searching for proofs. Require a positive case on real code and negative controls for all four shortcuts. Measure release neutrality in matched uninstrumented builds. Host compilation, dynamic tests, and fixture receipts are useful checks, but none replaces source correspondence or independent replay.

## Implemented on main and planned

Main implements the [L0 stock-Rust runtime surface](../guide/getting-started.md#add-rust-contracts), the [S0-S2 Lean 4 CIC kernel](engine.md), and [checked admission and ClaimSet auditing](checked-claims.md) of supported NDJSON, `.olean`, and `.leanker` inputs. L0 checks concrete executions; it does not statically verify Rust or justify guard elision. Artifact checks alone do not bind proofs to Rust source.

Slice A implements verified proof-only binary `.olean` export (`lk export-olean`, JSON `export_olean`, and `emit_olean_module`/`write_olean_path`), and Slice B implements [in-memory LkIR model verification](checked-claims.md#lkir-models). Strongly typed Mathlib bindings, the target digest and coverage receipt protocol, and live replay across independent engines are not claims about the current Rust surface. The [roadmap](../../ROADMAP.md) gives the acceptance gates for the export and replay milestone, then for `cargo-lk`, self-bootstrap, external library proofs, and persistent incremental interface caching.
