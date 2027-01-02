# Working on leanker

Build a small, reliable Rust proof engine with thin public adapters and mechanical governance. Prefer fewer concepts and states over extra abstraction. Code and documentation are in English.

## Start with the task

| Task | Read |
|---|---|
| Project direction or source verification | [Rust surface and LkIR design](docs/design/rust-surface-and-lkir.md), [roadmap](ROADMAP.md) |
| Behavior, safety, or memory guarantees | [Semantics](conformance/semantics.md), [engine reference](docs/design/engine.md), [validation](CONTRIBUTING.md#validation) |
| Performance-sensitive engine changes | [Engine reference](docs/design/engine.md) and [benchmarking](docs/development/benchmarking.md) |
| Mechanical boundaries or Core SLOC | [`policy.toml`](policy.toml), [review rules](.agentic-review.md) |
| Documentation, roadmap, or release | [Ownership table](docs/README.md#who-owns-what), [`ROADMAP.md`](ROADMAP.md), [`RELEASING.md`](RELEASING.md) |

## Governance & Buy-Before-Build

- Before writing code, check `Cargo.lock` and mature safe crates for a suitable implementation.
  Prefer reuse; require flamegraphs and benchmarks before hand-rolling an optimization.
  Keep `leanker-macros` dependency-free.
- Keep per-module SLOC budgets only in protected config, never in source comments.
  The [two-tier budget plan](ROADMAP.md#permanent-hard-ci-gates) puts `core_tcb` and `s3_subsystems` in
  `governance/budgets.toml` and derives totals automatically from those caps.
  Active limits are in [`policy.toml`](policy.toml).
- **Stage 1 — Grant.** Raise a module budget only in a governance-only PR with a record in
  `governance/grants/`, a dependency inventory, explicit `falsifiable_outcomes`, and
  approval from at least two distinct model families.
- **Stage 2 — Audit.** Before merging any PR that uses the grant, recheck each outcome against its diff
  and measurements. Reject unmet outcomes.
  Neither stage can waive S0–S2 soundness rules.

## Development loop

Use the maintained Foundry CLI from the repository root (compact single-line JSON output for agents):

```sh
bun run --silent tools check --base origin/main --workflow-pins
bun run --silent tools code HEAD
bun run --silent tools plan local
bun run --silent tools compare commit HEAD
bun run --silent tools compare peers --blocks 3
bun run --silent tools status --pr NUMBER
```

Keep raw benchmark outputs outside Git. Rust code lives in `rust/`; integration tests in `rust/leanker/tests/` exercise the [engine semantics](conformance/semantics.md).
