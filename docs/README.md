# Documentation

Every fact has one owner. Other pages link to it rather than restating numbers or rules.

## Start here

| Task | Read |
|---|---|
| Install and use the library | [Getting started](guide/getting-started.md) |
| Check behavioral and memory guarantees | [Shared semantics](../conformance/semantics.md) |
| Change core engine internals | [Engine reference](design/engine.md) |
| Review artifact auditing or use Rust contracts | [Checked claims](design/checked-claims.md), [Rust contracts](guide/getting-started.md#add-rust-contracts) |
| Run paired or peer benchmarks | [Benchmarking](development/benchmarking.md) |
| Contribute or plan work | [Contributing](../CONTRIBUTING.md), [Roadmap](../ROADMAP.md) |

## Who owns what

| Fact | Owner | Update it when |
|---|---|---|
| Public behavioral, safety, and space guarantees | [`conformance/semantics.md`](../conformance/semantics.md) | The public contract changes |
| Module boundaries, representations, and invariants | [`docs/design/engine.md`](design/engine.md) | An internal boundary or invariant moves |
| Rust contracts and feature selection | [Getting started](guide/getting-started.md#add-rust-contracts) | The public Rust surface changes |
| Reference and candidate artifact binding | [Checked claims](design/checked-claims.md) | The verification boundary changes |
| Measurement commands, physical units, and gates | [`docs/development/benchmarking.md`](development/benchmarking.md) | A benchmark case, anchor, or metric changes |
| Mechanical AST & SLOC budgets | [`policy.toml`](../policy.toml) | A boundary or SLOC rule changes |
| Unfinished work and acceptance criteria | [`ROADMAP.md`](../ROADMAP.md) | Work starts, lands, or is closed |
