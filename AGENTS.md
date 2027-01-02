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

## Development loop

Use the maintained Foundry CLI from the repository root (compact single-line JSON output for agents):

```sh
bun run --silent tools check
bun run --silent tools code HEAD
bun run --silent tools plan local
bun run --silent tools compare commit HEAD
bun run --silent tools compare peers --blocks 3
bun run --silent tools status --pr NUMBER
```

Keep raw benchmark outputs outside Git. Rust code lives in `rust/`; integration tests in `rust/leanker/tests/` exercise the [engine semantics](conformance/semantics.md).
