<h1 align="center">leanker</h1>

<p align="center">
  <strong>A minimal <code>#![forbid(unsafe_code)]</code> Lean 4 CIC verification kernel in Rust.</strong><br>
  A stock-Rust runtime contract surface advancing toward agent-native formal verification.
</p>

<p align="center">
  <a href="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml"><img src="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/Yikai-Liao/leanker/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-BSD--2--Clause-blue.svg" alt="License: BSD-2-Clause"></a>
</p>

## Quick start

Install `lk` and `leanker` from a checkout with `cargo install --locked --path rust/leanker --bins`. Prebuilt archives will be available once a release is [tagged and published](RELEASING.md). Then verify a proof artifact, or audit it against an independent specification:

```sh
lk verify --require PropId proofs/prop_id.leanker
lk audit --against proofs/prop_id.claim.ndjson --require PropId proofs/prop_id.leanker
```

See the [getting-started guide](docs/guide/getting-started.md) for supported artifacts, the Rust audit API, and runtime contract examples.

## Performance

Continuous measurements run on pull requests and `main` via [Foundry](https://github.com/Yikai-Liao/foundry); see [`docs/development/benchmarking.md`](docs/development/benchmarking.md) for local paired A/B screens and peer comparisons.

[![Main performance trend](https://raw.githubusercontent.com/Yikai-Liao/leanker/benchmark-data/preview.svg)](docs/development/benchmarking.md)

## Scope

Leanker checks imported proof artifacts; it does not compile Lean source. Its Rust contracts check executions, not Rust source. See the [Rust surface and LkIR design](docs/design/rust-surface-and-lkir.md) for the verification goal and the [roadmap](ROADMAP.md) for what remains to be built.

## Learn more

| Topic | Document |
|---|---|
| Shared behavioral and memory guarantees | [`conformance/semantics.md`](conformance/semantics.md) |
| Engine boundaries and invariants | [`docs/design/engine.md`](docs/design/engine.md) |
| Benchmark commands and physical metrics | [`docs/development/benchmarking.md`](docs/development/benchmarking.md) |
| Documentation ownership index | [`docs/README.md`](docs/README.md) |

## Contributing

Please read [`CONTRIBUTING.md`](CONTRIBUTING.md) before submitting changes. All commits require a [Developer Certificate of Origin](https://developercertificate.org/) sign-off (`git commit -s`).

## License

leanker is licensed under the [BSD 2-Clause License](LICENSE).
