<h1 align="center">leanker</h1>

<p align="center">
  <strong>High-throughput multi-language infrastructure engine.</strong><br>
  Shared semantic contracts, differential oracle verification, and mechanical boundaries.
</p>

<p align="center">
  <a href="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml"><img src="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/Yikai-Liao/leanker/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-BSD--2--Clause-blue.svg" alt="License: BSD-2-Clause"></a>
</p>

## Why leanker

Describe the fundamental cost or memory trade-off leanker resolves and how one shared engine design serves every operation and language port.

## Quick start

See [`docs/guide/getting-started.md`](docs/guide/getting-started.md) for installation and examples.

## Performance

Continuous measurements run on pull requests and `main` via [Foundry](https://github.com/Yikai-Liao/foundry); see [`docs/development/benchmarking.md`](docs/development/benchmarking.md) for local paired A/B screens and peer comparisons.

[![Main performance trend](https://raw.githubusercontent.com/Yikai-Liao/leanker/benchmark-data/preview.svg)](docs/development/benchmarking.md)

## When to use something else

Document explicit non-goals and inputs where a simpler or standard-library alternative is preferable.

## Status by language

Each language implementation lives in its own top-level directory and is versioned independently ([`RELEASING.md`](RELEASING.md)).

| Capability | C++20 | Rust | Python |
|---|---|---|---|
| Core baseline & differential oracle | Planned | Planned | Planned |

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
