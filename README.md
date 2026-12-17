<h1 align="center">leanker</h1>

<p align="center">
  <strong>Leanker 0.1: a small Lean proof-checking engine with a Python interface.</strong><br>
  Verify exports with a bundled C-ABI library; proof authoring remains experimental.
</p>

<p align="center">
  <a href="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml"><img src="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/Yikai-Liao/leanker/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-BSD--2--Clause-blue.svg" alt="License: BSD-2-Clause"></a>
</p>

## Install

Python 3.12+ is required. Install the platform wheel with `python -m pip install leanker`. The wheel bundles the native C-ABI library and has no Python runtime dependencies. Availability depends on a wheel being published for your platform.

## Quick start

See [`docs/guide/getting-started.md`](docs/guide/getting-started.md) for installation and examples.

## Performance

Continuous measurements run on pull requests and `main` via [Foundry](https://github.com/Yikai-Liao/foundry); see [`docs/development/benchmarking.md`](docs/development/benchmarking.md) for local paired A/B screens and peer comparisons.

[![Main performance trend](https://raw.githubusercontent.com/Yikai-Liao/leanker/benchmark-data/preview.svg)](docs/development/benchmarking.md)

## Scope

Leanker checks supported Lean-derived exports; it is not a Lean compiler or a substitute for reviewing the trust boundary. See the [getting-started guide](docs/guide/getting-started.md) for current API details.

## Status by language

Each language implementation lives in its own top-level directory and is versioned independently ([`RELEASING.md`](RELEASING.md)).

| Capability | Python 0.1 |
|---|---|
| C-ABI export checking | Available where a wheel is built |
| Python proof authoring | Experimental |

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
