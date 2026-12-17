<h1 align="center">leanker</h1>

<p align="center">
  <strong>Leanker 0.1.0: a `#![forbid(unsafe_code)]` Lean 4 (`v4.35.0`) proof-checking kernel.</strong><br>
  Zero-dependency C-ABI Python 3.12+ SDK with dual-executable theorem verification.
</p>

<p align="center">
  <a href="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml"><img src="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/Yikai-Liao/leanker/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-BSD--2--Clause-blue.svg" alt="License: BSD-2-Clause"></a>
</p>

## Supported 0.1 Matrix

| Python | Wheel platforms | Accepted formats | CLI entrypoints |
|---|---|---|---|
| >= 3.12, zero runtime dependencies | Linux x86_64/aarch64; macOS arm64/x86_64; Windows x86_64; source distribution | `.py` dual-executable `lk` modules; `.leanker` columnar frames; `.ndjson` kernel streams; `.olean` / `.olean.private` Lean `v4.35.0` modules | `lk` in Python wheel; `leanker` and `lk` native binaries |

## Quick start

```python
import leanker as lk

spec = "prop_id.claim.ndjson"
proof = "prop_id.leanker"

# Audit a named claim against its specification.
report = lk.ClaimSet(spec, proof).verify()
print(report)

# Verify an export with explicit policy.
report = lk.verify(["export.leanker"], jobs=2, allowed_axioms=[])
print(report)
```

See the [getting-started guide](docs/guide/getting-started.md) for full walkthroughs.

## Performance

Continuous measurements run on pull requests and `main` via [Foundry](https://github.com/Yikai-Liao/foundry); see [`docs/development/benchmarking.md`](docs/development/benchmarking.md) for local paired A/B screens and peer comparisons.

[![Main performance trend](https://raw.githubusercontent.com/Yikai-Liao/leanker/benchmark-data/preview.svg)](docs/development/benchmarking.md)

## Scope

Leanker checks supported Lean-derived exports; it is not a Lean compiler or a substitute for reviewing the trust boundary. See the [getting-started guide](docs/guide/getting-started.md) for current API details.

## Status by language

Each language implementation lives in its own top-level directory and is versioned independently ([`RELEASING.md`](RELEASING.md)).

| Language | 0.1.0 status |
|---|---|
| Rust | Kernel and CLI |
| Python | C-ABI wheel; dual-executable proof and claim verification |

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
