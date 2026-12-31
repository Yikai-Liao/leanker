<h1 align="center">leanker</h1>

<p align="center">
  <strong>A <code>#![forbid(unsafe_code)]</code> Lean 4 (<code>v4.35.0</code>) proof-checking kernel in Rust.</strong><br>
  Native proof-artifact tools and an optional dependency-light Rust contract surface.
</p>

<p align="center">
  <a href="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml"><img src="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/Yikai-Liao/leanker/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-BSD--2--Clause-blue.svg" alt="License: BSD-2-Clause"></a>
</p>

## Quick start

Install `lk` and `leanker` from a [native release](RELEASING.md) or run `cargo install --locked --path rust/leanker --bins` from a checkout. Then verify a proof artifact, or audit it against an independent specification:

```sh
lk verify --require PropId proofs/prop_id.leanker
lk audit --against proofs/prop_id.claim.ndjson --require PropId proofs/prop_id.leanker
```

The engine accepts Lean `.olean` modules, `.leanker` frames and NDJSON exports. Rust applications can also use the `ClaimSet` API. With `default-features = false`, only the `no_std`-capable contract and concrete-witness surface is available; it does not perform static source verification.

See the [getting-started guide](docs/guide/getting-started.md) for Rust contract examples and artifact policy.

## Performance

Continuous measurements run on pull requests and `main` via [Foundry](https://github.com/Yikai-Liao/foundry); see [`docs/development/benchmarking.md`](docs/development/benchmarking.md) for local paired A/B screens and peer comparisons.

[![Main performance trend](https://raw.githubusercontent.com/Yikai-Liao/leanker/benchmark-data/preview.svg)](docs/development/benchmarking.md)

## Scope

Leanker checks supported Lean-derived exports; it is not a Lean compiler or a substitute for reviewing the trust boundary. See the [getting-started guide](docs/guide/getting-started.md) for current API details.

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
