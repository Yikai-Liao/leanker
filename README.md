<h1 align="center">leanker</h1>

<p align="center">
  <strong>A Lean 4 proof checker written in Rust</strong><br>
  Check exported declarations from the command line or a Rust program.
</p>

<p align="center">
  <a href="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml"><img src="https://github.com/Yikai-Liao/leanker/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/Yikai-Liao/leanker/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-BSD--2--Clause-blue.svg" alt="License: BSD-2-Clause"></a>
</p>

## Try it

```sh
cargo run --locked -p leanker --bin leanker -- audit --against proofs/prop_id.claim.ndjson --jobs 1 --require PropId proofs/prop_id.leanker
```

The [getting started guide](docs/guide/getting-started.md) explains this check, calling the CLI from Python and working with packed exports. The executable checks exported terms. To elaborate Lean source, use the matching Lean toolchain.

## Status

Use `check` to verify an export and `audit` to verify a theorem against an independent reference. The [Python authoring front end](docs/design/lk-proposal.md) and [binding claims to a running program](docs/design/checked-claims.md) remain proposals. See [the roadmap](ROADMAP.md) for the proposed first Python release.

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
