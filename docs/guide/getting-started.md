# Getting started

Install the two binaries from a [native release](../../RELEASING.md), or build them from a checkout:

```sh
cargo install --locked --path rust/leanker --bins
lk --version
leanker --version
```

## Check and audit proof artifacts

`lk` accepts Lean `.olean` modules, packed `.leanker` frames, and Lean export NDJSON:

```sh
lk check proofs/prop_id.leanker
lk verify --jobs 2 --require PropId proofs/prop_id.leanker
lk audit --against proofs/prop_id.claim.ndjson --require PropId proofs/prop_id.leanker
```

An audit pins the independently supplied reference, and by default allows no axioms in the candidate. Omit `--require` to infer a nonempty set of proposition-signature and theorem goals from the reference only. Use `--allow-axioms Ax` to permit a reference-pinned assumption. For `.olean` dependencies, supply `--olean-root DIR` as needed. See [checked claims](../design/checked-claims.md) for policy details.

The default Rust feature `engine` also exposes `leanker::ClaimSet`, `leanker::check_path_auto`, and `leanker::driver::run_json_cmd`. Named JSON sessions can be reused within one process, not across CLI invocations. See the [conformance specification](../../conformance/semantics.md#5-claim-audits-and-driver-error-classification) for error codes and isolation guarantees.

## Add Rust contracts

Use `default-features = false` for the dependency-free `no_std` Rust surface. The example assumes your crate depends on `leanker` and mounts its detached predicates (an empty module is sufficient for this inline-only example):

```rust
use leanker as lk;
lk::specs!(inline);

#[lk::requires(x < u8::MAX)]
#[lk::ensures(|res| *res == old(x) + 1)]
fn advance(x: u8) -> u8 {
    x + 1
}
```

Contracts run in the defining crate's test builds. To instrument normal builds, enable `leanker/runtime-contracts`; for detached predicates in those builds, forward the feature in your crate and use `lk::specs!(runtime)`. `lk::specs!()` mounts `src/specs/mod.rs` for tests only, and `lk::proofs!()` mounts `src/proofs/mod.rs` for test helpers. Use `#[lk::refines(reference_function)]` to compare a return value against a reference implementation at runtime.

These assertions check executed calls only. They do not verify Rust source, authorize removing safety guards, or tie an arbitrary claim artifact to a Rust program.
