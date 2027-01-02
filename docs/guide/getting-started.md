# Getting started

From the root of a checkout, install `lk` and `leanker` and check their versions:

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

## Export a checked Lean module

```sh
lk export-olean -o PropId.olean --require PropId proofs/prop_id.leanker
lk audit --against proofs/prop_id.claim.ndjson --require PropId PropId.olean
```

`export-olean` verifies one artifact before creating or replacing the output. Use `--import Base,Other --olean-root DIR` for an NDJSON or packed fragment whose dependencies are in existing binary modules. For a binary input, the exporter resolves its imports and rewrites the root module without copying dependency declarations. The result contains kernel declarations, not compiler IR or environment extensions.

The Rust equivalents are `CheckedModule::from_artifact_path` and `write_olean_path`. JSON callers use `{"cmd":"export_olean","sources":["proofs/prop_id.leanker"],"output":"PropId.olean","require":["PropId"]}`.

## Add Rust contracts

Set `default-features = false` on your `leanker` dependency for the `no_std` surface without third-party dependencies. This example defines its predicates inline and does not need a `src/specs/mod.rs` file:

```rust
use leanker as lk;
lk::specs!(inline);

#[lk::requires(x < u8::MAX)]
#[lk::ensures(|res| *res == old(x) + 1)]
fn advance(x: u8) -> u8 {
    x + 1
}
```

Choose contract activation with `lk::specs!` at crate root. `lk::specs!()` mounts `src/specs/mod.rs` in that crate's test builds; `lk::specs!(pub)` makes the test-only module public. `lk::specs!(runtime)` is shorthand for `lk::specs!(pub, runtime)`: it exports `pub mod specs`, mounts detached predicates in tests or when the crate defining the contracts enables its own `runtime-contracts` feature, and exports an empty module otherwise. For detached runtime checks, declare that local feature without forwarding it to `leanker/runtime-contracts`. Cargo feature unification can otherwise enable checks in sibling crates that use `lk::specs!(inline)`.

For inline predicates, `lk::specs!(inline)` needs no `src/specs/mod.rs` and activates in tests or when `leanker/runtime-contracts` is enabled. Use `lk::specs!(inline, test)` to make inline contracts test-only even if Cargo unifies features. `lk::proofs!()` mounts `src/proofs/mod.rs` for test helpers. Use `#[lk::refines(reference_function)]` to compare a return value against a reference implementation at runtime.

These assertions check executed calls only. They do not verify Rust source, authorize removing safety guards, or tie an arbitrary claim artifact to a Rust program.
