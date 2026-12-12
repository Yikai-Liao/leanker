# Check a proof export

The Rust executable accepts Lean export NDJSON, packed `.leanker` frames and supported Lean 4 `.olean` modules. Use a Rust toolchain meeting [the workspace minimum](../../Cargo.toml) and run from the repository root. The first build fetches the revisions in `Cargo.lock`.

```sh
cargo build --locked -p leanker --bin leanker
target/debug/leanker audit --against proofs/prop_id.claim.ndjson --jobs 1 --require PropId proofs/prop_id.leanker
```

The [sample](../../proofs/prop_id.leanker) contains the identity proof `∀ P : Prop, P → P`. Expect one declaration, one constant and zero axioms. Replacing `PropId` with `Missing` exercises rejection. The [reference](../../proofs/prop_id.claim.ndjson) states what to prove. Protect the reference separately from the candidate. A reviewer can approve its signature before a proof exists. Never generate the expected statement from the candidate during verification.

`audit` requires a reference and at least one target. It accepts a different valid proof of the same statement. It rejects a different proposition under the same name, a definition in place of a theorem, or a changed supporting definition. Candidate axioms are forbidden by default. To permit one, declare it with its type in the reference and pass its name in `--allow-axioms`. See [the audit contract](../../conformance/semantics.md#claim-audits) for supported declarations and scope.

## Use the CLI from Python

This example uses only the Python standard library and the binary built above.

```python
import json
import subprocess

run = subprocess.run(
    ["target/debug/leanker", "audit", "--against", "proofs/prop_id.claim.ndjson",
     "--json", "--jobs", "1",
     "--allow-axioms", "", "--require", "PropId", "proofs/prop_id.leanker"],
    capture_output=True, text=True, check=True,
)
result = json.loads(run.stdout)["results"][0]
print(result["ok"], result["declarations"], result["axioms"])
```

Expected output is `True 1 []`. A failed check exits with code 1. With `check=True` inspect `CalledProcessError.stdout` for a JSON diagnostic. Invalid CLI options can exit with code 2 and diagnostics on standard error.

For a general import check, `leanker check --require PropId proofs/prop_id.leanker` checks the submitted declaration by name. This accepts other valid statements under the same name. With `check`, omitting `--allow-axioms` leaves axioms unrestricted and an empty list forbids them. JSON reports identify the mode as `check` or `audit`.

## Use the Rust library

The [Rust example](../../rust/leanker/examples/check.rs) checks the same standalone export with an explicit `CheckOptions` policy. Run it from the repository root.

```sh
cargo run --locked -p leanker --example check
```

Use [`check_path_auto`](../../rust/leanker/src/lib.rs) for modules with imports and supply the appropriate Lean library roots.

## Other entry points

* `leanker pack input.ndjson output.leanker` checks and packs an export. Check the packed result with the same policy as the original.
* `leanker serve --jobs 1 [base.ndjson|base.leanker]` accepts one NDJSON record per line, isolated `CHECK path` requests and `QUIT`. See [recovery after a rejected record](../../conformance/semantics.md#incremental-proof-imports).

## Proposed Python authoring experience

The [Python front end](../design/lk-proposal.md) is a design target. This sketch illustrates a theorem over mathematical integers. It cannot be run with the current CLI.

```python
import leanker as lk

@lk.theorem
def index_after_advance(i: int, n: int):
    lk.requires(0 <= i)
    lk.requires(i < n)
    assert i + 1 <= n
```

Here the proposed compiler would have to establish the conclusion for every input satisfying both premises. A proof for a fixed-width counter would also need its representation and overflow policy.
