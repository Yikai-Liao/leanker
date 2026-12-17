# Getting started

Install and check the package:

```sh
python -m pip install leanker
python -c "import leanker as lk; print(lk.__version__)"
lk --version
```

Wheels include the native library. No Rust or Lean installation is required.

## 1. Check and audit exports

The Python API checks standalone `.leanker`, `.ndjson`, and `.olean` inputs:

```python
import leanker as lk

lk.check(["export.leanker"])
lk.verify(
    ["export.leanker"],
    jobs=2,
    allowed_axioms=[],
    require=["Main"],
)
lk.ClaimSet(
    "prop_id.claim.ndjson",
    "prop_id.leanker",
    require=["PropId"],
).verify()
```

Equivalent CLI commands are `lk check export.leanker` and `lk verify export.leanker --jobs 2 --require Main` when no axioms are allowed. To whitelist an axiom, add `--allow-axioms Ax`, for example `lk verify export.leanker --allow-axioms Ax --require Main`. Run `lk --help` for exact option syntax.

## 2. Author and falsify a theorem

A Python theorem module is also executable Python. False finite bounds raise a replayable `CounterexampleError`.

```python
import leanker as lk

class Probe(lk.Struct):
    cell: lk.Nat
    word: lk.Nat

def bound(w: lk.Nat) -> lk.Nat:
    return 3 * w + 4

@lk.theorem
def bound_at_five() -> lk.Proof:
    lk.ensures(bound(5) < 2**6)
    return lk.calc(
        bound(5),
        ("==", 19, lk.decide()),
        ("<", 2**5, lk.decide()),
        ("<=", 2**6, lk.decide()),
    )

try:
    lk.ensures(lk.forall(bound(w) < 20 for w in lk.Nat))
except lk.CounterexampleError as error:
    print(error.counterexample)  # {'w': 6}

# The real ClaimSet API pairs a claim/spec export with a proof export.
lk.ClaimSet(
    "proofs/prop_id.claim.ndjson",  # spec/claim export
    "proofs/prop_id.leanker",       # proof export
).verify(allowed_axioms=[])
```

The theorem compiler and proof helpers are described in the runnable examples in `proofs/`; standalone exports remain independently checkable.

## 3. Errors and trust boundary

| Error | Meaning |
|---|---|
| `ProofRejectedError` | A term or proof fails kernel checking |
| `PolicyViolationError` | Verification policy is not satisfied |
| `UnsupportedFormatError` | Input format is not supported |
| `MissingImportError` | A required imported declaration is absent |
| `EngineInternalError` | Unexpected engine failure |

These driver categories inherit from `VerifyError` / `LeankerError`. See [conformance semantics](../../conformance/semantics.md) for the `S0..S2` trusted computing base boundary.
