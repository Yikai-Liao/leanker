# Single-Source Polyglot Verification

## ADR

**Status:** Prototype contract

### Context

A verification condition is useful only when it is tied to the program representation from which it was extracted. A separately maintained model can drift while its proof remains valid. The prototype therefore accepts source or compiler-produced IR as its input, extracts a deliberately restricted expression language, and binds every result to the exact input bytes with SHA-256.

This follows Rattle's useful architectural idea of validating compiler-produced intermediate representations with a small checker. The prototype does not claim compiler correctness or semantic equivalence between source and extracted expressions. Those require a trusted, versioned extractor and a translation-validation argument.

### Shapes considered

**Shape A — separately maintained models.** Contracts and arithmetic models live in dedicated specification files. This is straightforward to parse and audit, though maintaining correspondence with Python, Rust, and C++ implementations is an additional obligation.

**Shape B — extraction from artifacts.** Python contracts and `v16` `PrimIR` SSA JSON, Rust source, and C++20 source are parsed directly. Only a closed, documented subset is accepted. Unsupported syntax is an explicit error. No parser may silently fall back to a handwritten shadow model.

**Decision:** Prototype Shape B with a restricted extractor and exact artifact hashes. The real `v16::prim` vocabulary is the interoperability reference. Its `val_rep` tags are `void_`, `bool_`, `i8`, `u8`, `i16`, `u16`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`, `obj_ref`, `exact_acc`, `span_view`, and `locked_tok`. Its operations are the 32 documented scalar, guard, memory/virtualization, ownership, control, and stream operations. An input using another spelling or unsupported operation is rejected. The prototype must preserve SSA row identities and operands when selecting VCs.

### Assurance levels

- **prove** means the extracted universal proposition is admitted by the `leanker` kernel through checked declarations/theorems and a `ClaimSet`. Authorization is tied to the artifact hash, extractor version, and normalized VC hash. Only this level can authorize guard elision, and only for the exact artifact and guards covered by the proof.
- **instance** means a concrete input and output satisfy the extracted contract. It is evidence for that instance and never authorizes universal guard elision.
- **concolic** means concrete execution is paired with extracted path conditions. It can find counterexamples and guide proof attempts. It does not itself establish universal safety.

A `guard_pred` may be elided only after a universal kernel proof covers its precise predicate, including bounds, nonzero divisors, and overflow conditions applicable to that operation. Missing, stale, or unsupported evidence leaves the guard in place. A violated postcondition or unproved guard is rejected.

## Prototype contract

### Input forms

1. **Python and `v16` `PrimIR`.** Parse Python contracts and bodies with the standard-library AST. Accept the real `flat_ssa` row shape `{id, op, rep, args, ...}` and validate every referenced identifier, representation, and operation against the supplied schema. Extract relevant `guard_pred`, `divmod_floor`, `load_indexed`, `compare`, and `binary` conditions directly from rows. Python AST and PrimIR are both hash-bound inputs. The extractor must report unsupported AST nodes and malformed or unsupported SSA explicitly.
2. **Rust.** Parse only the documented contract annotations and a restricted pure integer/boolean expression body. Anything outside that grammar is rejected.
3. **C++20.** Parse only the documented contract attributes/comments and a restricted pure integer/boolean expression body. Anything outside that grammar is rejected.

All three paths lower into the same closed VC representation and call the existing checked kernel admission path. Extractors must not introduce axioms or bypass `add_decl_checked`, `add_theorem_checked`, or `ClaimSet`.

### Required outcomes

Tests include at least one valid universally provable contract per supported language path, a false postcondition, a missing divisor precondition, an unproved bounds guard, malformed PrimIR references, and unsupported source constructs. Positive cases must show kernel admission. Negative cases must show rejection. A receipt records the source/IR hashes, extractor identity, VC hash, proof result, and `guard_elision_authorized` boolean. The boolean is true only for a successful universal proof bound to the exact guard and artifact hashes.

### Trust boundary and limitations

The kernel validates the lowered proposition. It does not validate parser fidelity, source compilation, Rust/C++ overflow behavior, Python runtime behavior, or `v16`'s production schema provenance. Those remain explicit extractor and correspondence obligations. The prototype must not describe a kernel proof as proving source behavior until those obligations are independently discharged. No new Cargo or PyPI dependencies are permitted.
