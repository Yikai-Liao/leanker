# Single-Source Polyglot Verification

## ADR

**Status:** Prototype contract

### Context

A verification condition is useful only when it is tied to the program representation from which it was extracted. A separately maintained model can drift while its proof remains valid. The prototype therefore accepts source or compiler-produced IR as its input, extracts a deliberately restricted expression language, and binds every result to the exact input bytes with SHA-256.

This follows Rattle's useful architectural idea of validating compiler-produced intermediate representations with a small checker. The prototype does not claim compiler correctness or semantic equivalence between source and extracted expressions. Those require a trusted, versioned extractor and a translation-validation argument.

### Shapes considered

**Shape A, separately maintained models.** Contracts and arithmetic models live in dedicated specification files. This is straightforward to parse and audit, though maintaining correspondence with Python, Rust, and C++ implementations is an additional obligation.

**Shape B, extraction from artifacts.** Python contracts and `v16` `PrimIR` SSA JSON, Rust source, and C++20 source are parsed directly. Only a closed, documented subset is accepted. Unsupported syntax is an explicit error. No parser may silently fall back to a handwritten shadow model.

**Decision:** Prototype Shape B with a restricted extractor and exact artifact hashes. The real `v16::prim` vocabulary is the interoperability reference. Its `val_rep` tags are `void_`, `bool_`, `i8`, `u8`, `i16`, `u16`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`, `obj_ref`, `exact_acc`, `span_view`, and `locked_tok`. Its operations are the 32 documented scalar, guard, memory/virtualization, ownership, control, and stream operations. An input using another spelling or unsupported operation is rejected. The prototype must preserve SSA row identities and operands when selecting VCs.

### Assurance levels

- **prove** means the extracted universal proposition is admitted by the `leanker` kernel through checked declarations/theorems and a `ClaimSet`. Receipts bind the artifact and normalized VC hashes. Guard elision is never authorized by this standalone verifier. Supplied PrimIR is caller-provided and reports `correspondence_tier == "caller_supplied_primir_unauthenticated"`. Surface-source proofs report `surface_source_unverified`.
- **instance** means a concrete input and output satisfy the extracted contract. It is evidence for that instance and never authorizes universal guard elision.
- **concolic** means concrete execution is paired with extracted path conditions. It can find counterexamples and guide proof attempts. It does not itself establish universal safety.

A `guard_pred` may be elided only after a universal kernel proof covers its precise predicate, including bounds, nonzero divisors, and overflow conditions applicable to that operation. Missing, stale, or unsupported evidence leaves the guard in place. A violated postcondition or unproved guard is rejected.

## Prototype contract

### Input forms

1. **Python and `v16` `PrimIR`.** Parse Python contracts and bodies with the standard-library AST. Accept the real `flat_ssa` row shape `{id, op, rep, args, ...}` and validate every referenced identifier, representation, and operation against the supplied schema. Extract relevant `guard_pred`, `divmod_floor`, `load_indexed`, `compare`, and `binary` conditions directly from rows. Python AST and PrimIR are both hash-bound inputs. The extractor must report unsupported AST nodes and malformed or unsupported SSA explicitly.
2. **Rust.** Parse only the documented contract annotations and a restricted pure integer/boolean expression body. Anything outside that grammar is rejected.
3. **C++20.** Parse only the documented contract attributes/comments and a restricted pure integer/boolean expression body. Anything outside that grammar is rejected.

All three paths lower into the same closed VC representation and call the existing checked kernel admission path. Extractors must not introduce axioms or bypass `add_decl_checked`, `add_theorem_checked`, or `ClaimSet`.

### Rust and C++ surface grammar

A dedicated lexer and recursive-descent parser construct an AST before typed VC lowering. Contracts are parsed as expressions through the same parser. Accepted markers are `/// @requires: ...`, `/// @ensures: ...`, their `//` forms, Rust `#[lk::requires(...)]` / `#[lk::ensures(...)]`, and C++ `[[leanker::requires(...)]]` / `[[leanker::ensures(...)]]`. Unknown comments, characters, string literals, malformed attributes, and integer suffixes are errors. Boolean keywords are complete tokens, so identifiers such as `true_val` are preserved.

Each input contains exactly one function with explicitly typed parameters and return type. Rust uses `fn name(parameters) -> Ty { ... }`. C++ uses `Ty name(parameters) { ... }`. Generics, qualifiers, pointers, references, and extra items are rejected.

- Accepted native types are `bool`, Rust `u8/u16/u32/u64`, and C++ `uint8_t/uint16_t/uint32_t/uint64_t`. Signed fixed-width types and platform integer types fail closed, including signed parameters used only in identity functions or comparisons.
- Blocks contain immutable Rust `let name [: Ty] = expr;` or C++ `const Ty name = expr;`, followed by `return expr;` or a Rust tail expression. Shadowing, reassignment, mutable declarations, and unreachable statements are errors.
- `if condition { ... } else { ... }` requires both branches to produce a well-typed value. C++ conditions require parentheses and branch values use explicit returns. Nested branches are supported. Missing `else` and fallthrough branches are errors.
- Expressions include decimal integers, boolean literals, identifiers, parentheses, `!`, comparisons, equality, `&&`, `||`, and unsigned `+`/`*`. Operand types must agree. Unsigned literals must fit their width. Each unsigned addition or multiplication generates an explicit mathematical result bound `expr <= 2^width - 1`. Parameter bounds become hypotheses. Branch overflow obligations are conservatively unconditional, which can reject safe path-dependent programs.
- Unsigned subtraction, division, and remainder are rejected pending exact lowering. Signed/platform integers have no accepted native value-flow, equality, comparison, or arithmetic path.
- Loops, calls, indexing, field access, casts, and address/dereference operations are rejected.

The current VC compiler can deny some otherwise well-typed boolean-negation or conditional propositions. Such failures return denial receipts and never authorize elision. Identical typed branches are collapsed before VC generation.

The current VC integer representation is natural-valued, which is why native signed/platform types are rejected. Surface receipts use `correspondence_tier == "surface_source_unverified"` and cannot authorize guard elision. Caller-supplied PrimIR receipts use `correspondence_tier == "caller_supplied_primir_unauthenticated"` and `guard_elision_authorized == false`. Compiler correctness and full source-to-IR equivalence remain separate obligations.

### Entry-only implications

The verifier generates separate theorem batches for the contract, PrimIR parameter widths, and dominated internal guards. The contract can assume source requirements and entry guards. The other two batches can assume only entry guards, introduced as named `lk.given` premises. They cannot assume a source requirement, a previously proved width, or another internal guard. Every conclusion needs a kernel-checked proof.

For example, `x <= 254` proves both the `u8` input bound `x <= 255` and the addition bound `x + 1 <= 255`. A second entry guard `x <= 255` does not invalidate the proof. But if only `x <= 255` holds at entry and `x <= 254` is internal, the stronger bound cannot justify itself. Likewise `x >= 1` is not an upper bound for a `u64` input. A failed implication denies admission; a successful one does not authorize guard elision.

### PrimIR source-guard correspondence

Before adding compiler-lowering obligations, the extractor collects source obligations from preconditions and source guards. Normalization removes whitespace and strips an outer pair of parentheses only when the opening parenthesis at byte zero matches the final closing parenthesis. For example, `(a)==(b)` remains intact.

Each explicit SSA `guard_pred` must match a normalized source obligation or an unsigned `binary` addition/multiplication overflow obligation. Every source obligation must in turn match an explicit predicate or one of those overflow obligations. Unrelated tautologies such as `0 <= 1` or `x == x` cannot substitute for a source precondition, and omitted preconditions are rejected.

Unsigned SSA addition and multiplication introduce additional mathematical result bounds that the kernel must prove. Python `int` source need not predeclare these compiler-lowering overflow obligations. The SSA stream must end in a value-producing row, and the final value is checked against the extracted source return expression as an additional proof obligation. A `guard_pred` tail is rejected. These checks establish the documented restricted correspondence tier while leaving the broader compiler-correctness caveat in force.

### Required outcomes

Tests include at least one valid universally provable contract per supported language path, a false postcondition, a missing divisor precondition, an unproved bounds guard, malformed PrimIR references, representation mismatches, invalid guard ordering, missing entry dominance, and unsupported source constructs. Positive cases must show kernel admission. Negative cases must show rejection. A receipt records the source/IR hashes, extractor identity, VC hash, proof result, entry and dominated-internal guard sets, the non-circular internal redundancy result, and `guard_elision_authorized`. Guard elision remains false for every receipt.

### Trust boundary and limitations

The kernel validates the lowered proposition. It does not validate parser fidelity, source compilation, Rust/C++ overflow behavior, Python runtime behavior, or `v16`'s production schema provenance. Those remain explicit extractor and correspondence obligations. The prototype must not describe a kernel proof as proving source behavior until those obligations are independently discharged. No new Cargo or PyPI dependencies are permitted.
