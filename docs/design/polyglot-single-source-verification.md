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

Tests include at least one valid universally provable contract per supported language path, a false postcondition, a missing divisor precondition, an unproved bounds guard, malformed PrimIR references, representation mismatches, invalid guard ordering, missing entry dominance, and unsupported source constructs. Positive cases must show kernel admission. Negative cases must show rejection. A receipt records the source/IR hashes, extractor identity, VC hash, proof result, entry and dominated-internal guard sets, the non-circular internal redundancy result, and `guard_elision_authorized`. Guard elision remains false for every standalone polyglot receipt.

### Trust boundary and limitations

The kernel validates the lowered proposition. It does not validate parser fidelity, source compilation, Rust/C++ overflow behavior, Python runtime behavior, or `v16`'s production schema provenance. Those remain explicit extractor and correspondence obligations. The prototype must not describe a kernel proof as proving source behavior until those obligations are independently discharged. No new Cargo or PyPI dependencies are permitted.

## Native compiler typed CFG contract

The optional symbol below is the native compiler boundary for schema
`v16-primir-cfg-v1`.
C++20 loads the shared library with its platform dynamic loader. Its build
does not invoke Cargo or link a Rust compilation pipeline.

```c
uint8_t *leanker_verify_primir_cfg_v1(
    const uint8_t *request, size_t request_len, size_t *response_len);
void lk_free_buf(uint8_t *response, size_t response_len);
```

The returned UTF-8 JSON buffer belongs to the caller and must be released
exactly once with its original length through `lk_free_buf`.
The request pointer must be readable for its length, and the output length
pointer must be writable. A null output pointer returns null. Invalid UTF-8,
null input with nonzero length, and caught panics return error JSON without
authorization. Valid UTF-8 malformed JSON returns a denial GuardDecision.
All callers must treat missing receipt fields, diagnostics, errors, mismatched
identities, or an empty authorization set as retaining the guards.

### Structure and ownership

Two native shapes were considered.

- A single JSON interpreter could parse blocks, compute dominators, lower
  expressions, and construct proofs in one module. Callers would have one
  entrypoint, while schema evolution and soundness checks would share state.
- The selected typed request separates schema and canonicalization in
  cfg_ir, strict JSON parsing in cfg_parse, graph invariants and dominators
  in cfg_dom, closed scalar semantics in cfg_values, and proof receipts
  in cfg_verify. The C-ABI only owns buffer and panic handling. The core
  crate retains its unsafe-code prohibition and existing checked kernel.

The native compiler owns build identity, source identity, deoptimization
continuations, and the live artifact. The verifier owns canonical hashing,
structural checks, hypothesis selection, and proof admission. No independently
maintained source specification is introduced.

The top-level object requires schema_version, compiler_build_id,
source_digest, artifact_hash, entry_block, blocks, and nodes.
Schema version must equal v16-primir-cfg-v1. Build and source identities must
contain a non-whitespace character. A block is an object with id, nodes, and
successors. Node lists are instruction IDs in execution order. Successor lists
give branch true/false targets, a jump target, or no target for return or
deoptimization.

Every node requires all the following fields, including explicit nulls.

| Field | JSON type | Meaning |
|---|---|---|
| id | u32 | Sparse SSA identity, with UINT32_MAX reserved |
| op | u8 | Numeric v16 prim_op tag from ops.def |
| val_rep | u8 | Numeric v16 val_rep tag from ir.hpp |
| args | u32 array | SSA operand IDs |
| subop | u8 | Native opcode-specific suboperation |
| value | string or null | Literal spelling, or null for entry parameters |
| effect_mask | u32 | Nonzero conservatively clobbers every guard hypothesis |
| deopt_anchor | u32 or null | Native continuation identity, required on guards |
| guard_kind | entry, internal, or null | Required on guard_pred, absent elsewhere |
| elide | boolean | Explicit request to remove a guard |

The 32 numeric opcode tags follow the order of CFG_OPS in the Rust API,
from constant (0) through stream_kernel (31), matching v16 ops.def.
Representations 0 through 15 are void_, bool_, i8, u8, i16, u16, i32,
u32, i64, u64, f32, f64, obj_ref, exact_acc, span_view, and locked_tok.
These are vocabulary definitions. Unsupported semantics fail closed.

This version accepts unsigned and Boolean literals, entry block parameters,
unsigned addition/multiplication, unsigned comparisons, predicate guards,
branches, jumps/returns, deoptimization terminators, and explicitly effectful
safepoints. Constant subop 0 is a literal. Constant subop 1 is an immutable
entry block parameter with value null. Binary subops 0 and 2 are addition and
multiplication. Comparison subops match v16 cmp_pred. Guard and control
subops are zero. Guards have a void result and one Boolean operand.
A region_branch ends its block with one Boolean operand and two distinct
successors. A region_jump has zero operands and at most one successor.
A deopt_continue has zero operands and successors. Every block ends with
exactly one terminator.

Signed fixed-width arithmetic, floating-point values including NaN,
memory loads/stores, calls, casts, and loop-carried block parameters are
rejected. Unsigned arithmetic needs a separately checked mathematical
result-width theorem before the instruction can contribute to later guards.
A later guard cannot justify overflow at an earlier instruction. Entry
parameter widths follow from their native unsigned representation and are
included as typed semantic premises.

### Canonical digest

Compute SHA-256 over the UTF-8 bytes of this compact JSON tuple.

```text
[schema_version,compiler_build_id,source_digest,entry_block,blocks,nodes]
```

Sort block and node records by increasing numeric ID. Preserve instruction,
successor, and operand array ordering. Block key order is id, nodes,
successors. Node key order is id, op, val_rep, args, subop, value,
effect_mask, deopt_anchor, guard_kind, elide. Use no whitespace between
tokens, decimal unsigned integers without leading zeros, lowercase Boolean
and null literals, and all fields explicitly present. Strings use JSON
escapes for quotes, backslashes, newline, carriage return, and tab.
Other U+0000 through U+001F controls use lowercase four-digit Unicode escapes.
All remaining Unicode scalar values are literal UTF-8, with no Unicode
normalization. The artifact_hash is the lowercase hexadecimal digest and
is excluded from the hashed tuple. CfgRequest::canonical_payload and
computed_hash implement this definition. The stdlib Python ctypes suite
independently seals the same structure, including Unicode and record reordering.

Unknown fields, duplicate object keys, missing fields, trailing JSON,
out-of-range numbers, duplicate IDs, dangling references, unplaced or multiply
placed nodes, unreachable blocks, invalid terminators, and entry backedges
are rejected. JSON input is limited to 4 MiB, graphs to 4096 blocks and
16384 nodes, and lowered scalar expressions to 65536 bytes.

### Dominance, effects, and proofs

Reachable blocks are traversed in reverse postorder. The iterative
Cooper-Harvey-Kennedy algorithm computes immediate dominators.
Every SSA operand must be defined earlier in its block or in a strictly
dominating block. Cyclic SSA and loop-carried values require invariant
proof support and currently fail closed.

For each internal guard, hypotheses can come only from entry guards or
previously verified candidate internal guards that dominate its instruction.
Internal guards with elide false remain executable and are skipped without
proof admission or use as hypotheses.
Per-block effect prefixes are built once in linear instruction work. A bounded
block dataflow index caches dirty-entry summaries for each source block. Guard
pairs then use constant-time prefix and summary lookups, including effects
that reach the target on later loop iterations. Reexecuting the premise
refreshes its validity. Any nonzero effect_mask invalidates that
premise. Native default-effect opcodes are also treated conservatively
even if their supplied mask is zero. Branch conditions introduce no
implicit path hypotheses. Entry guards always remain executable.
An internal guard that lacks a proved implication remains executable too.

Each implication starts from independent checked core-prelude environments.
The generated theorem contains only typed parameter-width premises and
eligible guard premises. Existing add_theorem_checked admission and
ClaimSet verification validate every accepted implication. Candidate
environments have zero axioms. Reference signatures use the existing
ClaimSet reference-goal mechanism. No kernel modules are changed.

The GuardDecision fields are schema_version, artifact_hash, compiler_build_id,
correspondence_tier, claimset_verified, elidable_internal_guard_ids,
rejected_guards, and diagnostics. Each rejection contains guard_id and reason.
The tier is native_compiler_artifact_bound. claimset_verified is true only
when the nonempty authorized set passed checked admission and ClaimSet.
Only explicitly requested, proved internal guards enter the sorted ID list.
Request-wide failure clears that list, including any earlier successful proof.

### Trusted caller and advisory Python boundary

A hash binds content and is not caller authentication. The native compiler
must construct this request from its own graph, verify schema/build/hash
receipt matching against its still-live artifact, require no diagnostics
and a true claimset_verified, and elide only returned internal guard IDs.
This interface does not establish source-to-IR equivalence or independently
authenticate compiler_build_id. The tier describes the native compiler
content-binding contract under those caller obligations.

The existing Python polyglot_verify API continues to return
guard_elision_authorized false for all caller-supplied source and JSON.
No Python advisory receipt is upgraded by this native endpoint.
python/tests/test_primir_cfg_cabi.py supplies a thin stdlib ctypes binding
for testing the native ABI and its buffer-ownership convention.

### Verification work budgets

Requests admit at most 16 candidate guard proofs and unsigned arithmetic
width proofs in total. Larger requests fail closed before prelude construction
or kernel work. Non-candidate internal guards do not consume proof work.
Hypothesis selection permits at most 1024 guard-pair checks per request,
deduplicates equivalent predicate text, and caps each hypothesis context at
32768 bytes. Effect indexing permits at most 262144 source-block dataflow
work units, measured as block_count times (block_count plus edge_count),
before allocating summaries. Any exceeded budget clears every authorization
and produces a diagnostic. These are conservative admission limits. The
64- and 96-candidate debug regressions exercise immediate budget denial,
while the 16-candidate boundary test exercises real kernel admission.
