# Checked claims

An audit checks a candidate artifact against a separately reviewed reference. The reference is an independent specification, not a goal list supplied by the candidate or a result inferred from executing its source.

- Use `leanker::ClaimSet` for Rust callers and `lk audit --against REF --require NAME CANDIDATE` for shell callers. Supported formats are `.olean`, `.leanker`, and `.ndjson`. Reference and candidate may use different formats.
- A reference may use an axiom as a goal signature. A candidate must supply a safe checked theorem of a definitionally equal proposition. Reference goal signatures do not grant assumptions to the candidate.
- Audits pin non-goal declarations and check the types of permitted axioms, including proof-only assumptions. The default permits no candidate axioms. `sorryAx` is never an approved audit assumption.
- CLI and JSON audits can infer goals from the reference when `require` is absent or empty. The inferred set must be nonempty; imported `.olean` dependencies provide context, not inferred goals. Rust `ClaimSet` constructors take explicit goals.

## LkIR models

With `engine`, call `leanker::lkir::verify_lkir_module(&module)` for the zero-axiom core prelude, or `verify_lkir_module_with_base(env, allowed_axioms, &module)` for a trusted, previously checked prelude. Both reject `sorryAx`, unsafe or partial declarations, opaque constants and missing definition bodies, even for modules with no theorem goals. Existing LkIR arithmetic helpers must have the canonical types and bodies. The caller remains responsible for the underlying prelude and any allowed assumptions.

Supply functions in dependency order, with a unique name segment and exact site and exit sets. A `GapReceipt` records coverage and the live owners immediately before each return. It checks the supplied inventory, not whether a frontend omitted a path from both the model and the inventory. See [semantics](../../conformance/semantics.md#7-lkir-model-verification) for the supported operations and partial-function boundary.

For each total function `f`, the reference pins `LkIR.f` and the following goals:

- `ensures0`, `ensures1`, … in declaration order, then `refines` if supplied. All use the pure parameters and the function's preconditions. Refinement compares applications at the same arguments, not function terms.
- If there is neither a postcondition nor a refinement, `equation` pins the unconditional defining equation. This is not a functional specification.

Leave `proofs` empty for automatic search or supply one connected derivation per goal. Each step may use the goal's binders and must use every named earlier fact. Replay checks the local references in the synthesized term before substituting the earlier proofs. The candidate rebuilds the models without importing reference signatures as assumptions. The kernel checks the resulting proof terms and `ClaimSet` audits the candidate against the script-independent reference. The two passes share a translator; this does not establish translator correctness or independent source correspondence.

The SHA-256 digests identify ordered IR inputs. `claim_digest` excludes derivations; `iface_digest` includes them. The binary encoding uses distinct NUL-terminated `LkIR.claim.v2` and `LkIR.iface.v2` prefixes, byte tags, big-endian 64-bit lengths and IDs, and two words per 128-bit literal. Neither digest binds the base, generated proof terms or exported bytes. They are not the [artifact replay protocol](rust-surface-and-lkir.md#claim-and-coverage-evidence).

## Source correspondence

The [Rust contract surface](../guide/getting-started.md#add-rust-contracts) runs assertions on concrete executions and does not emit static verification receipts. Future source verification needs a trusted pipeline to connect the selected build, program semantics, complete obligation inventory, and checked proof artifacts; see the [roadmap](../../ROADMAP.md).
