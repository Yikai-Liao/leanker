# Checking the claim that a caller intended

**Current scope.** [`leanker audit`](../../conformance/semantics.md#claim-audits) checks separately supplied propositions and the pinned context. Per-root dependency evidence, cached trust summaries and binding to a deployed program remain proposals. The existing [checker](../guide/getting-started.md) checks the type of a submitted proof against its submitted declaration. A consumer also needs to know whether that declaration proves the statement it commissioned, about the artifact it actually used. Keep those decisions separate.

## One author per fact

| Fact | Authoritative input | Derived or independently checked |
|---|---|---|
| Declaration | One editable source per declaration, either a Python `lk` module or upstream Lean | Treat stubs, lifts and compiled modules as build products. Changing authoring languages requires an explicit handover and a checked round trip. |
| Data representation | The consumer's versioned schema and actual target layout | Generate readers and types for both sides. Compare generated layout facts with the compiled ABI. Reject unknown operations or missing fields. |
| Required behavior | A reviewed specification owned by the consumer, including its external assumptions | Generate the expected proposition from the pinned specification. Read the candidate proposition independently from the checked declarations. |
| Production algorithm | The implementation being verified | Inspect its inputs and actual outputs. The proof language need not implement the optimization, allocator or emitter a second time. |
| Proof | A proof term checked against the frozen requirement | Search tactics, agents and solvers may propose terms or hints. Only successful kernel checking can admit them. |

Keep expected behavior independent of the implementation. For example, deriving both a comparison and its reference from the same conversion routine would preserve the same rounding error in both. A change to an optimization must be checkable with the specification unchanged. Regenerating the expected statement from each candidate would defeat the audit.

## Extending the current audit

Extend the existing Rust and CLI audit to the [proposed Python surface](lk-proposal.md). NDJSON, packed exports and `.olean` imports feed the same kernel-level decision. Keep the current `--require` name filter for callers who need it.

| Input or result | Contract |
|---|---|
| Requirement | A separately reviewed manifest pins an elaborated proposition or a parameterized theorem, allowed axioms **with their types**, semantic definitions and supported scope. Store the expected term in a pinned environment. A digest identifies it for lookup. |
| Instance | For a claim about an actual output, the consumer supplies the original input, actual result, interpretation environment and immutable artifact identity. The consumer's independent decoder constructs the theorem arguments from these inputs. |
| Candidate | The checked declaration, proof and optional untrusted hints. The candidate cannot amend the manifest or supply an unchecked replacement for an instance argument. |
| Result | A verified result identifies the requirement, instance when applicable, scope, kernel version, actual dependency closure and axioms. A rejection identifies the failing declaration or comparison. Unsupported input, missing evidence and timeouts remain unverified. |

1. Resolve the expected declaration by structured Lean name. Keep string and numeric components distinct. A dotted display name is for diagnostics. Require a safe theorem with a checked body. Compare universe binders and the complete elaborated type up to binder renaming and kernel definitional equality under the pinned definitions. Reject a changed hypothesis or result even when the name matches. Never compare proof values to decide if their propositions match.
2. Bind the meaning of constants used by the statement. An unchanged surface type such as `Preserves input output` can hide a redefinition of `Preserves`. Pin all referenced definitions, inductive groups and computation rules. A candidate cannot shadow them. Keep evidence for explicitly accepted primitives and external assumptions visible.
3. Capture dependency edges from types and bodies during checking, before worker storage is released. The environment deliberately [drops theorem bodies](../../rust/leanker/src/syntax/theory_storage.rs). Publish those edges only after the entire import succeeds. Audit the transitive dependencies of each requested root, including helpers used only in proofs. Reject undeclared assumptions and admissions such as `sorryAx`. Preserve the stricter whole-environment policy if the caller also requests it.
4. Instantiate the pinned theorem with the **decoded subject**. Check the instance premises and the proof that the concrete validation succeeded. Comparing two metadata hashes cannot establish those premises. Return a result bound to that instance. If a decoder, importer or external checker is trusted, enumerate it in the result.

**Failure isolation.** Follow the [incremental import contract](../../conformance/semantics.md#incremental-proof-imports). A failed batch cannot contribute a declaration, dependency edge or successful cache entry. A future long-lived service can implement transactional snapshots if it can meet the same isolation guarantee.

## Incremental reuse

Separate the type information needed by downstream elaboration from the evidence needed by release consumers. Maintain dependency edges for both. Use structured, versioned encodings with explicit field lengths and stable binder indices. Arena offsets, temporary expression IDs and pretty-printed names are unsuitable identities.

| Change | Reuse and invalidation |
|---|---|
| New proof of the same theorem | Recheck the changed proof and reconstruct its dependencies. Reuse downstream typing work when its interface inputs are unchanged. Recompute affected trust summaries before reissuing results. A new axiom invalidates an old acceptance even when every type is unchanged. |
| Changed definition, reduction rule, theory version or kernel | Invalidate every dependent comparison and proof check whose assumptions may have changed. Start with a full recheck when dependency information is incomplete. |
| New compiled artifact or execution environment | Reuse applicable general theorems. Validate the new instance and bind execution evidence to that instance. |
| Changed requirement or axiom policy | Re-evaluate all affected results under the new requirement. Keep the preceding results associated with their original requirements. |

## Polyglot receipt boundaries

Polyglot receipts distinguish the contract theorem from entry-only width and internal-guard redundancy checks. Caller-supplied PrimIR is unauthenticated. Its `caller_supplied_primir_unauthenticated` tier never authorizes guard elision. The contract theorem may use extracted source requirements and entry guards. Width obligations and dominated internal guards use a separate proof boundary whose hypotheses are entry guards only. `ClaimSet` verification applies to each checked theorem batch, and a failed entry-only check produces a denial diagnostic. `theorem_name` identifies the last contract theorem, not a certificate for the other batches. `vc_sha256` covers the generated contract, width, and internal-guard theorem sources in that order, including the actual premises. `internal_guards_redundant` requires a nonempty internal batch and successful verification of every obligation. See [entry-only implications](polyglot-single-source-verification.md#entry-only-implications) for examples.

[V16's proposed verification architecture](https://github.com/Yikai-Liao/v16/blob/5d841d5daea0a8563f7eb36f697e05b8c593b8ef/docs/proposals/prim-architecture/semantic-verification.md) is a use case for [translation validation](https://xavierleroy.org/publi/validation-regalloc.pdf). The compiler chooses a transformation. A smaller validator checks its result. A generic soundness theorem has this shape.

```text
for every original input i, actual output o and untrusted hints h
    validate(i, o, h) = true  ->  Refines(i, o)
```

The consumer owns the semantics of `Refines`, the validator, and the link to its deployed artifact. leanker owns the generic term and dependency checks. If a native validator runs in place of the verified function, its own correspondence needs proof or an explicit trust assumption. A separately checked certificate can avoid trusting the search that found it.

* Capture the actual source, graphs before destruction, exit maps, installed bytes after fixups, metadata, target and generation. Include the source exception table and host ABI. Bind the proof and execution record to the same immutable compilation. Independent decoding must reconstruct the control flow and exit coordinates. A debug recompile supplies a different subject.
* For a store followed by a fault, keep the source obligation fixed. The [composition lemma](https://github.com/Yikai-Liao/v16/blob/5d841d5daea0a8563f7eb36f697e05b8c593b8ef/docs/proposals/prim-architecture/PostStore.lean) assumes a decoder and applies the same suffix on both sides. Separately check which continuation the actual decoded PC, event offset and pending error select. Move only the compiled resume position across the store. The changed event trace must fail the original claim.
* The scope of a sampled instance ends at that instance. To cover future outputs prove the generator correct, or prove the validator sound and enforce it before every publication. Prove that the checked bytes and metadata are precisely those installed, including changes between checking and execution.

The consumer can replace external search domain by domain. Start with transition and ownership lemmas. For arithmetic, bit vectors and explicit IEEE formats, require checked terms or certificates and independently replay counterexamples. An external solver's bare answer cannot establish a release claim. Keep unsupported domains visible.
