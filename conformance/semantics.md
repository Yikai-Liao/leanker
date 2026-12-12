# Shared semantics

This document defines the behavioral, error/panic, and memory guarantees shared across all language implementations of leanker.

1. Every public operation produces output equivalent to the reference oracle across empty, boundary, adversarial, and randomized canary inputs.
2. Invalid inputs fail deterministically without undefined behavior, leaks, or partial corruption of caller-owned state.

## Incremental proof imports

An accepted NDJSON or packed base supplies the same environment and export IDs. An incremental batch becomes usable only after parsing, declaration checks, deferred body checks and policy checks all succeed. On any returned error, `ImporterSession::ingest_ndjson` discards the entire session, including previously accepted batches. Create a new session and reload the trusted base before retrying. The `serve` process reports that error and exits with status 1. A standalone `CHECK path` uses a fresh environment and leaves the incremental session unchanged.

## Claim audits

`ClaimSet` and `leanker audit` require a separately reviewed export and one or more named goals. Each goal in the reference is a safe theorem or an axiom stating a proposition. Such an axiom is a requirement. It is never imported into the candidate. Every candidate goal must be a checked safe theorem with the same universe arity and a definitionally equal proposition after positional universe renaming. Binder names and export IDs may differ.

Every other declaration in the reference pins the context. Its type, declaration kind, retained definition body and computation rules must agree structurally after renaming. Hidden opaque bodies and non-safe declarations cannot pin a context. Use a small self-contained reference. Extra verified helpers may appear in the candidate.

The audit rechecks each candidate in an empty declaration environment. It checks all imported axioms, including those used only in proofs. Each needs explicit permission and a declaration with the same type in the reference. Audits reject `sorryAx`. Policy paths name nonempty string components separated by dots. A numeric component or one containing a literal dot cannot match that spelling. Display strings are diagnostic only.

A successful audit covers the submitted statements in the checked environment. A caller must independently bind the reference and inputs to a reviewed program or artifact. No cached acceptance or theorem name alone supplies that binding.
