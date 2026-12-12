# Engine reference

This document owns the internal vocabulary, module boundaries, and invariants of leanker.

## Knowledge boundaries

| Owner | Complete responsibility | Consumers need to know |
|---|---|---|
| Core engine (`<lang>/...`) | Representations, SIMD/parallel primitives, and safety invariants | Complete operations and documented bounds |
| Public adapters | Idiomatic language entry points and input validation | Public types and error/panic contracts |
| `conformance/` & `bench/` | Cross-language golden vectors, differential oracles, and paired workers | Public APIs only |

## Independent claim checks

The importers run the same policy after all bodies check. The audit keeps the checked reference immutable. Each candidate starts with the reference's interned names, levels and expressions, but fresh export ID tables, declarations, primitive verification flags and well-formedness caches. This gives both inputs a common syntax representation without making reference axioms available to candidate proofs. Recheck every candidate against the [audit contract](../../conformance/semantics.md#claim-audits).
