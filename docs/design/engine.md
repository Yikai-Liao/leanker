# Engine reference

This document owns the internal vocabulary, module boundaries, and invariants of leanker.

## Knowledge boundaries

| Owner | Complete responsibility | Consumers need to know |
|---|---|---|
| Core engine (`<lang>/...`) | Representations, SIMD/parallel primitives, and safety invariants | Complete operations and documented bounds |
| Public adapters | Idiomatic language entry points and input validation | Public types and error/panic contracts |
| `conformance/` & `bench/` | Cross-language golden vectors, differential oracles, and paired workers | Public APIs only |
