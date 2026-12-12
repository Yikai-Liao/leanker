# Shared semantics

This document defines the behavioral, error/panic, and memory guarantees shared across all language implementations of leanker.

1. Every public operation produces output equivalent to the reference oracle across empty, boundary, adversarial, and randomized canary inputs.
2. Invalid inputs fail deterministically without undefined behavior, leaks, or partial corruption of caller-owned state.

## Incremental proof imports

An accepted NDJSON or packed base supplies the same environment and export IDs. An incremental batch becomes usable only after parsing, declaration checks, deferred body checks and policy checks all succeed. On any returned error, `ImporterSession::ingest_ndjson` discards the entire session, including previously accepted batches. Create a new session and reload the trusted base before retrying. The `serve` process reports that error and exits with status 1. A standalone `CHECK path` uses a fresh environment and leaves the incremental session unchanged.
