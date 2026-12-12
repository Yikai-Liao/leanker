# Benchmarking

Run the Foundry CLI from the repository root after `bun install`:

```sh
bun run --silent tools plan local
bun run --silent tools compare commit HEAD
bun run --silent tools compare peers --blocks 3
bun run --silent tools code HEAD --text
```

## Metric conventions

- **Statistical ratio (`timeRatio`)**: `T_candidate / T_reference` (`< 1.00` is faster; additive across pipeline stages under Amdahl's Law).
- **Relative speed (`speedup`)**: `T_reference / T_candidate` (`> 1.00×` is faster; exact reciprocal of `timeRatio`).
- **Physical units**: `GB/s` only for conserved byte streams (`unit = "bytes"`), `ns/item` for homogeneous element/allocation streams (`unit = "items"`), and whole-call latency (`ns` / `µs` / `ms`) for composite tasks (`unit = "calls"`).
- **Core Engine Production SLOC**: Tree-sitter AST comment/test-stripped, statement-normalized source lines tracked independently per language implementation.

## Proof checks

Each serial call checks a fresh, axiom-free NDJSON export. The first theorem proves `∀ P : Prop, P → P`. Each subsequent proof references the previous theorem. The seed selects the names and chain length within the advertised range. Both the buffered and streaming entry points must find every required name and return the exact declaration and constant counts with no axioms. The digest encodes those returned counts. The two paths share a kernel, so agreement cannot establish kernel soundness.

Foundry swaps the complete `rust/leanker/src` tree between revisions. Both builds use the same workspace dependencies and lockfile. Older manifests required sibling checkouts and an unpublished iterator API. Only the benchmark links [the compatibility adapter](../../bench/runtime/src/lib.rs) to type-check those historical sources. With one worker, the kernel checks bodies directly. These measurements say nothing about parallel scheduling or changes to dependency versions.
