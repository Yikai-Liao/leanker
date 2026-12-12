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
