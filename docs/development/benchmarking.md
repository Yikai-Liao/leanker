# Benchmarking

Run the Foundry CLI from the repository root after `bun install`:

```sh
bun run --silent tools plan local
bun run --silent tools compare commit HEAD
bun run --silent tools compare peers --blocks 3
bun run --silent tools code HEAD --text
```

## Metric conventions

- **Statistical ratio (`timeRatio`)**: `T_candidate / T_reference` (`< 1.00` means a lower measured time; see the gate below for a verdict).
- **Relative speed (`speedup`)**: `T_reference / T_candidate` (`> 1.00×` is faster; exact reciprocal of `timeRatio`).
- **Physical units**: `GB/s` only for conserved byte streams (`unit = "bytes"`), `ns/item` for homogeneous element or allocation streams (`unit = "items"`), and whole-call latency (`ns` / `µs` / `ms`) for composite tasks (`unit = "calls"`). Use `unit = "ops"` for counted kernel operations. In the [benchmark catalog](../../bench/catalog.toml), `kernel_def_eq_whnf` counts one operation per definitional-equality check, not per worker call.

## Pull request gates

Foundry's paired A/B report calls the candidate faster or slower only when the confidence interval for the median time ratio lies wholly below `0.95` or above `1.05`, respectively. The interval uses a 99% binomial calculation (a normal approximation above 500 pairs).

Review Core Engine Production SLOC alongside the timing result. Foundry counts statement-normalized production lines from the Rust syntax tree, excluding comments and tests. [`policy.toml`](../../policy.toml) owns the counting scope and budgets.
