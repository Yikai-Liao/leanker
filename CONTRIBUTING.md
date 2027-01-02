# Contributing to leanker

## Validation

Keep tests focused on public contracts, safety/ownership invariants, and boundary conditions. Run `bun run --silent tools check` before committing. For Rust changes, also run `cargo test --workspace --all-targets` and `cargo test --workspace --doc`.

## Performance changes

Use the [paired benchmark and production SLOC gates](docs/development/benchmarking.md#pull-request-gates) to evaluate performance changes.

## Commit messages

Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) (`feat`, `fix`, `perf`, `refactor`, `docs`, `test`, `ci`, `build`) and sign off every commit (`git commit -s`).
