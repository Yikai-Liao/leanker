# Releasing

The Rust package and proc-macro versions live in `rust/leanker/Cargo.toml` and `rust/leanker-macros/Cargo.toml`. Keep them in sync. Native releases use annotated `vX.Y.Z` tags matching these versions.

The initial native-only `0.1.0` cut ships native binaries and the Rust crate surface only, with no Python wheels, source distribution, or C ABI.

## Preflight

1. Run `bun run --silent tools check` and the Rust checks in [CI](.github/workflows/ci.yml).
2. Build both release binaries with `cargo build --release --locked -p leanker --bins` and check their version and help output.
3. Rehearse the [Release workflow](.github/workflows/release.yml) with `workflow_dispatch`. Review the five native archives and the proof acceptance and rejection smoke results on each target. A rehearsal does not publish a release.

## Tag and publish

Prepare `notes.md` with Markdown headings and create an annotated tag matching the package version:

```sh
git tag -a v0.1.0 --cleanup=whitespace -F notes.md
```

The tag workflow validates the version and notes, then publishes the `leanker` and `lk` native archives and `SHA256SUMS.txt` to a GitHub Release. The supported targets are Linux x86_64/AArch64, macOS x86_64/AArch64, and Windows x86_64.
