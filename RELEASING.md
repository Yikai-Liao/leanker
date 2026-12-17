# Releasing

## Version and tags

The 0.1.0 release uses synchronized package versions in `pyproject.toml`, `rust/leanker/Cargo.toml`, and `rust/leanker-ffi/Cargo.toml`. Release tags use `vX.Y.Z` for a coordinated release or `python/vX.Y.Z` for a Python-only release. The 0.1.0 coordinated tag is `v0.1.0`.

## Preflight

Before tagging:

1. Run `bun run --silent tools check`.
2. Build a wheel and source distribution in a clean virtual environment, outside the checkout. Install and exercise the prebuilt **wheel** without Rust or Lean installed; the wheel already contains the native library. Installing the **sdist** requires no repository checkout, but it compiles the bundled Rust workspace via Cargo as part of installation, so Cargo/Rust must be available.
3. Run negative controls that must reject invalid proofs, disallowed axioms, missing imports, and unsupported inputs.
4. Check the release versions and review the generated files.

## Tag and publish

Prepare `notes.md` with Markdown `#` headings, then create the annotated tag:

```sh
git tag -a v0.1.0 --cleanup=whitespace -F notes.md
```

The `.github/workflows/release.yml` workflow validates the release and publishes five-platform wheels, an sdist, native CLI archives, and `SHA256SUMS.txt` to a GitHub Release. PyPI Trusted Publishing is gated and runs only when its release conditions are met.
