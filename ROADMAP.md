# Roadmap

This page owns milestones and their acceptance gates. See the [Rust surface and LkIR design](docs/design/rust-surface-and-lkir.md) for the architecture, and the [getting-started guide](docs/guide/getting-started.md) for current use.

## M1: Finish and harden the kernel

Complete the [S0-S2 P3 migration](docs/design/engine.md#paradigm-p3-migration). Retire the legacy quarantine, pass the boundary checks, and meet the [TCB SLOC budgets](policy.toml). Add rejection regressions for fixed soundness defects and run the checked-admission and conformance suites.

## M2: Standard artifacts and the verification narrow waist

[Slice B](docs/design/checked-claims.md#lkir-models) checks typed LkIR models in memory. Complete bidirectional `.olean` interoperability with standard binary export (Slice A) and connect the checked models to that exporter. Check representative Mathlib imports, including typed computable and symbolic bindings. Export an LkIR fixture, reopen the archive to check declaration and digest parity, and replay it with all three engines named in the [design](docs/design/rust-surface-and-lkir.md#five-axioms). Reject mismatches and unapproved assumptions. This gate does not require a Rust frontend.

## M3: Verify the first real Rust library

Build `cargo-lk` to lower the selected Rust build's MIR to LkIR. Verify a real library entry point, starting with a `tessera-order` signed radix-key codec. Bind the result to that build and its independently enumerated obligations, exercise the [negative controls](docs/design/rust-surface-and-lkir.md#claim-and-coverage-evidence), and replay the real export. Persist verified interfaces across processes: demonstrate reuse on an unchanged second run and invalidate affected entries after a dependency change.

## M4: Add thin frontends for other languages

Add C/C++20, Python, and TypeScript frontends behind the same LkIR boundary. For each frontend, check a real host program through the existing admission and replay path and reject an unsupported operation without extending the kernel.
