# Roadmap

This page owns unfinished work. Current behavior belongs in the [getting-started guide](docs/guide/getting-started.md) and [conformance semantics](conformance/semantics.md).

1. Complete the `S0..S2` legacy quarantine retirement and meet the `<= 5,400` TCB SLOC target.
2. Add incremental interface caching for large proof workspaces. Independently replay exported artifacts with Lean or nanoda where supported.
3. Explore Rust MIR to LkIR translation and validated obligation generation. A static result must bind the selected Rust build and program to the complete checked claim inventory. Until then, runtime contracts are not static verification, and a proof artifact does not authorize removing a program guard.
