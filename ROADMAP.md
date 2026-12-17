# Roadmap

This page owns unfinished post-0.1 work. Current behavior belongs in the [getting-started guide](docs/guide/getting-started.md) and [conformance semantics](conformance/semantics.md).

Leanker 0.1.0 ships a Lean 4 kernel and CLI, Python C-ABI wheels, standalone export checking, claim audits, and dual-executable theorem verification. See the [getting-started guide](docs/guide/getting-started.md) and [semantics contract](conformance/semantics.md).

## 0.2 milestones

1. Complete the `S0..S2` legacy root-module quarantine retirement and meet the `<= 5,400` TCB SLOC target.
2. Emit binary `.olean` files directly from Python modules and add incremental `iface_digest` workspace caching for multi-hundred-module workspaces.
3. Translate polyglot host programs to `LkIR` and validate the translation.
