# Roadmap

This page tracks unfinished work and explicit acceptance criteria. Current behavior belongs in [`docs/guide/getting-started.md`](docs/guide/getting-started.md), [`docs/design/engine.md`](docs/design/engine.md), and [`conformance/semantics.md`](conformance/semantics.md).

## Python 0.1

The Python package provides a C-ABI interface for checking and verifying exports. Wheel support depends on platform and is built from the Rust workspace; proof authoring and proof search remain experimental. See the [getting-started guide](docs/guide/getting-started.md).

1. **First wheel candidate.** Build a wheel from a clean checkout with pinned dependencies. Provide typed `check` and `verify` entry points over the same checker, with explicit worker and axiom policies. Distinguish a rejected proof, unsupported format, missing import and operational failure. Test installation outside the repository without a Rust or Lean installation for standalone exports.
2. **Public 0.1.** Publish the supported Python, OS, ISA, input format and Lean toolchain matrix. Exercise each advertised wheel on a clean runner. Compare accepted and rejected exports against a pinned upstream Lean toolchain and the CLI, including malformed inputs, imports, failed sessions and multi-worker checks. Document the trust boundary and verify that the installed example succeeds and its negative control fails. Rehearse a clean install of the exact candidate wheel before publishing.
3. **First audited consumer.** Extend [statement audits](conformance/semantics.md#claim-audits) to [artifact binding and dependency evidence](docs/design/checked-claims.md). Require a fixed proposition to reject a same-name substitution, a changed definition, a new unauthorized axiom behind an unchanged interface, a stale execution record and a swapped compilation. Verify that a different valid proof under the same policy can still pass. Make no claim of application correctness from a name-only check.
4. **Authoring.** Demonstrate a single-source Python theorem, a rejected variant with a replayable counterexample, and rechecking of the compiled term in upstream Lean. Expand certifying search only after the corresponding domain passes independent checks.
