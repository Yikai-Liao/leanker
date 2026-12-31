# Checked claims

An audit checks a candidate artifact against a separately reviewed reference. The reference is an independent specification, not a goal list supplied by the candidate or a result inferred from executing its source.

- Use `leanker::ClaimSet` for Rust callers and `lk audit --against REF --require NAME CANDIDATE` for shell callers. Supported formats are `.olean`, `.leanker`, and `.ndjson`. Reference and candidate may use different formats.
- A reference may use an axiom as a goal signature. A candidate must supply a safe checked theorem of a definitionally equal proposition. Reference goal signatures do not grant assumptions to the candidate.
- Audits pin non-goal declarations and check the types of permitted axioms, including proof-only assumptions. The default permits no candidate axioms. `sorryAx` is never an approved audit assumption.
- CLI and JSON audits can infer goals from the reference when `require` is absent or empty. The inferred set must be nonempty; imported `.olean` dependencies provide context, not inferred goals. Rust `ClaimSet` constructors take explicit goals.

`io::equiv` exposes separate reference comparisons: an NDJSON challenge cone audit and a strict `.olean` comparison with retained bodies. These are kernel-artifact comparisons, not source or build correspondence checks. In particular, definitional equality of proof terms under proof irrelevance does not imply identical terms or identical dependencies. Consult the [conformance specification](../../conformance/semantics.md) for the checked boundary.

The [Rust contract surface](../guide/getting-started.md#add-rust-contracts) runs assertions on concrete executions and does not emit static verification receipts. Future source verification needs a trusted pipeline to connect the selected build, program semantics, complete obligation inventory, and checked proof artifacts; see the [roadmap](../../ROADMAP.md).
