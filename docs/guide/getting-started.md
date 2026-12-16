# Getting started

Leanker requires Python 3.12 or later. Install a wheel for your platform:

```sh
python -m pip install leanker
```

The wheel contains the native C-ABI library and has no Python runtime dependencies. Use `leanker.check` for interactive checks and `leanker.verify` for strict verification of supported sources. Proof authoring helpers are experimental; the Python API does not replace the Lean toolchain for compilation.

The supported export formats and trust boundary are defined by the shared [semantics](../../conformance/semantics.md).
