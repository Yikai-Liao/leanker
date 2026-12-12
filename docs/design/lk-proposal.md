# `lk` Architecture Proposal: Agent-Native Python Verification & `.olean` Compiler

**Status.** This document describes a target architecture. See [getting started](../guide/getting-started.md) for the current Rust library and CLI. A declaration has one editable source. Generated Python views of Lean modules and compiled views of Python modules follow the [claim audit contract](checked-claims.md).

## 1. Design Philosophy & Day-0 Scale Target

`leanker` (`import leanker as lk`, CLI `lk`) is a bidirectional Python-to-Lean-4 formal verification compiler and `.olean` engine. Forward compilation lowers pure Python mathematical definitions and theorems into Lean 4 Calculus of Inductive Constructions (CIC) kernel terms, verifies them inside a single `#![forbid(unsafe_code)]` Rust Trusted Computing Base (TCB), and emits standard binary `.olean` compacted regions; reverse lifting (`lk lift`) decompiles binary `.olean` modules back into statically typed `.pyi` stubs and structured Python `lk` source code.

`lk` is designed from Day 0 to scale from 10-line single-theorem RL tasks up to **800-module, 470,000-LOC multi-agent formalizations** (audited against the `805`-file / `477,151`-line `grh` and `796`-file / `112,854`-line `grh-compact` Generalized Riemann Hypothesis Lean 4 repositories).

Core design invariants:

1. **Single Safe Rust Crate (`rust/leanker`, `0` `crates.io` dependencies)**: Four internal subsystems (`kernel` TCB, `lang`, `solve`, `io`) live in one `#![forbid(unsafe_code)]` crate isolated by `policy.toml` AST boundaries (`kernel-tcb-isolation`). Only `rust/leanker-ffi` (`~91` SLOC C-ABI `cdylib`) contains `catch_unwind`-guarded FFI `unsafe` glue.
2. **Native Python Modules without Wrapper Ceremony**: Every `.py` file is already a lexical module (`ast.Module` / `types.ModuleType`). There is **no** `lk.Module()`, `lk.App()`, `@lk.opaque`, `@lk.lemma`, `@lk.func`, `lk.ensures`, or string-based `lk.olean("...")`. Project configuration (`toolchain`, `dependencies`, `permitted_axioms`) lives in `pyproject.toml` under `[tool.leanker]`.
3. **Lowercase Primitive Carriers vs `PascalCase` Structures**:
   - **All built-in scalar and container carriers are lowercase** (aligned with Python `builtins`, PEP 585, and NumPy/Triton dtypes): `int`, `bool`, `str`, `list[T]`, `tuple[A, B]`, `T | None`, `lk.nat`, `lk.rat`, `lk.real`, `lk.complex`, `lk.prop`, `lk.u8..u64`, `lk.i8..i64`, `lk.uint[W]`, `lk.sint[W]`, `lk.matrix[R, M, N]`.
   - **Composite mathematical structures use `PascalCase`**: `class S(lk.Structure):` (via PEP 681 `@dataclass_transform(frozen_default=True)`) for single-constructor dependent structures, and closed unions `Tree: TypeAlias = Leaf[T] | Branch[T]` (or `type Tree[T] = ...`) for multi-constructor recursive inductive types with native `# pyright: strict` `match/case` exhaustiveness.
4. **Extensible Stateless `@lk.theorem`**: Plain `def` compiles to `ConstantInfo::Def`; `@lk.theorem` (supporting both bare `@lk.theorem` and keyword metadata `@lk.theorem(*, title=..., equiv=..., export_name=..., tags=..., **meta)`) compiles to `ConstantInfo::Theorem` (`_name` marks private module-local theorems).
5. **100% Built-in Sealed Operators & `leanker.{init,mathlib}` `.pyi` Stubs**: Operators and `builtins`/`math`/`cmath` intrinsics have fixed CIC lowering rules with zero user operator overloading and zero silent IEEE-754 float aliasing (`import numpy` is rejected via `LK_SYN_NUMPY_IEEE754`). External `.olean` libraries are imported via standard Python imports (`from leanker.mathlib... import ...`) backed by generated `.pyi` stubs.

## 2. Lean 4 Surface Subtraction & 1-to-1 Concept Dictionary

`lk` preserves **100% of Lean 4's CIC verification kernel** (`Def`, `Theorem`, `Inductive/Constructor/Recursor`, `Axiom/Quot`) while removing **7 layers of Lean 4 surface complexity**:

1. **Tactic DSL (`by simp; rw; rcases; linarith; grind`)** -> replaced by forward Python control flow, explicit intermediate `assert` cuts, and certifying `solve::{egraph, ring, omega, bv}`.
2. **User syntax macros & operator overloading (`macro`, `notation`, `infix`)** -> replaced by 100% built-in sealed ASCII Python operators and `math` intrinsics.
3. **Global typeclass synthesis (`class`, `instance`, `[CommRing R]`)** -> replaced by built-in concrete carriers and explicit `lk.Structure` algebra records.
4. **Performance/unfolding annotations (`opaque`, `@[irreducible]`, `seal`, `[-simp]`)** -> replaced by solver demand-driven bounded fuel (`fuel = 1..=2`) and kernel height-ordered lazy `Regular(height)` reduction.
5. **Ambient mutable file scope (`section`, `variable`, `namespace`)** -> replaced by `.py` lexical modules and `lk.Structure` context bundles.
6. **Value-indexed dependent type-hint syntax (`Vector α (2*n+1)`)** -> replaced by pure carrier type hints paired with `lk.requires(...)`.
7. **Redundant synonyms (`lemma`, `abbrev`, `noncomputable def`, `have`, `calc`)** -> unified into `def`, `@lk.theorem`, and `assert`.

| Concept | Lean 4 Surface | Python `lk` Surface | `.olean` Kernel Target |
| :--- | :--- | :--- | :--- |
| Module / import | `import Foo.Bar` | `.py` file + `from foo.bar import ...` | `ModuleData` |
| Definition | `def` / `noncomputable def` | `def f(x: T) -> R:` | `ConstantInfo::Def` |
| Theorem (public / private) | `theorem` / `private theorem` | `@lk.theorem` `def thm(...):` (`_thm`) | `ConstantInfo::Theorem` |
| Mathematical structure | `structure` / `Subtype` | `class S(lk.Structure):` + `__post_init__` `lk.requires` | 1-ctor `InductiveVal` |
| Recursive inductive type | `inductive T \| c1 \| c2` | `lk.Structure` variants + `T: TypeAlias = C1 \| C2` | Multi-ctor `InductiveVal` |
| Hypothesis | `(h : P) -> Goal` | Leading `lk.requires(P)` | Negative-polarity `ForallE` |
| Intermediate cut / goal | `have : P` / `calc` / `: Goal` | Intermediate & concluding `assert P` | `LetE` cut + theorem `type` |
| Induction / case / contra | `induction` / `cases` / `by_contra` | `match/case` + recursion / `if/else` + `assert False` | `rec` / `casesOn` / `byCases` |
| Quantifiers & blueprint | `∀`, `∃`, `sorry` | `lk.forall`, `lk.exists(..., witness=w)`, `lk.admit()` | `ForallE`, `Exists`, `sorryAx` |

## 3. Crate Layout & Subsystems

```text
rust/
├── leanker/                  # #![forbid(unsafe_code)], 0 external crates.io deps
│   ├── src/
│   │   ├── {nat,level,expr,env,induct,tc,olean,import}.rs  # Kernel TCB & Arena Engine
│   │   ├── lang/             # Static Python AST parser, Pass-0 sigs, HM+bidir, ProofDag
│   │   ├── solve/            # Certifying egraph (fuel 1..=2), ring, omega, RadixTrie bv
│   │   ├── io/               # .olean writer, mangle, lift (.pyi/.py), equiv, workspace
│   │   ├── driver.rs         # Unified lang -> solve -> kernel -> io JSON/CLI pipeline
│   │   └── bin/{leanker,lk}.rs
└── leanker-ffi/              # ~91 SLOC C-ABI cdylib (lk_run_json_cmd, lk_free_buf)
python/
└── leanker/                  # Pure Python stdlib package (# pyright: strict, ctypes, loader)
```

## 4. Bidirectional `.olean <-> Python`, Large-Scale Incremental Builds & Agent API

1. **Toolchain & `.pyi` Stubs (`lk pull`)**: Downloads SHA-256-verified precompiled `.olean` bundles into `~/.cache/leanker/toolchains/<tag>/` and generates `leanker/{init,mathlib}/**/*.pyi` stubs in under 1 second using case-preserving reversible identifier escaping (`₀..₉ <-> __0..__9`, `' <-> __p`).
2. **3-Stage `.olean -> Python` Decompiler (`lk lift`, `io/lift.rs`)**: (1) Un-elaborates implicit/typeclass wrappers (`@HAdd.hAdd` -> `+`, `Real.cos` -> `math.cos`), structures, inductives, and theorem headers; (2) recovers `LetE`/`Exists`/`ite`/`rec` proof spines and invokes `solve` bottom-up to collapse multi-thousand-node tactic terms into minimal external theorem calls + `assert P`; (3) falls back to typed `lk.apply(...)` combinators for higher-order dependent motives.
3. **Incremental checks and audit** (`io/workspace.rs`). Reuse `iface_digest` to avoid downstream elaboration when only a theorem proof changes. Follow [the invalidation rules](checked-claims.md#incremental-reuse) for changes to proof dependencies, axioms, definitions and artifacts. `lk status` ranks `admit()` nodes by downstream reach. `lk impact` lists affected consumers. `lk audit` checks a separately supplied requirement against verified terms.
4. **Agent CLI & Python `CheckResult`**: `lk {pull, lift, lint, dag, impact, status, check, build, verify, audit}` pairs 1-to-1 with `lk.check(target) -> CheckResult` (`bool(res)`, `res.diagnostics` with concrete `omega`/`bv` counterexamples, `res.dag`, `res.equiv`, `res.to_ndjson()`, `res.export_olean(path)`) and `lk.verify(target)` (raising `lk.VerifyError` anchored to the exact failed `assert` line).
