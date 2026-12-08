# `lk` Architecture Proposal: Agent-Native Python Verification & `.olean` Compiler

## 1. Design Philosophy & Day-0 Scale Target

`leanker` (`import leanker as lk`, CLI `lk`) is a bidirectional Python-to-Lean-4 formal verification compiler and `.olean` engine. Forward compilation lowers pure Python specifications and proofs into Lean 4 Calculus of Inductive Constructions (CIC) kernel terms, verifies them inside a single `#![forbid(unsafe_code)]` Rust Trusted Computing Base (TCB), and emits standard binary `.olean` compacted regions; reverse lifting (`lk lift`) decompiles binary `.olean` modules back into statically typed `.pyi` stubs and structured Python `lk` source code.

Unlike single-file proof eDSLs, `lk` is designed from Day 0 to scale from 10-line single-theorem RL tasks up to **800-module, 470,000-LOC multi-agent formalizations** (audited directly against the `805`-file / `477,151`-line `grh` and `796`-file / `112,854`-line `grh-compact` Generalized Riemann Hypothesis Lean 4 repositories).

Core design invariants:

1. **Single Safe Rust Crate (`rust/leanker`, `0` `crates.io` dependencies)**: Four internal subsystems (`src/kernel/`, `src/io/`, `src/lang/`, `src/solve/`) live in one `#![forbid(unsafe_code)]` crate isolated by `policy.toml` AST boundaries (`kernel-tcb-isolation`) and a private `Environment::add_decl` gatekeeper. A `~120`-SLOC C-ABI cdylib (`rust/leanker-ffi`) serves in-process Python calls, while the native `lk` CLI runs the static Rust pipeline directly without executing untrusted Python bytecode.
2. **Three-Role Visual Clarity (`def` vs `@lk.lemma` vs `@lk.theorem`)**:
   - **Computational & symbolic definitions** use plain undecorated `def` (`def rev(xs: list[T]) -> list[T]:` or `def zeta_zeros_on_line() -> lk.Prop:`), compiling to `ConstantInfo::Def` (or `@lk.opaque` sealed definitions).
   - **Auxiliary module-internal proofs** use `@lk.lemma`, compiling to private `ConstantInfo::Theorem` nodes in the proof DAG.
   - **Exported / target theorems** use `@lk.theorem` (optionally bound via `@lk.theorem(equiv="...")`), compiling to public `ConstantInfo::Theorem` declarations. Single-problem Agent files contain **one `@lk.theorem`** plus arbitrary `@lk.lemma` and `def` helpers.
3. **100% Standard Python Imports & Linter Compatibility (Zero `lk.olean("...")` String Opacity)**: External `.olean` packages (`Init`, `Std`, `Mathlib`, and compiled project modules) are exposed via auto-generated PEP 484 `.pyi` stub trees (`.lk_cache/stubs/`) and standard Python `from mathlib... import ...` imports, keeping `pyright`, `mypy`, `ruff`, VS Code Pylance, and Agent LSP/grep search 100% functional.
4. **100% Built-in Sealed Operators & Standard `math` Intrinsics**: Arithmetic, bitwise, comparison, and `builtins`/`math`/`cmath` mathematical operations have built-in sealed CIC lowering rules with zero user operator overloading and zero silent IEEE-754 floating-point divergence.

## 2. Crate Layout & TCB Isolation

```text
rust/
├── leanker/                  # #![forbid(unsafe_code)], 0 external crates.io deps
│   ├── src/
│   │   ├── kernel/           # TCB (~3,100 SLOC): nat, level, expr, env, tc, induct
│   │   ├── io/               # .olean reader/writer, lift (.py/.pyi), cache, cone, audit
│   │   ├── lang/             # Static Python AST parser, Pass-0 sigs, class sections, rec
│   │   ├── solve/            # Certifying egraph, ring, omega, opaque-free RadixTrie bv
│   │   └── bin/lk.rs         # Native CLI: lk {pull,lift,lint,dag,check,verify,build,status,impact,audit}
└── leanker-ffi/              # ~120 SLOC C-ABI cdylib (only crate allowing FFI unsafe)
python/
└── leanker/                  # Pure Python stdlib wrapper (<350 SLOC, ctypes + lazy MetaPathFinder)
```

## 3. Language Surface, `math` Intrinsics & Soundness Boundaries

### 3.1 Built-in Carriers & Type Polymorphism

- **Generics**: Supports both classic `T = TypeVar("T")` (compatible with Python 3.10+ and familiar across LLM corpora; used in generated `.pyi` stubs and `lk lift` output) and Python 3.12+ PEP 695 `def f[T](...)` syntax.
- **Carriers**:
  - Computable exact carriers: `int` (`Init.Int`, $\mathbb{Z}$), `lk.Nat` (`Init.Nat`, $\mathbb{N}$), `lk.Rat` ($\mathbb{Q}$), `lk.u8..u64` / `lk.i8..i64` / `lk.uint[W]` (`BitVec W`), `bool`, `str`, `list[T]`, `tuple[A, B]`, `T | None`.
  - Symbolic mathematical carriers: `lk.Real` ($\mathbb{R}$), `lk.Complex` ($\mathbb{C}$), `lk.Prop` (`Prop`), `lk.Matrix[R, M, N]` (`Matrix M N R`, supporting native Python `@` matrix multiplication and `.T` / `.H` transpose/adjoint). At Python runtime, `lk.Real` and `lk.Complex` raise `lk.NoncomputableError` rather than silently rounding to 53-bit IEEE-754 `float64`.

### 3.2 Sealed Operators, `math` / `cmath` Intrinsics & the `numpy` Boundary

- **Operators**: `+ - * // % / ** @ & | ^ ~ << >> == != < <= > >=` are 100% built-in and sealed. `int` `//` and `%` map strictly to floor division `Int.fdiv` / `Int.fmod` with `b != 0` proof obligations; `/` is restricted to fields (`Rat`, `Real`, `Complex`) with `b != 0`; `uW` arithmetic is checked by default with explicit `.wrapping_add` / `.wrapping_sub` / `.wrapping_mul`. `float` literals and `bool` arithmetic promotions (`True + 1`) are statically rejected.
- **Standard `builtins`, `math`, and `cmath` Intrinsics**:
  - Exact integer intrinsics (`abs`, `min`, `max`, `sum`, `len`, `math.gcd`, `math.lcm`, `math.factorial`, `math.comb`, `math.isqrt`) lower directly to verified `Nat`/`Int` definitions and execute identically in Python `pytest`.
  - Analytic intrinsics (`math.sin`, `math.cos`, `math.tan`, `math.exp`, `math.log`, `math.sqrt`, `math.pi`, `cmath.exp`) on `lk.Real` / `lk.Complex` lower directly to Mathlib's `Real.*` / `Complex.*` definitions so users write idiomatic `math.cos(x)` rather than qualified Mathlib wrapper calls.
- **Hard `numpy` Soundness Boundary**: `numpy` `float32`/`float64` (non-associative IEEE-754) and `int32`/`int64` (silent modular overflow) are **never** aliased to mathematical `lk.Real` or `int`. Unverified `import numpy` is statically rejected (`LK_SYN_NUMPY_IEEE754`) with guidance to use `math.*` on `lk.Real`/`int` or `lk.Matrix[R, M, N]` for exact linear algebra (reserving bit-precise IEEE-754 `lk.f32`/`lk.f64` as a distinct non-associative SMT carrier).

### 3.3 Proof Spine: `lk.requires` + `assert` (Zero `lk.ensures`)

`@lk.lemma` and `@lk.theorem` declarations follow a strict 3-zone spine: (1) optional leading `lk.requires(P)` hypotheses (forbidden inside branches or after `assert`), (2) pure single-assignment `let` bindings, lemma calls, intermediate `assert` cuts (forming linear `calc` chains), exhaustive `if/else` or `match/case` splits (including contradiction branches ending in `assert False`), and verified structural recursion, and (3) mandatory concluding top-level `assert <Goal>`.

## 4. Toolchain Acquisition, `.pyi` Stubgen & Reverse `.olean -> Python` Lifting (`lk pull` & `lk lift`)

### 4.1 Pinned Precompiled `.olean` Cache & `.pyi` Stub Generation (`lk pull`)

Mathlib4 merges dozens of PRs daily and publishes precompiled `.olean` archives aligned with monthly Lean 4 tags (e.g., `v4.35.0`). Projects pin a deterministic version in `pyproject.toml`:

```toml
[tool.leanker]
toolchain = "v4.35.0"
dependencies = ["mathlib@v4.35.0"]
src = ["src"]
```

Running `lk pull` downloads and SHA-256-verifies precompiled `Init`/`Std` and `Mathlib` `.olean` bundles into `~/.cache/leanker/toolchains/v4.35.0/` (without requiring `elan`, `lean`, or `lake`) and runs `io/lift.rs --mode=pyi` in under 1 second to emit `.lk_cache/stubs/{init,std,mathlib}/**/*.pyi`. Users write standard Python imports (`from mathlib.Analysis.SpecialFunctions.Trigonometric.Basic import cos_sq_add_sin_sq`), giving `pyright`, `mypy`, `ruff`, VS Code, and Coding Agents full static typechecking, unused-import linting, autocomplete, and `.pyi` grep discovery.

### 4.2 Reverse `.olean -> Python` Decompilation (`lk lift`, `io/lift.rs`)

Because compiled `.olean` files erase surface Lean 4 tactics (`simp`, `ring`, `linarith`, `grind`) into low-level CIC lambda terms, naive AST dumping produces unreadable `Eq.trans`/`congrArg` assembly. `io/lift.rs` implements a 3-stage semantic decompiler (`lk lift Foo.olean -o foo.py`):

1. **Un-elaboration & Signature Lifting (100% of `.olean` declarations)**: Strips implicit/typeclass arguments (`@HAdd.hAdd _ _ _ _ a b` -> `a + b`, `Real.cos x` -> `math.cos(x)`), maps single-constructor `InductiveVal` records to `@dataclass(frozen=True)` with `__post_init__` `lk.requires(...)` invariants and multi-constructor types to `@lk.inductive`, lifts explicit binders to `TypeVar` + typed parameters, and lowers negative-polarity `Prop` binders into `lk.requires(...)` + concluding `assert <Goal>`.
2. **Proof Spine Recovery & Solver Collapse**: Extracts high-level `LetE` / $\beta$-cut `have` bindings, `Exists.intro`/`elim` witnesses, `Classical.byCases` / `ite` / `Or.casesOn` branches, and `rec` structural induction into Python `let` bindings, `if/else`, `match/case`, and recursive lemma calls. Bottom-up **solver collapse** tests each intermediate `Prop` cut $P$ against `solve::{egraph, ring, omega, bv}`: whenever a 1,000-node tactic proof subterm is automatically dischargeable by `lk`'s solvers (or by calling the minimal referenced external lemmas `{L_1, ..., L_k}`), the entire subterm collapses into clean Python lemma calls + `assert P`.
3. **Exact Combinator Fallback & Round-Trip Equivalence Gate**: Higher-order dependent motives (such as category-theoretic sheaf descent or explicit dependent `Eq.rec` transports) that do not collapse to first-order `assert` cuts lower to explicit typed `lk.apply(...)` combinator expressions, ensuring every lifted `.py` file satisfies the verified round-trip invariant `.olean -> lk lift -> .py -> lk build -> .olean` under `lk audit`.

## 5. Large-Scale Multi-Module Workspace Architecture (800+ Files)

Empirical audit of `grh` (`805` files, `477,151` LOC, `18,140` theorems, `3,323` `variable` declarations, `403` `structure`s) and `grh-compact` (`796` files, `112,854` LOC, `6,220` theorems) motivates five first-class modularity mechanisms:

1. **Unified `structure` + `section` + `variable` via Frozen `@dataclass` Contexts**:
   A `@dataclass(frozen=True)` class with `lk.requires(...)` invariants inside `__post_init__(self)` compiles to a dependent Lean `structure`. Placing `@lk.lemma`, `@lk.theorem`, and `def` methods on that class automatically binds `self`'s fields and invariants as implicit CIC prefix binders $\forall (\text{self} : \text{Ctx}), \dots$, eliminating `grh`'s `3,323` ambient `variable` declarations while preserving standard Python lexical scoping and `self.` IDE autocomplete.
2. **`1 .py <-> 1 .olean` Incremental Separate Compilation (Two-Hash Rule)**:
   Every Python module `src/pkg/foo.py` compiles to `.lk_cache/olean/pkg/foo.olean` with two Merkle digests:
   - `iface_digest`: hashes data definitions, non-opaque `def` bodies, `@lk.opaque` signatures, and **`@lk.theorem`/`@lk.lemma` statements only** (exploiting CIC `Prop` proof irrelevance — proof bodies are excluded!).
   - `proof_digest`: `iface_digest` combined with all proof bodies in `foo.py`.
   Editing a proof body inside a deep leaf module imported by 320 downstream files leaves `iface_digest` unchanged and triggers **zero** downstream re-verifications.
3. **`@lk.opaque` Abstraction Firewalls**:
   Decorating complex definitions (such as `cusp_const` or `radical_elem`) with `@lk.opaque` seals their body from automatic kernel WHNF unfolding across downstream modules (matching Lean's `seal` / `@[irreducible]`), with explicit `lk.unfold(fn)` allowed only inside targeted specification lemmas.
4. **Explicit Algebraic Protocol Records over Global Typeclass Search**:
   While concrete carriers (`int`, `lk.Real`, `lk.u32`) use built-in sealed operators, abstract algebraic structures (`CommRing[R]`, `WeilSpace[E]`) are passed as explicit `@dataclass(frozen=True)` dictionary records (`R.add(a, b)`), avoiding global typeclass synthesis diamonds and coercion blowups.
5. **Top-Down Parallel Blueprint (`lk.admit()`) & Built-in `Comparator` Trust Gate (`lk audit`)**:
   - Stubbing unfinished lemmas with `lk.admit()` emits tracked `sorryAx` dependencies in `.olean`, allowing 10+ parallel Agents to verify high-level reductions (`star_inequality` -> `grh`) immediately while leaf modules are proved concurrently.
   - `[tool.leanker.challenge]` (compatible with MIT `comparator.json`) freezes `statements.py` (which may import only `init`/`mathlib`) and runs `lk audit` across the compiled `.olean` graph: visiting every shared DAG subterm pair structurally to verify target statement identity and certifying `axioms <= permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`) with zero `sorryAx`.

## 6. `.olean` Export, Equivalence Analysis & Agent CLI/Python Interface

### 6.1 Binary `.olean` Serialization & Three-Level `EquivReport`

`io/olean_writer.rs` interns `Name`, `Level`, and `Expr` DAG nodes into an 8-byte-aligned Lean 4 compacted-region `.olean` file loadable directly by `lean4` and `leanchecker`. Bound targets (`@lk.theorem(equiv="...")` or `--spec`) produce an `EquivReport` checking: (1) `stmt_alpha_eq` (canonicalized AST equality), (2) `stmt_def_eq` / `iff_verified` (kernel `is_def_eq` unfolding Mathlib typeclass wrappers + mutual implication synthesis), and (3) `axioms_subset` + deduplicated DAG node/depth/latency metrics.

### 6.2 Workspace & Single-File CLI (`lk`) + Python `CheckResult`

```bash
lk pull   [mathlib@v4.35.0]                     # Fetch precompiled .olean + generate .pyi stubs
lk lift   Foo.olean [-o foo.py] [--mode py|pyi] # Decompile .olean into Python proofs or .pyi stubs
lk lint   path/to/file_or_dir [--ndjson]        # <2 ms static syntax, carrier & spine lints
lk dag    target [--workspace] [--depth K]      # Module-level or theorem-level dependency DAG
lk impact path/to/file.py[::sym] [--ndjson]     # Downstream invalidation blast-radius preview
lk status [--ndjson]                            # Workspace admit() frontier ranked by reach
lk check  target [--ndjson]                     # Non-throwing check + bv/omega counterexamples
lk build  [-j 10] [--ndjson]                    # Incremental two-hash workspace .olean build
lk verify target [--spec ...] [--export-olean]  # Strict TCB verification + .olean emission
lk audit  [--config comparator.json] [--ndjson] # Sealed Statements vs Solution trust gate
```

In Python, `res = lk.check(target)` returns an immutable `CheckResult` supporting `bool(res)`, `res.diagnostics` (multi-stage machine codes + counterexamples + hints), `res.dag` (`format_tree()`, `to_ndjson()`, `to_mermaid()`), `res.equiv`, `res.to_ndjson()`, and `res.export_olean(path)`; `lk.verify(target)` wraps `lk.check(target)` and raises `lk.VerifyError(res)` with a native Python `file:line` traceback when `not res.ok`.
