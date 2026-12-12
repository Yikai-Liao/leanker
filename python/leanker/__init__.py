# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Orthogonal 21-primitive Python 3.12+ verification & `.olean`/NDJSON SDK (`import leanker as lk`)."""

from __future__ import annotations

from collections.abc import Sequence
from contextlib import AbstractContextManager
import ctypes
from importlib.abc import Loader, MetaPathFinder
from importlib.machinery import ModuleSpec
import json
import os
from pathlib import Path
import sys
from types import ModuleType, TracebackType
from typing import Any, Callable, Generic, TypeAlias, TypeVar

from . import env as env
from .env import Sym, make_subpackage

T = TypeVar("T")

# 1. Core universe & primitive type carriers (domain types live in `leanker.env`).
Prop: TypeAlias = Any
Type: TypeAlias = Any
Nat: TypeAlias = Any
Int: TypeAlias = Any


class Impl(Generic[T]):
    """Implicit binder `{x : T}` parameter marker."""


class StrictImpl(Generic[T]):
    """Strict-implicit binder `{{x : T}}` parameter marker."""


class Inst(Generic[T]):
    """Instance-implicit binder `[inst : T]` parameter marker."""


# Lowercase compatibility aliases for existing kernel roundtrip tests.
implicit = Impl
strict_implicit = StrictImpl
inst = Inst
nat: Any = Sym("Nat")
int_: Any = Sym("Int")
rat: Any = Sym("Rat")
real: Any = Sym("Real")
complex: Any = Sym("Complex")


class Struct:
    """Restricted base class for single-constructor Lean 4 inductive records (`class S(lk.Struct):`)."""

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        _ = (args, kwargs)


Structure = Struct


def prop(
    fn: Callable[..., Any] | None = None,
    *,
    export_name: str | None = None,
    levels: list[str] | None = None,
) -> Any:
    """Marks a Python function as a closed `Pi` proposition definition (`ConstantInfo::Def` of type `Prop`)."""
    _ = (export_name, levels)
    if fn is not None:
        return fn

    def _wrap(f: Callable[..., Any]) -> Callable[..., Any]:
        return f

    return _wrap


def theorem(
    fn: Callable[..., Any] | None = None,
    *,
    implements: Any = None,
    export_name: str | None = None,
    levels: list[str] | None = None,
    **meta: Any,
) -> Any:
    """Marks a Python function as a verified Lean 4 `ConstantInfo::Theorem`."""
    _ = (implements, export_name, levels, meta)
    if fn is not None:
        return fn

    def _wrap(f: Callable[..., Any]) -> Callable[..., Any]:
        return f

    return _wrap


def axiom(
    fn: Callable[..., Any] | None = None,
    *,
    export_name: str | None = None,
    levels: list[str] | None = None,
) -> Any:
    """Declares an explicit axiom (tracked in `const_axiom_masks` and gated by comparator audits)."""
    _ = (export_name, levels)
    if fn is not None:
        return fn

    def _wrap(f: Callable[..., Any]) -> Callable[..., Any]:
        return f

    return _wrap


def param(
    ty: Any,
    *,
    inst: bool = False,
    implicit: bool = False,
    strict_implicit: bool = False,
) -> Any:
    """Binds a sequential dependent telescope parameter (`Default`, `Inst`, `Impl`, or `StrictImpl`)."""
    _ = (ty, inst, implicit, strict_implicit)
    return Sym("param")


def requires(*hyps: Any, **named_hyps: Any) -> None:
    """Appends negative-polarity `ForallE` hypotheses at the current position in the telescope."""
    _ = (hyps, named_hyps)


def forall(
    dom: Any,
    body: Callable[[Any], Any],
    *,
    inst: bool = False,
    implicit: bool = False,
) -> Any:
    """Universal / dependent `Pi` quantifier expression."""
    _ = (dom, body, inst, implicit)
    return Sym("Prop")


def exists(dom: Any, body: Callable[[Any], Any]) -> Any:
    """Existential quantifier `@Exists.{u}(dom, lambda x: body)`."""
    _ = (dom, body)
    return Sym("Prop")


def implies(p: Any, q: Any) -> Any:
    """Non-dependent implication `P -> Q`."""
    _ = (p, q)
    return Sym("Prop")


class _UsingScope(AbstractContextManager[None]):
    def __init__(self, dicts: tuple[Any, ...]) -> None:
        self._dicts = dicts

    def __enter__(self) -> None:
        return None

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc: BaseException | None,
        tb: TracebackType | None,
    ) -> None:
        _ = (exc_type, exc, tb)


def using(*dicts: Any) -> AbstractContextManager[None]:
    """Lexically activates explicit algebraic/typeclass instance dictionaries inside a `with` block."""
    return _UsingScope(dicts)


# 2. Certifying proof solvers & interactive exploration hole.
def refl() -> Any:
    """Certifying `@Eq.refl` proof term checked via `TypeChecker::is_def_eq`."""
    return Sym("refl")


def simp(*lemmas: Any) -> Any:
    """Certifying congruence-closure & rewrite proof term over scoped hypotheses and explicit lemmas."""
    _ = lemmas
    return Sym("simp")


def ring() -> Any:
    """Certifying commutative-ring / semiring polynomial normalization proof term."""
    return Sym("ring")


def linarith(*hyps: Any) -> Any:
    """Certifying linear arithmetic Farkas elimination proof term."""
    _ = hyps
    return Sym("linarith")


def todo(msg: str = "") -> Any:
    """Interactive proof hole: reports local context & goal in `lk.check`, rejected in `lk.verify`."""
    _ = msg
    return Sym("todo")


# 3. Low-level CIC kernel escape hatches (`lk._raw.*`, with root delegates for lifted IR).
class _RawNamespace:
    """Direct 1-to-1 CIC kernel constructors used by lossless fallback decompilation."""

    def def_decl(
        self,
        fn: Callable[..., Any] | None = None,
        *,
        export_name: str | None = None,
        levels: list[str] | None = None,
        reducibility: int | str | None = None,
    ) -> Any:
        _ = (export_name, levels, reducibility)
        if fn is not None:
            return fn

        def _wrap(f: Callable[..., Any]) -> Any:
            return f

        return _wrap

    def goal_type(self, ty: Any) -> None:
        _ = ty

    def bvar(self, idx: int) -> Any:
        _ = idx
        return Sym("bvar")

    def fvar(self, fid: int) -> Any:
        _ = fid
        return Sym("fvar")

    def sort(self, lvl: Any) -> Any:
        _ = lvl
        return Sym("sort")

    def lzero(self) -> int:
        return 0

    def lsucc(self, base: Any, k: int = 1) -> int:
        _ = (base, k)
        return 0

    def lmax(self, a: Any, b: Any) -> int:
        _ = (a, b)
        return 0

    def limax(self, a: Any, b: Any) -> int:
        _ = (a, b)
        return 0

    def lparam(self, name: str) -> str:
        return name

    def const(self, name: str, levels: list[Any] | None = None) -> Any:
        _ = levels
        return Sym(name)

    def app(self, *args: Any) -> Any:
        _ = args
        return Sym("app")

    def proj(self, struct_name: str, idx: int, val: Any) -> Any:
        _ = (struct_name, idx, val)
        return Sym("proj")

    def lam(self, *args: Any) -> Any:
        _ = args
        return Sym("lam")

    def pi(self, *args: Any) -> Any:
        _ = args
        return Sym("pi")

    def let_(self, *args: Any) -> Any:
        _ = args
        return Sym("let")

    def raw_lam(self, name: str, bi: str, dom: Any, body: Any) -> Any:
        _ = (name, bi, dom, body)
        return Sym("raw_lam")

    def raw_pi(self, name: str, bi: str, dom: Any, body: Any) -> Any:
        _ = (name, bi, dom, body)
        return Sym("raw_pi")

    def raw_let(self, name: str, ty: Any, val: Any, body: Any) -> Any:
        _ = (name, ty, val, body)
        return Sym("raw_let")

    def nat_lit(self, val: int | str) -> Any:
        _ = val
        return nat

    def str_lit(self, val: str) -> Any:
        _ = val
        return Sym("str")


_raw = _RawNamespace()
def_decl = _raw.def_decl
goal_type = _raw.goal_type
bvar = _raw.bvar
fvar = _raw.fvar
sort = _raw.sort
lsucc = _raw.lsucc
lmax = _raw.lmax
limax = _raw.limax
const = _raw.const
app = _raw.app
proj = _raw.proj
lam = _raw.lam
pi = _raw.pi
let_ = _raw.let_
raw_lam = _raw.raw_lam
raw_pi = _raw.raw_pi
raw_let = _raw.raw_let
nat_lit = _raw.nat_lit
str_lit = _raw.str_lit


def forall_implicit(dom: Any, body: Callable[[Any], Any]) -> Any:
    return forall(dom, body, implicit=True)


def forall_inst(dom: Any, body: Callable[[Any], Any]) -> Any:
    return forall(dom, body, inst=True)


def lam_implicit(dom: Any, body: Callable[[Any], Any]) -> Any:
    _ = (dom, body)
    return Sym("lam_implicit")


def lam_inst(dom: Any, body: Callable[[Any], Any]) -> Any:
    _ = (dom, body)
    return Sym("lam_inst")


# 4. Runtime `from leanker.env.<Namespace> import <Const>` loader.
class _EnvLoader(Loader):
    def __init__(self, prefix: str) -> None:
        self._prefix = prefix

    def create_module(self, spec: ModuleSpec) -> ModuleType:
        return make_subpackage(spec.name, self._prefix)

    def exec_module(self, module: ModuleType) -> None:
        _ = module


class _EnvFinder(MetaPathFinder):
    def find_spec(
        self,
        fullname: str,
        path: Any,
        target: ModuleType | None = None,
    ) -> ModuleSpec | None:
        _ = (path, target)
        if fullname.startswith("leanker.env."):
            prefix = fullname[len("leanker.env.") :]
            return ModuleSpec(fullname, _EnvLoader(prefix), is_package=True)
        return None


if not any(isinstance(f, _EnvFinder) for f in sys.meta_path):
    sys.meta_path.append(_EnvFinder())


# 5. C-ABI driver (`check`, `verify`, `lift`, `stubgen`).
class VerifyError(RuntimeError):
    """Raised when `leanker` kernel verification or equivalence auditing fails."""


def _find_cdylib() -> Path:
    env_override = os.environ.get("LEANKER_FFI_LIB")
    if env_override:
        return Path(env_override)
    ext = ".dylib" if sys.platform == "darwin" else ".so"
    repo_root = Path(__file__).resolve().parents[2]
    for profile in ("release", "debug"):
        cand = repo_root / "target" / profile / f"libleanker_ffi{ext}"
        if cand.exists():
            return cand
    raise FileNotFoundError(
        "libleanker_ffi shared library not found; build with `cargo build --release -p leanker-ffi`"
    )


_lib_cache: list[ctypes.CDLL] = []


def _get_lib() -> ctypes.CDLL:
    if not _lib_cache:
        lib = ctypes.CDLL(str(_find_cdylib()))
        lib.lk_run_json_cmd.argtypes = [
            ctypes.c_char_p,
            ctypes.c_size_t,
            ctypes.POINTER(ctypes.c_size_t),
        ]
        lib.lk_run_json_cmd.restype = ctypes.c_void_p
        lib.lk_free_buf.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
        lib.lk_free_buf.restype = None
        _lib_cache.append(lib)
    return _lib_cache[0]


def run_cmd(payload: dict[str, Any]) -> dict[str, Any]:
    """Executes a JSON command in the Rust `leanker` driver via C-ABI FFI."""
    raw_req = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    lib = _get_lib()
    out_len = ctypes.c_size_t(0)
    ptr = lib.lk_run_json_cmd(raw_req, len(raw_req), ctypes.byref(out_len))
    if not ptr:
        raise VerifyError("lk_run_json_cmd returned null buffer")
    try:
        resp_bytes = ctypes.string_at(ptr, out_len.value)
    finally:
        lib.lk_free_buf(ptr, out_len.value)
    res: dict[str, Any] = json.loads(resp_bytes.decode("utf-8"))
    return res


def check(
    sources: Sequence[str | Path] | None = None,
    *,
    inline_sources: Sequence[str] | None = None,
    foundation_ndjson: str | Path | None = None,
    withhold: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Fast interactive session check on `O(1)` `fork_overlay()`; inspects `lk.todo()` goals without failing."""
    req: dict[str, Any] = {"cmd": "check"}
    if sources:
        req["sources"] = [str(p) for p in sources]
    if inline_sources:
        req["inline_sources"] = list(inline_sources)
    if foundation_ndjson is not None:
        req["foundation_ndjson"] = str(foundation_ndjson)
    if withhold:
        req["withhold"] = list(withhold)
    return run_cmd(req)


def verify(
    sources: Sequence[str | Path],
    *,
    foundation_ndjson: str | Path | None = None,
    withhold: Sequence[str] | None = None,
    lift_targets: Sequence[str] | None = None,
    lift_out_path: str | Path | None = None,
    challenge_ndjson: str | Path | None = None,
    comparator_json: str | Path | None = None,
    oracle_oleans: Sequence[str | Path] | None = None,
    check_withheld_equiv: bool = False,
) -> dict[str, Any]:
    """Strict kernel verification rejecting all `lk.todo()` holes and running `.olean` + comparator audits."""
    req: dict[str, Any] = {"cmd": "verify", "sources": [str(p) for p in sources]}
    if foundation_ndjson is not None:
        req["foundation_ndjson"] = str(foundation_ndjson)
    if withhold:
        req["withhold"] = list(withhold)
    if lift_targets:
        req["lift_targets"] = list(lift_targets)
    if lift_out_path is not None:
        req["lift_out_path"] = str(lift_out_path)
    if challenge_ndjson is not None:
        req["challenge_ndjson"] = str(challenge_ndjson)
    if comparator_json is not None:
        req["comparator_json"] = str(comparator_json)
    if oracle_oleans:
        req["oracle_oleans"] = [str(p) for p in oracle_oleans]
    if check_withheld_equiv:
        req["check_withheld_equiv"] = True
    res = run_cmd(req)
    if not res.get("ok", False):
        raise VerifyError(json.dumps(res, indent=2, ensure_ascii=False))
    return res


def lift(
    foundation_ndjson: str | Path,
    lift_targets: Sequence[str],
    lift_out_path: str | Path,
) -> dict[str, Any]:
    """Decompiles target constants from NDJSON into resugared Python 3.12+ `lk` source."""
    res = run_cmd(
        {
            "cmd": "lift",
            "foundation_ndjson": str(foundation_ndjson),
            "withhold": list(lift_targets),
            "lift_targets": list(lift_targets),
            "lift_out_path": str(lift_out_path),
        }
    )
    if not res.get("ok", False):
        raise VerifyError(json.dumps(res, indent=2, ensure_ascii=False))
    return res


def stubgen(
    foundation_ndjson: str | Path,
    out_pyi_path: str | Path,
    *,
    targets: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Generates `# pyright: strict`-compatible `.pyi` declaration stubs directly from `DeclSigMeta`."""
    req: dict[str, Any] = {
        "cmd": "stubgen",
        "foundation_ndjson": str(foundation_ndjson),
        "lift_out_path": str(out_pyi_path),
    }
    if targets:
        req["lift_targets"] = list(targets)
    res = run_cmd(req)
    if not res.get("ok", False):
        raise VerifyError(json.dumps(res, indent=2, ensure_ascii=False))
    return res
