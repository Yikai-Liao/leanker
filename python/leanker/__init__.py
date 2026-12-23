# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Leanker SDK: executable mathematical carriers and the stable engine adapter."""

from __future__ import annotations

import ctypes
import json
import os
import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path

from .carriers import (
    U64,
    BitVec,
    Complex,
    DomainMeta,
    Fin,
    Finset,
    FinVal,
    Formula,
    Int,
    Map,
    Nat,
    Proof,
    Prop,
    Rat,
    Real,
    Struct,
    WitnessedProp,
    finite_horizon,
)
from .polyglot import polyglot_verify
from .proof import (
    calc,
    decide,
    double_count,
    ensures,
    exists,
    finset,
    floor,
    forall,
    given,
    have,
    iff,
    implies,
    induct,
    linear,
    monus,
    nlinear,
    obtain,
    omega,
    prod,
    qed,
    refl,
    ring,
    simp,
    sum,
    sum_,
    theorem,
    todo,
)

type JsonValue = (
    None | bool | int | float | str | Sequence[JsonValue] | Mapping[str, JsonValue]
)
type JsonObject = dict[str, JsonValue]


__version__ = "0.1.0"

__all__ = [
    "__version__",
    "U64",
    "BitVec",
    "CheckReport",
    "ClaimSet",
    "Complex",
    "DomainMeta",
    "EngineInternalError",
    "Fin",
    "FinVal",
    "Finset",
    "Formula",
    "WitnessedProp",
    "finite_horizon",
    "CounterexampleError",
    "GoalHole",
    "Int",
    "LeankerError",
    "Map",
    "MissingImportError",
    "Nat",
    "PolicyViolationError",
    "Proof",
    "ProofRejectedError",
    "Prop",
    "Rat",
    "Real",
    "Session",
    "Struct",
    "UnsupportedFormatError",
    "VectorReport",
    "VerificationReport",
    "VerifyError",
    "calc",
    "check",
    "decide",
    "double_count",
    "ensures",
    "exists",
    "finset",
    "floor",
    "forall",
    "given",
    "have",
    "iff",
    "implies",
    "induct",
    "linear",
    "monus",
    "nlinear",
    "obtain",
    "omega",
    "polyglot_verify",
    "prod",
    "qed",
    "refl",
    "ring",
    "run_cmd",
    "simp",
    "sum",
    "sum_",
    "theorem",
    "todo",
    "verify",
    "verify_vectors",
]


class LeankerError(RuntimeError):
    pass


class CounterexampleError(LeankerError, AssertionError):
    def __init__(self, message: str, *, counterexample: Mapping[str, object]) -> None:
        super().__init__(message)
        self.counterexample = counterexample


class VerifyError(LeankerError):
    pass


class ProofRejectedError(VerifyError):
    pass


class PolicyViolationError(VerifyError):
    pass


class UnsupportedFormatError(VerifyError):
    pass


class MissingImportError(VerifyError):
    pass


class EngineInternalError(VerifyError):
    pass


_ERROR_TYPES: dict[str, type[LeankerError]] = {
    "proof_rejected": ProofRejectedError,
    "policy_violation": PolicyViolationError,
    "unsupported_format": UnsupportedFormatError,
    "missing_import": MissingImportError,
    "engine_internal": EngineInternalError,
}


@dataclass(frozen=True)
class GoalHole:
    line: int
    col: int
    message: str
    goal_type: str = ""
    context: tuple[str, ...] = ()


@dataclass(frozen=True)
class CheckReport:
    constants: int = 0
    declarations: tuple[str, ...] = ()
    holes: tuple[GoalHole, ...] = ()
    raw: JsonObject = field(default_factory=dict)


@dataclass(frozen=True)
class VerificationReport:
    constants: int = 0
    declarations: tuple[str, ...] = ()
    axioms: tuple[str, ...] = ()
    elapsed_ms: float = 0.0
    raw: JsonObject = field(default_factory=dict)


@dataclass(frozen=True)
class VectorReport:
    checked: int
    assurance_level: str


def _json_int(value: JsonValue) -> int:
    if isinstance(value, int) and not isinstance(value, bool):
        return value
    raise VerifyError(f"expected integer response value, got {value!r}")


def _raise_response(res: JsonObject) -> None:
    if res.get("ok") is False:
        kind = str(res.get("error_kind", "engine_internal"))
        raise _ERROR_TYPES.get(kind, EngineInternalError)(str(res.get("error", res)))


def _find_cdylib() -> Path:
    ext = (
        ".dylib"
        if sys.platform == "darwin"
        else ".dll"
        if sys.platform == "win32"
        else ".so"
    )
    lib_name = "leanker_ffi.dll" if sys.platform == "win32" else f"libleanker_ffi{ext}"
    bundled = Path(__file__).resolve().parent / lib_name
    if bundled.exists():
        return bundled
    override = os.environ.get("LEANKER_FFI_LIB")
    if override:
        return Path(override)
    root = Path(__file__).resolve().parents[2]
    for profile in ("release", "debug"):
        candidate = root / "target" / profile / lib_name
        if candidate.exists():
            return candidate
    raise FileNotFoundError("libleanker_ffi shared library not found")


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


def run_cmd(payload: JsonObject) -> JsonObject:
    raw = json.dumps(payload, separators=(",", ":")).encode()
    lib = _get_lib()
    length = ctypes.c_size_t()
    ptr = lib.lk_run_json_cmd(raw, len(raw), ctypes.byref(length))
    if not ptr:
        raise VerifyError("lk_run_json_cmd returned null buffer")
    try:
        response = ctypes.string_at(ptr, length.value)
    finally:
        lib.lk_free_buf(ptr, length.value)
    result: JsonObject = json.loads(response.decode())
    return result


def _policy_options(
    jobs: int | None,
    allowed_axioms: Sequence[str] | None,
    require: Sequence[str] | None,
    olean_roots: Sequence[str | Path] | None,
) -> JsonObject:
    """Serialize only explicitly provided policy options."""
    result: JsonObject = {}
    if jobs is not None:
        result["jobs"] = jobs
    if allowed_axioms is not None:
        result["allowed_axioms"] = list(allowed_axioms)
    if require is not None:
        result["require"] = list(require)
    if olean_roots is not None:
        result["olean_roots"] = [str(path) for path in olean_roots]
    return result


def check(
    sources: Sequence[str | Path] | None = None,
    *,
    inline_sources: Sequence[str] | None = None,
    foundation_ndjson: str | Path | None = None,
    withhold: Sequence[str] | None = None,
    jobs: int | None = None,
    allowed_axioms: Sequence[str] | None = None,
    require: Sequence[str] | None = None,
    olean_roots: Sequence[str | Path] | None = None,
) -> JsonObject:
    """Check source files and return the engine response."""
    request: JsonObject = {
        "cmd": "check",
        **_policy_options(jobs, allowed_axioms, require, olean_roots),
    }
    if sources:
        request["sources"] = [str(x) for x in sources]
    if inline_sources:
        request["inline_sources"] = list(inline_sources)
    if foundation_ndjson is not None:
        request["foundation_ndjson"] = str(foundation_ndjson)
    if withhold:
        request["withhold"] = list(withhold)
    return run_cmd(request)


def verify(
    sources: Sequence[str | Path] | None = None,
    *,
    inline_sources: Sequence[str] | None = None,
    jobs: int | None = None,
    allowed_axioms: Sequence[str] | None = None,
    require: Sequence[str] | None = None,
    olean_roots: Sequence[str | Path] | None = None,
) -> JsonObject:
    """Verify sources and raise a typed error when verification fails."""
    request: JsonObject = {
        "cmd": "verify",
        **_policy_options(jobs, allowed_axioms, require, olean_roots),
    }
    if sources is not None:
        request["sources"] = [str(x) for x in sources]
    if inline_sources is not None:
        request["inline_sources"] = list(inline_sources)
    result = run_cmd(request)
    _raise_response(result)
    return result


def verify_vectors(
    assertions: Sequence[str],
    *,
    source: str | Path | None = None,
    inline_source: str | None = None,
) -> VectorReport:
    payload: JsonObject = {
        "cmd": "verify_vectors",
        "assertions": list(assertions),
    }
    if source is not None:
        payload["source"] = str(source)
    if inline_source is not None:
        payload["inline_source"] = inline_source
    res = run_cmd(payload)
    _raise_response(res)
    return VectorReport(
        checked=_json_int(res["checked"]),
        assurance_level=str(res["assurance_level"]),
    )


class Session:
    def __init__(
        self,
        base: str | Path | None = "core",
        allowed_axioms: Sequence[str] | None = None,
        jobs: int = 1,
    ) -> None:
        payload: JsonObject = {"cmd": "session_open", "jobs": jobs}
        if base is not None:
            payload["base"] = str(base)
        if allowed_axioms is not None:
            payload["allowed_axioms"] = list(allowed_axioms)
        result = run_cmd(payload)
        _raise_response(result)
        self.session_id = _json_int(result["session_id"])

    def check(
        self,
        sources: Sequence[str | Path] | None = None,
        *,
        inline_sources: Sequence[str] | None = None,
        foundation_ndjson: str | Path | None = None,
        withhold: Sequence[str] | None = None,
        jobs: int | None = None,
        allowed_axioms: Sequence[str] | None = None,
        require: Sequence[str] | None = None,
        olean_roots: Sequence[str | Path] | None = None,
    ) -> JsonObject:
        request: JsonObject = {
            "cmd": "check",
            "session_id": self.session_id,
            **_policy_options(jobs, allowed_axioms, require, olean_roots),
        }
        if sources:
            request["sources"] = [str(x) for x in sources]
        if inline_sources:
            request["inline_sources"] = list(inline_sources)
        if foundation_ndjson is not None:
            request["foundation_ndjson"] = str(foundation_ndjson)
        if withhold:
            request["withhold"] = list(withhold)
        return run_cmd(request)

    def verify(
        self,
        sources: Sequence[str | Path] | None = None,
        *,
        inline_sources: Sequence[str] | None = None,
        jobs: int | None = None,
        allowed_axioms: Sequence[str] | None = None,
        require: Sequence[str] | None = None,
        olean_roots: Sequence[str | Path] | None = None,
    ) -> JsonObject:
        request: JsonObject = {
            "cmd": "verify",
            "session_id": self.session_id,
            **_policy_options(jobs, allowed_axioms, require, olean_roots),
        }
        if sources is not None:
            request["sources"] = [str(x) for x in sources]
        if inline_sources is not None:
            request["inline_sources"] = list(inline_sources)
        result = run_cmd(request)
        _raise_response(result)
        return result

    def close(self) -> None:
        result = run_cmd({"cmd": "session_close", "session_id": self.session_id})
        _raise_response(result)

    def __enter__(self) -> Session:
        return self

    def __exit__(self, *args: object) -> None:
        self.close()


class ClaimSet:
    def __init__(
        self,
        against: str | Path,
        candidate: str | Path | Sequence[str | Path],
        require: Sequence[str] = (),
    ) -> None:
        self.against = str(against)
        self.candidate = (
            [str(x) for x in candidate]
            if not isinstance(candidate, (str, Path))
            else str(candidate)
        )
        self.require = list(require)

    def verify(
        self,
        *,
        strict: bool = False,
        jobs: int | None = None,
        allowed_axioms: Sequence[str] | None = None,
        require: Sequence[str] | None = None,
        olean_roots: Sequence[str | Path] | None = None,
    ) -> JsonObject:
        options = _policy_options(jobs, allowed_axioms, require, olean_roots)
        if require is not None:
            options["require"] = list(require)
        result = run_cmd(
            {
                "cmd": "audit_claims",
                "against": self.against,
                "candidate": self.candidate,
                "require": self.require,
                **options,
            }
        )
        if strict:
            _raise_response(result)
        return result
