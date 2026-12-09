# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Dynamic namespace proxy for imported Lean 4 kernel constants (`from leanker.env import ...`)."""

from __future__ import annotations

from types import ModuleType
from typing import Any


class Sym:
    """Symbolic handle supporting dotted constant paths, calls, subscripts, and arithmetic."""

    def __init__(self, path: str) -> None:
        self._lk_path = path

    def __getattr__(self, attr: str) -> Any:
        return Sym(f"{self._lk_path}.{attr}")

    def __call__(self, *args: Any, **kwargs: Any) -> Any:
        _ = (args, kwargs)
        return self

    def __getitem__(self, item: Any) -> Any:
        _ = item
        return self

    def __neg__(self) -> Any:
        return self

    def __invert__(self) -> Any:
        return self

    def __add__(self, other: Any) -> Any:
        _ = other
        return self

    def __radd__(self, other: Any) -> Any:
        _ = other
        return self

    def __sub__(self, other: Any) -> Any:
        _ = other
        return self

    def __rsub__(self, other: Any) -> Any:
        _ = other
        return self

    def __mul__(self, other: Any) -> Any:
        _ = other
        return self

    def __rmul__(self, other: Any) -> Any:
        _ = other
        return self

    def __truediv__(self, other: Any) -> Any:
        _ = other
        return self

    def __rtruediv__(self, other: Any) -> Any:
        _ = other
        return self

    def __pow__(self, other: Any) -> Any:
        _ = other
        return self

    def __or__(self, other: Any) -> Any:
        _ = other
        return self

    def __and__(self, other: Any) -> Any:
        _ = other
        return self

    def __lt__(self, other: Any) -> Any:
        _ = other
        return self

    def __le__(self, other: Any) -> Any:
        _ = other
        return self

    def __gt__(self, other: Any) -> Any:
        _ = other
        return self

    def __ge__(self, other: Any) -> Any:
        _ = other
        return self


def make_subpackage(fullname: str, prefix: str) -> ModuleType:
    """Creates an in-memory submodule for `from leanker.env.<Namespace> import <Const>`."""
    mod = ModuleType(fullname)
    mod.__package__ = fullname

    def _mod_getattr(attr: str) -> Any:
        return Sym(f"{prefix}.{attr}" if prefix else attr)

    setattr(mod, "__getattr__", _mod_getattr)
    return mod


def __getattr__(name: str) -> Any:
    return Sym(name)
