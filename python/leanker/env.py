# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Dynamic namespace proxy for imported Lean 4 kernel constants (`from leanker.env import ...`)."""

from __future__ import annotations

from types import ModuleType


class Sym:
    """Symbolic handle supporting dotted constant paths, calls, subscripts, and arithmetic."""

    def __init__(self, path: str) -> None:
        self._lk_path = path

    def __getattr__(self, attr: str) -> Sym:
        return Sym(f"{self._lk_path}.{attr}")

    def __call__(self, *args: object, **kwargs: object) -> Sym:
        _ = (args, kwargs)
        return self

    def __getitem__(self, item: object) -> Sym:
        _ = item
        return self

    def __neg__(self) -> Sym:
        return self

    def __invert__(self) -> Sym:
        return self

    def __add__(self, other: object) -> Sym:
        _ = other
        return self

    def __radd__(self, other: object) -> Sym:
        _ = other
        return self

    def __sub__(self, other: object) -> Sym:
        _ = other
        return self

    def __rsub__(self, other: object) -> Sym:
        _ = other
        return self

    def __mul__(self, other: object) -> Sym:
        _ = other
        return self

    def __rmul__(self, other: object) -> Sym:
        _ = other
        return self

    def __truediv__(self, other: object) -> Sym:
        _ = other
        return self

    def __rtruediv__(self, other: object) -> Sym:
        _ = other
        return self

    def __pow__(self, other: object) -> Sym:
        _ = other
        return self

    def __or__(self, other: object) -> Sym:
        _ = other
        return self

    def __and__(self, other: object) -> Sym:
        _ = other
        return self

    def __lt__(self, other: object) -> Sym:
        _ = other
        return self

    def __le__(self, other: object) -> Sym:
        _ = other
        return self

    def __gt__(self, other: object) -> Sym:
        _ = other
        return self

    def __ge__(self, other: object) -> Sym:
        _ = other
        return self


def make_subpackage(fullname: str, prefix: str) -> ModuleType:
    """Creates an in-memory submodule for `from leanker.env.<Namespace> import <Const>`."""
    mod = ModuleType(fullname)
    mod.__package__ = fullname

    def _mod_getattr(name: str) -> Sym:
        return Sym(f"{prefix}.{name}" if prefix else name)

    mod.__getattr__ = _mod_getattr
    return mod


def __getattr__(name: str) -> Sym:
    return Sym(name)
