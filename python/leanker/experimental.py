# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Opt-in compatibility helpers for proof lifting and dynamic environment imports."""

from __future__ import annotations

import sys
from collections.abc import Callable
from importlib.abc import Loader, MetaPathFinder
from importlib.machinery import ModuleSpec
from pathlib import Path
from types import ModuleType

from . import JsonObject, run_cmd
from .carriers import Formula


class _RawNamespace:
    def __getattr__(self, name: str) -> Callable[..., Formula]:
        def raw(*args: object, **kwargs: object) -> Formula:
            _ = (args, kwargs)
            return Formula(name)

        return raw


_raw = _RawNamespace()


class _Loader(Loader):
    def __init__(self, prefix: str) -> None:
        self.prefix = prefix

    def create_module(self, spec: ModuleSpec) -> ModuleType:
        module = ModuleType(spec.name)
        module.__package__ = spec.name
        module.__getattr__ = lambda name: _symbol(self.prefix, name)
        return module

    def exec_module(self, module: ModuleType) -> None:
        pass


def _symbol(prefix: str, name: str) -> object:
    from .env import Sym

    return Sym(f"{prefix}.{name}" if prefix else name)


class _Finder(MetaPathFinder):
    def find_spec(
        self, fullname: str, path: object = None, target: ModuleType | None = None
    ) -> ModuleSpec | None:
        _ = (path, target)
        if fullname.startswith("leanker.env."):
            return ModuleSpec(
                fullname,
                _Loader(fullname.removeprefix("leanker.env.")),
                is_package=True,
            )
        return None


def enable_env_import_hook() -> None:
    if not any(isinstance(f, _Finder) for f in sys.meta_path):
        sys.meta_path.append(_Finder())


def lift(
    foundation_ndjson: str | Path, lift_targets: list[str], lift_out_path: str | Path
) -> JsonObject:
    result = run_cmd(
        {
            "cmd": "lift",
            "foundation_ndjson": str(foundation_ndjson),
            "lift_targets": lift_targets,
            "lift_out_path": str(lift_out_path),
        }
    )
    if not result.get("ok"):
        raise RuntimeError(str(result))
    return result


def stubgen(
    foundation_ndjson: str | Path,
    out_pyi_path: str | Path,
    targets: list[str] | None = None,
) -> JsonObject:
    req: JsonObject = {
        "cmd": "stubgen",
        "foundation_ndjson": str(foundation_ndjson),
        "lift_out_path": str(out_pyi_path),
    }
    if targets:
        req["lift_targets"] = targets
    result = run_cmd(req)
    if not result.get("ok"):
        raise RuntimeError(str(result))
    return result
