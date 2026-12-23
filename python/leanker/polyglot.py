# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Artifact-bound verification through the existing checked engine adapter."""

from __future__ import annotations

import ast
import json
from typing import TYPE_CHECKING, Literal

if TYPE_CHECKING:
    from . import JsonObject


def polyglot_verify(
    source: str,
    *,
    language: Literal["python", "rust", "cpp"],
    primir: JsonObject | None = None,
    assurance_level: Literal["prove", "instance", "concolic"] = "prove",
) -> JsonObject:
    """Verify the restricted extracted proposition bound to the exact input bytes.

    The receipt does not establish compiler or source/extractor correspondence.
    Unsupported syntax raises LeankerError. Failed proofs produce denial receipts.
    Instance and concolic execution are currently unavailable and cannot authorize
    guard elision.
    """
    from . import EngineInternalError, run_cmd

    if language == "python":
        tree = ast.parse(source)
        allowed = (
            ast.Module, ast.Import, ast.alias, ast.FunctionDef, ast.arguments,
            ast.arg, ast.Return, ast.Assign, ast.AnnAssign, ast.Expr, ast.Call,
            ast.keyword, ast.Attribute, ast.Name, ast.Load, ast.Store,
            ast.Constant, ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare,
            ast.IfExp, ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv,
            ast.Mod, ast.USub, ast.UAdd, ast.Not, ast.And, ast.Or,
            ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE,
        )
        for node in ast.walk(tree):
            if not isinstance(node, allowed):
                raise ValueError(f"unsupported Python AST node {type(node).__name__}")
            if isinstance(node, ast.Constant) and type(node.value) not in (int, bool):
                raise ValueError("unsupported Python constant")
    payload: JsonObject = {
        "cmd": "verify_polyglot",
        "source": source,
        "language": language,
        "assurance_level": assurance_level,
    }
    if primir is not None:
        payload["primir_json"] = json.dumps(primir, sort_keys=True, separators=(",", ":"))
    result = run_cmd(payload)
    if result.get("ok") is False:
        raise EngineInternalError(str(result.get("error", result)))
    return result
