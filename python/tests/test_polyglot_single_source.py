# SPDX-License-Identifier: BSD-2-Clause
"""Tests for artifact-bound polyglot verification."""

from __future__ import annotations

import pytest

import leanker


def test_python_source_is_kernel_admitted() -> None:
    source = "def identity(x: int) -> int:\n    lk.ensures(result == x)\n    return x\n"
    receipt = leanker.polyglot_verify(source, language="python")
    assert receipt["kernel_admitted"] is True
    assert receipt["guard_elision_authorized"] is True
    assert receipt["source_sha256"]


def test_unsupported_python_ast_is_rejected() -> None:
    with pytest.raises(ValueError, match="unsupported Python AST node While"):
        leanker.polyglot_verify(
            "def f(x: int):\n    while True:\n        pass\n", language="python"
        )


def test_false_postcondition_is_not_admitted() -> None:
    source = "def identity(x: int) -> int:\n    lk.ensures(result == x + 1)\n    return x\n"
    receipt = leanker.polyglot_verify(source, language="python")
    assert receipt["kernel_admitted"] is False
    assert receipt["guard_elision_authorized"] is False


def test_primir_unknown_opcode_is_explicitly_rejected() -> None:
    source = "def identity(x: int) -> int:\n    lk.ensures(result == x)\n    return x\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [{"id": 1, "op": "mystery", "rep": "u64"}]
    }
    with pytest.raises(leanker.VerifyError, match="unknown PrimIR op"):
        leanker.polyglot_verify(source, language="python", primir=primir)
