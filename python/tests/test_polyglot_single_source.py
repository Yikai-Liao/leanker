# SPDX-License-Identifier: BSD-2-Clause
"""Tests for artifact-bound polyglot verification."""

from __future__ import annotations

import pytest

import leanker


def test_python_source_is_kernel_admitted() -> None:
    source = "def identity(x: int) -> int:\n    lk.ensures(result == x)\n    return x\n"
    receipt = leanker.polyglot_verify(source, language="python")
    assert receipt["kernel_admitted"] is True
    assert receipt["guard_elision_authorized"] is False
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


def test_primir_guard_pred_is_kernel_admitted() -> None:
    source = (
        "def guarded_id(x: int) -> int:\n"
        "    lk.given(x >= 1)\n"
        "    lk.ensures(result == x)\n"
        "    return x\n"
    )
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u64", "value": "x"},
            {"id": 2, "op": "constant", "rep": "u64", "value": "1"},
            {"id": 3, "op": "compare", "rep": "bool_", "args": [1, 2], "operator": ">="},
            {"id": 4, "op": "guard_pred", "rep": "bool_", "args": [3]},
            {"id": 5, "op": "constant", "rep": "u64", "value": "x"},
        ]
    }
    receipt = leanker.polyglot_verify(source, language="python", primir=primir)
    assert receipt["kernel_admitted"] is True
    assert receipt["guard_elision_authorized"] is True
    assert receipt["guards"]
    assert receipt["ir_sha256"]
    assert receipt["diagnostics"] == []


def test_primir_u8_underflow_guard_is_rejected() -> None:
    source = "def zero() -> int:\n    lk.ensures(result == 0)\n    return 0\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u8", "value": "0"},
            {"id": 2, "op": "constant", "rep": "u8", "value": "1"},
            {"id": 3, "op": "binary", "rep": "u8", "args": [1, 2], "operator": "-"},
            {"id": 4, "op": "compare", "rep": "bool_", "args": [3, 1], "operator": "=="},
            {"id": 5, "op": "guard_pred", "rep": "bool_", "args": [4]},
            {"id": 6, "op": "constant", "rep": "u8", "value": "0"},
        ]
    }
    with pytest.raises(leanker.VerifyError, match="unsupported subtraction semantics"):
        leanker.polyglot_verify(source, language="python", primir=primir)


def test_primir_out_of_order_ids_are_rejected() -> None:
    source = "def identity(x: int) -> int:\n    lk.ensures(result == x)\n    return x\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 100, "op": "constant", "rep": "u64", "value": "x"},
            {"id": 1, "op": "constant", "rep": "u64", "value": "0"},
        ]
    }
    with pytest.raises(leanker.VerifyError, match="non-sequential SSA id"):
        leanker.polyglot_verify(source, language="python", primir=primir)


@pytest.mark.parametrize(("first", "admitted"), [("255", False), ("x", True)])
def test_primir_u8_addition_overflow(first: str, admitted: bool) -> None:
    source = (
        "def f(x: int) -> int:\n"
        "    lk.given(x <= 254)\n"
        "    lk.ensures(result == x)\n"
        "    return x\n"
    )
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u8", "value": first},
            {"id": 2, "op": "constant", "rep": "u8", "value": "1"},
            {"id": 3, "op": "binary", "rep": "u8", "args": [1, 2], "operator": "+"},
            {"id": 4, "op": "constant", "rep": "u8", "value": "0"},
            {"id": 5, "op": "compare", "rep": "bool_", "args": [1, 1] if admitted else [3, 4], "operator": "==" if admitted else ">"},
            {"id": 6, "op": "guard_pred", "rep": "bool_", "args": [5]},
            {"id": 7, "op": "constant", "rep": "u8", "value": "x"},
        ]
    }
    receipt = leanker.polyglot_verify(source, language="python", primir=primir)
    assert receipt["kernel_admitted"] is admitted
    assert receipt["guard_elision_authorized"] is admitted


def test_primir_unknown_opcode_is_explicitly_rejected() -> None:
    source = "def identity(x: int) -> int:\n    lk.ensures(result == x)\n    return x\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [{"id": 1, "op": "mystery", "rep": "u64"}]
    }
    with pytest.raises(leanker.VerifyError, match="unknown PrimIR op"):
        leanker.polyglot_verify(source, language="python", primir=primir)
