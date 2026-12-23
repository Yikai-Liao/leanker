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
    source = (
        "def identity(x: int) -> int:\n    lk.ensures(result == x + 1)\n    return x\n"
    )
    receipt = leanker.polyglot_verify(source, language="python")
    assert receipt["kernel_admitted"] is False
    assert receipt["guard_elision_authorized"] is False


@pytest.mark.parametrize(
    ("operator", "bound", "admitted"),
    [("<=", "18446744073709551615", True), ("<=", "254", True), (">=", "1", False)],
)
def test_primir_u64_width_from_entry(operator: str, bound: str, admitted: bool) -> None:
    source = (
        "def guarded_id(x: int) -> int:\n"
        f"    lk.given(x {operator} {bound})\n"
        "    lk.ensures(result == x)\n"
        "    return x\n"
    )
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u64", "value": "x"},
            {"id": 2, "op": "constant", "rep": "u64", "value": bound},
            {
                "id": 3,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": operator,
            },
            {
                "id": 4,
                "op": "guard_pred",
                "rep": "bool_",
                "args": [3],
                "guard_kind": "entry",
            },
            {"id": 5, "op": "constant", "rep": "u64", "value": "x"},
        ]
    }
    receipt = leanker.polyglot_verify(source, language="python", primir=primir)
    assert receipt["kernel_admitted"] is admitted
    assert receipt["guard_elision_authorized"] is False
    assert receipt["internal_guards_redundant"] is False
    if not admitted:
        assert receipt["diagnostics"] == [
            "PrimIR parameter width bounds not proved by entry guards"
        ]


def test_primir_u8_underflow_guard_is_rejected() -> None:
    source = "def zero() -> int:\n    lk.ensures(result == 0)\n    return 0\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u8", "value": "0"},
            {"id": 2, "op": "constant", "rep": "u8", "value": "1"},
            {"id": 3, "op": "binary", "rep": "u8", "args": [1, 2], "operator": "-"},
            {
                "id": 4,
                "op": "compare",
                "rep": "bool_",
                "args": [3, 1],
                "operator": "==",
            },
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


@pytest.mark.parametrize("admitted", [False, True])
def test_primir_u8_addition_overflow(admitted: bool) -> None:
    source = (
        "def f(x: int) -> int:\n"
        "    lk.given(x <= 254)\n"
        "    lk.ensures(result == x + 1)\n"
        "    return x + 1\n"
    )
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u8", "value": "x"},
            {"id": 2, "op": "constant", "rep": "u8", "value": "254"},
            {
                "id": 3,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": "<=",
            },
            {"id": 4, "op": "guard_pred", "rep": "bool_", "args": [3]},
            {
                "id": 5,
                "op": "constant",
                "rep": "u8",
                "value": "x" if admitted else "255",
            },
            {"id": 6, "op": "constant", "rep": "u8", "value": "1"},
            {"id": 7, "op": "binary", "rep": "u8", "args": [5, 6], "operator": "+"},
            {"id": 8, "op": "binary", "rep": "u8", "args": [1, 6], "operator": "+"},
        ]
    }
    receipt = leanker.polyglot_verify(source, language="python", primir=primir)
    assert receipt["kernel_admitted"] is admitted
    assert receipt["guard_elision_authorized"] is False
    assert receipt["internal_guards_redundant"] is admitted
    assert receipt["guards"]


@pytest.mark.parametrize("kind", ["entry", "internal"])
def test_primir_only_entry_guards_can_prove_redundancy(kind: str) -> None:
    source = (
        "def f(x: int) -> int:\n"
        "    lk.given(x <= 255)\n"
        "    lk.given(x <= 254)\n"
        "    lk.ensures(result == x + 1)\n"
        "    return x + 1\n"
    )
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u8", "value": "x"},
            {"id": 2, "op": "constant", "rep": "u8", "value": "255"},
            {
                "id": 3,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": "<=",
            },
            {
                "id": 4,
                "op": "guard_pred",
                "rep": "bool_",
                "args": [3],
                "guard_kind": "entry",
            },
            {"id": 5, "op": "constant", "rep": "u8", "value": "254"},
            {
                "id": 6,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 5],
                "operator": "<=",
            },
            {
                "id": 7,
                "op": "guard_pred",
                "rep": "bool_",
                "args": [6],
                "guard_kind": kind,
            },
            {"id": 8, "op": "constant", "rep": "u8", "value": "1"},
            {"id": 9, "op": "binary", "rep": "u8", "args": [1, 8], "operator": "+"},
        ]
    }
    receipt = leanker.polyglot_verify(source, language="python", primir=primir)
    assert receipt["kernel_admitted"] is (kind == "entry")
    assert receipt["internal_guards_redundant"] is (kind == "entry")
    assert receipt["guard_elision_authorized"] is False


def test_primir_ssa_exhaustion_fails_closed() -> None:
    source = "def f() -> int:\n    lk.ensures(result == 0)\n    return 0\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 18446744073709551615, "op": "constant", "rep": "u8", "value": "0"},
            {"id": 1, "op": "constant", "rep": "u8", "value": "0"},
        ]
    }
    with pytest.raises(leanker.VerifyError, match="SSA id overflow after u64::MAX"):
        leanker.polyglot_verify(source, language="python", primir=primir)


@pytest.mark.parametrize("bogus", [False, True])
def test_primir_bogus_or_dropped_guards_are_rejected(bogus: bool) -> None:
    source = (
        "def f(x: int) -> int:\n"
        "    lk.given(x >= 1)\n"
        + ("" if bogus else "    lk.given(x <= 10)\n")
        + "    lk.ensures(result == x)\n    return x\n"
    )
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u64", "value": "0" if bogus else "x"},
            {"id": 2, "op": "constant", "rep": "u64", "value": "1"},
            {
                "id": 3,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": "<=" if bogus else ">=",
            },
            {"id": 4, "op": "guard_pred", "rep": "bool_", "args": [3]},
            {"id": 5, "op": "constant", "rep": "u64", "value": "x"},
        ]
    }
    with pytest.raises(
        leanker.VerifyError,
        match="PrimIR guards do not correspond to source obligations",
    ):
        leanker.polyglot_verify(source, language="python", primir=primir)


def test_primir_duplicate_guard_obligation_multiplicity_fails_closed() -> None:
    one_obligation = (
        "def guarded_id(x: int) -> int:\n"
        "    lk.given(x >= 1)\n"
        "    lk.ensures(result == x)\n"
        "    return x\n"
    )
    duplicate_guard: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u64", "value": "x"},
            {"id": 2, "op": "constant", "rep": "u64", "value": "1"},
            {
                "id": 3,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": ">=",
            },
            {"id": 4, "op": "guard_pred", "rep": "bool_", "args": [3]},
            {
                "id": 5,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": ">=",
            },
            {"id": 6, "op": "guard_pred", "rep": "bool_", "args": [5]},
            {"id": 7, "op": "constant", "rep": "u64", "value": "x"},
        ]
    }
    with pytest.raises(
        leanker.VerifyError,
        match="PrimIR guards do not correspond to source obligations",
    ):
        leanker.polyglot_verify(
            one_obligation, language="python", primir=duplicate_guard
        )

    duplicate_obligations = (
        "def guarded_id(x: int) -> int:\n"
        "    lk.given(x >= 1)\n"
        "    lk.given(x >= 1)\n"
        "    lk.ensures(result == x)\n"
        "    return x\n"
    )
    one_guard: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u64", "value": "x"},
            {"id": 2, "op": "constant", "rep": "u64", "value": "1"},
            {
                "id": 3,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": ">=",
            },
            {"id": 4, "op": "guard_pred", "rep": "bool_", "args": [3]},
            {"id": 5, "op": "constant", "rep": "u64", "value": "x"},
        ]
    }
    with pytest.raises(
        leanker.VerifyError,
        match="PrimIR guards do not correspond to source obligations",
    ):
        leanker.polyglot_verify(
            duplicate_obligations, language="python", primir=one_guard
        )


@pytest.mark.parametrize(
    ("language", "source"),
    [
        ("rust", "// @ensures: result == x\nfn f(x: isize) -> isize { x }"),
        (
            "cpp",
            "// @ensures: result == x\nsigned int f(signed int x) { return x; }",
        ),
    ],
)
def test_signed_native_parameters_fail_closed_through_ffi(
    language: str, source: str
) -> None:
    with pytest.raises(
        leanker.VerifyError, match="unsupported signed/overflowing integer type"
    ):
        leanker.polyglot_verify(source, language=language)


@pytest.mark.parametrize("ty", ["i8", "i16", "i32", "i64", "i128", "isize"])
def test_every_rust_signed_spelling_fails_closed(ty: str) -> None:
    source = f"// @ensures: result == x\nfn f(x: {ty}) -> {ty} {{ x }}"
    with pytest.raises(
        leanker.VerifyError, match="unsupported signed/overflowing integer type"
    ):
        leanker.polyglot_verify(source, language="rust")


@pytest.mark.parametrize(
    "ty",
    [
        "int",
        "long",
        "short",
        "signed",
        "char",
        "signed char",
        "signed int",
        "short int",
        "int8_t",
        "int16_t",
        "int32_t",
        "int64_t",
        "intptr_t",
        "ssize_t",
    ],
)
def test_every_cpp_signed_spelling_fails_closed(ty: str) -> None:
    source = f"// @ensures: result == x\n{ty} f({ty} x) {{ return x; }}"
    with pytest.raises(
        leanker.VerifyError, match="unsupported signed/overflowing integer type"
    ):
        leanker.polyglot_verify(source, language="cpp")


def test_primir_guard_tail_is_rejected() -> None:
    source = "def f(x: int) -> int:\n    lk.given(x >= 1)\n    lk.ensures(result == x)\n    return x\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u64", "value": "x"},
            {"id": 2, "op": "constant", "rep": "u64", "value": "1"},
            {
                "id": 3,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": ">=",
            },
            {"id": 4, "op": "guard_pred", "rep": "bool_", "args": [3]},
        ]
    }
    with pytest.raises(
        leanker.VerifyError, match="PrimIR requires a value-returning tail node"
    ):
        leanker.polyglot_verify(source, language="python", primir=primir)


def test_primir_mismatched_return_cannot_authorize() -> None:
    source = "def f(x: int) -> int:\n    lk.given(x >= 1)\n    lk.ensures(result == x + 1)\n    return x + 1\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [
            {"id": 1, "op": "constant", "rep": "u64", "value": "x"},
            {"id": 2, "op": "constant", "rep": "u64", "value": "1"},
            {
                "id": 3,
                "op": "compare",
                "rep": "bool_",
                "args": [1, 2],
                "operator": ">=",
            },
            {"id": 4, "op": "guard_pred", "rep": "bool_", "args": [3]},
            {"id": 5, "op": "constant", "rep": "u64", "value": "x"},
        ]
    }
    receipt = leanker.polyglot_verify(source, language="python", primir=primir)
    assert receipt["kernel_admitted"] is False
    assert receipt["guard_elision_authorized"] is False


@pytest.mark.parametrize(
    ("language", "source"),
    [
        (
            "rust",
            "#[lk::ensures(result == x)] fn f(x: u8, flag: bool) -> u8 { if flag { x } else { return x; } }",
        ),
        (
            "cpp",
            "[[leanker::ensures(result == x)]] uint8_t f(uint8_t x, bool flag) { if (flag) { return x; } else { return x; } }",
        ),
        (
            "rust",
            "/// @ensures: result == true_val\nfn f(true_val: bool) -> bool { let v: bool = true_val; v }",
        ),
        (
            "cpp",
            "// @ensures: result == true_val\nbool f(bool true_val) { const bool v = true_val; return v; }",
        ),
        (
            "rust",
            "/// @requires: x <= 254\n/// @ensures: result == x + 1\nfn f(x: u8) -> u8 { x + 1 }",
        ),
        (
            "cpp",
            "// @requires: x <= 254\n// @ensures: result == x + 1\nuint8_t f(uint8_t x) { return x + 1; }",
        ),
    ],
)
def test_native_surface_proofs_never_authorize(language: str, source: str) -> None:
    receipt = leanker.polyglot_verify(source, language=language)
    assert receipt["kernel_admitted"] is True
    assert receipt["guard_elision_authorized"] is False
    assert receipt["correspondence_tier"] == "surface_source_unverified"
    assert receipt["ir_sha256"] is None
    caveats = receipt["caveats"]
    assert isinstance(caveats, list)
    assert any(
        isinstance(c, str) and "cannot authorize guard elision" in c for c in caveats
    )
    if "x + 1" in source:
        assert receipt["guards"]


@pytest.mark.parametrize(
    ("language", "signature", "body"),
    [
        ("rust", "fn f(x: u8) -> u8", body)
        for body in [
            "let mut y = x; y",
            "x = x + 1; x",
            "while true { x }",
            "for y in x { x }",
            "&x",
            "x as u64",
            "if true { x }",
            "return x; x",
            "let x = 1; x",
            "x + true",
            "256",
            "1u8",
            "x - 1",
            "x / 1",
            "x % 1",
            "x(1)",
            "x[0]",
            "x.field",
        ]
    ]
    + [
        ("cpp", "uint8_t f(uint8_t x)", body)
        for body in [
            "uint8_t y = x; return y;",
            "x = x + 1; return x;",
            "while (true) {} return x;",
            "for (;;) {} return x;",
            "return &x;",
            "return static_cast<uint8_t>(x);",
            "if (true) { return x; }",
            "return x; return x;",
            "return x + true;",
            "return 256;",
        ]
    ]
    + [
        ("rust", "fn f(x: i64) -> i64", "x + 1"),
        ("cpp", "int f(int x)", "return x + 1;"),
        ("rust", "fn is_neg(x: i64) -> bool", "x < 0"),
        ("cpp", "bool is_neg(int x)", "return x < 0;"),
        ("rust", "fn identity(x: i64) -> i64", "x"),
    ],
)
def test_native_parser_fails_closed(language: str, signature: str, body: str) -> None:
    source = f"// @ensures: result == x\n{signature} {{ {body} }}"
    with pytest.raises(leanker.VerifyError):
        leanker.polyglot_verify(source, language=language)


def test_primir_unknown_opcode_is_explicitly_rejected() -> None:
    source = "def identity(x: int) -> int:\n    lk.ensures(result == x)\n    return x\n"
    primir: leanker.JsonObject = {
        "flat_ssa": [{"id": 1, "op": "mystery", "rep": "u64"}]
    }
    with pytest.raises(leanker.VerifyError, match="unknown PrimIR op"):
        leanker.polyglot_verify(source, language="python", primir=primir)
