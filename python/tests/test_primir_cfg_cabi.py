# SPDX-License-Identifier: BSD-2-Clause
"""Native compiler C-ABI contract, exercised using only unittest and ctypes."""
from __future__ import annotations

import copy
import ctypes
import hashlib
import json
import os
import unittest
from pathlib import Path
from typing import TypedDict, cast

from leanker import polyglot_verify


class Node(TypedDict):
    id: int
    op: int
    val_rep: int
    args: list[int]
    subop: int
    value: str | None
    effect_mask: int
    deopt_anchor: int | None
    guard_kind: str | None
    elide: bool


class Block(TypedDict):
    id: int
    nodes: list[int]
    successors: list[int]


class Request(TypedDict):
    schema_version: str
    compiler_build_id: str
    source_digest: str
    artifact_hash: str
    entry_block: int
    blocks: list[Block]
    nodes: list[Node]


class Decision(TypedDict):
    schema_version: str
    artifact_hash: str
    compiler_build_id: str
    correspondence_tier: str
    claimset_verified: bool
    elidable_internal_guard_ids: list[int]
    rejected_guards: list[dict[str, object]]
    diagnostics: list[str]


def node(identifier: int, op: int, rep: int, args: list[int]) -> Node:
    return {"id": identifier, "op": op, "val_rep": rep, "args": args,
            "subop": 0, "value": None, "effect_mask": 0,
            "deopt_anchor": None, "guard_kind": None, "elide": False}


def fixture(looping: bool = False) -> Request:
    nodes = [node(10, 0, 3, []), node(20, 0, 3, []),
             node(30, 4, 1, [10, 20]), node(40, 10, 0, [30]),
             node(50, 23, 0, [30]), node(60, 24, 0, []),
             node(70, 24, 0, []), node(80, 10, 0, [30]),
             node(90, 24, 0, [])]
    nodes[0]["subop"] = 1
    nodes[1]["value"] = "254"
    nodes[2]["subop"] = 3
    for i, kind in [(3, "entry"), (7, "internal")]:
        nodes[i]["guard_kind"] = kind
        nodes[i]["deopt_anchor"] = 900
        nodes[i]["elide"] = True
    blocks: list[Block] = [
        {"id": 100, "nodes": [10, 20, 30, 40, 50], "successors": [200, 300]},
        {"id": 200, "nodes": [60], "successors": [400]},
        {"id": 300, "nodes": [70], "successors": [400]},
        {"id": 400, "nodes": [80, 90], "successors": []},
    ]
    if looping:
        nodes[4] = node(50, 24, 0, [])
        nodes[8] = node(90, 23, 0, [30])
        blocks[0]["successors"] = [400]
        blocks[2]["successors"] = []
        blocks[3]["successors"] = [200, 300]
    return {"schema_version": "v16-primir-cfg-v1", "compiler_build_id": "v16-test-build",
            "source_digest": "source-test", "artifact_hash": "", "entry_block": 100,
            "blocks": blocks, "nodes": nodes}


def seal(r: Request) -> None:
    blocks = sorted(r["blocks"], key=lambda b: b["id"])
    nodes = sorted(r["nodes"], key=lambda n: n["id"])
    payload = [r["schema_version"], r["compiler_build_id"], r["source_digest"],
               r["entry_block"], blocks, nodes]
    data = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode()
    r["artifact_hash"] = hashlib.sha256(data).hexdigest()


class NativeCfgTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        path = os.environ.get("LEANKER_FFI_LIB")
        if path is None:
            path = str(Path(__file__).resolve().parents[2] / "target/debug/libleanker_ffi.so")
        cls.lib = ctypes.CDLL(path)
        cls.lib.leanker_verify_primir_cfg_v1.argtypes = [
            ctypes.c_void_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_size_t)]
        cls.lib.leanker_verify_primir_cfg_v1.restype = ctypes.c_void_p
        cls.lib.lk_free_buf.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
        cls.lib.lk_free_buf.restype = None

    def raw(self, data: bytes) -> Decision:
        length = ctypes.c_size_t()
        pointer = self.lib.leanker_verify_primir_cfg_v1(data, len(data), ctypes.byref(length))
        self.assertTrue(pointer)
        try:
            return cast(Decision, json.loads(ctypes.string_at(pointer, length.value)))
        finally:
            self.lib.lk_free_buf(pointer, length.value)

    def verify(self, r: Request) -> Decision:
        seal(r)
        return self.raw(json.dumps(r).encode())

    def denied(self, r: Request) -> None:
        d = self.verify(r)
        self.assertFalse(d["claimset_verified"])
        self.assertEqual(d["elidable_internal_guard_ids"], [])

    def test_diamond_and_loop_kernel_admission(self) -> None:
        for looping in [False, True]:
            with self.subTest(looping=looping):
                r = fixture(looping)
                d = self.verify(r)
                self.assertTrue(d["claimset_verified"], d)
                self.assertEqual(d["elidable_internal_guard_ids"], [80])
                self.assertEqual(d["correspondence_tier"], "native_compiler_artifact_bound")
                self.assertEqual(d["artifact_hash"], r["artifact_hash"])
                self.assertEqual(d["rejected_guards"][0]["guard_id"], 40)

    def test_sibling_guard(self) -> None:
        r = fixture()
        r["blocks"][0]["nodes"].remove(40)
        r["blocks"][1]["nodes"].insert(0, 40)
        self.denied(r)

    def test_diamond_and_loop_effects(self) -> None:
        for looping in [False, True]:
            for block in [0, 1, 2]:
                with self.subTest(looping=looping, block=block):
                    r = fixture(looping)
                    effect = node(99, 27, 0, [])
                    effect["effect_mask"] = 1
                    r["nodes"].append(effect)
                    position = 4 if block == 0 else 0
                    r["blocks"][block]["nodes"].insert(position, 99)
                    # The exit-only block is not an intervening path in this loop.
                    if not (looping and block == 2):
                        self.denied(r)

    def test_hash_and_identity(self) -> None:
        r = fixture()
        seal(r)
        r["nodes"][1]["value"] = "255"
        d = self.raw(json.dumps(r).encode())
        self.assertFalse(d["claimset_verified"])
        self.assertTrue(d["diagnostics"])
        for field in ["compiler_build_id", "source_digest"]:
            r = fixture()
            if field == "compiler_build_id":
                r["compiler_build_id"] = ""
            else:
                r["source_digest"] = ""
            self.denied(r)

    def test_malformed_sparse_ids_and_block(self) -> None:
        for case in range(5):
            r = fixture()
            if case == 0:
                r["nodes"][2]["args"] = [777, 20]
            elif case == 1:
                r["blocks"][1]["successors"] = [777]
            elif case == 2:
                r["nodes"][1]["id"] = 10
            elif case == 3:
                r["nodes"][2]["args"] = [30, 20]
            else:
                r["blocks"][2]["id"] = 200
            self.denied(r)

    def test_signed_overflow_nan_and_unsupported(self) -> None:
        for rep, op, value in [(8, 0, "9223372036854775808"),
                                (11, 0, "NaN"), (3, 31, "1")]:
            r = fixture()
            r["nodes"][0].update(val_rep=rep, op=op, subop=0, value=value)
            self.denied(r)

    def test_record_order_unicode_and_whitespace(self) -> None:
        r = fixture()
        r["compiler_build_id"] = 'v16-构建\n"'
        seal(r)
        reordered = copy.deepcopy(r)
        reordered["nodes"].reverse()
        reordered["blocks"].reverse()
        d = self.raw(json.dumps(reordered, ensure_ascii=True, indent=2).encode())
        self.assertTrue(d["claimset_verified"], d)

    def test_strict_parser_and_ffi_edge_cases(self) -> None:
        for raw in [b"{}", b"{}{}", b'{"schema_version":"x","schema_version":"y"}',
                    b'{"unknown":true}', b"\xff"]:
            d = self.raw(raw)
            self.assertFalse(d.get("claimset_verified", False))
        length = ctypes.c_size_t()
        pointer = self.lib.leanker_verify_primir_cfg_v1(None, 1, ctypes.byref(length))
        self.assertTrue(pointer)
        self.lib.lk_free_buf(pointer, length.value)
        self.assertFalse(self.lib.leanker_verify_primir_cfg_v1(None, 0, None))

    def test_python_polyglot_remains_advisory(self) -> None:
        d = polyglot_verify(
            "def identity(x: int) -> int:\n    lk.ensures(result == x)\n    return x\n",
            language="python",
        )
        self.assertIs(d["guard_elision_authorized"], False)


if __name__ == "__main__":
    unittest.main()
