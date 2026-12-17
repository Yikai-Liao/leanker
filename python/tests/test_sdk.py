# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
import subprocess
import sys
import unittest
from unittest.mock import patch

import leanker
from leanker import (
    EngineInternalError,
    MissingImportError,
    PolicyViolationError,
    ProofRejectedError,
    UnsupportedFormatError,
    _raise_response,
    experimental,
)


class SdkTests(unittest.TestCase):
    def test_import_has_no_hook(self) -> None:
        code = "import sys; before = tuple(sys.meta_path); import leanker; assert tuple(sys.meta_path) == before"
        subprocess.run(
            [sys.executable, "-c", code], check=True, capture_output=True, text=True
        )

    def test_error_mapping(self) -> None:
        cases = {
            "proof_rejected": ProofRejectedError,
            "policy_violation": PolicyViolationError,
            "unsupported_format": UnsupportedFormatError,
            "missing_import": MissingImportError,
            "engine_internal": EngineInternalError,
        }
        for kind, cls in cases.items():
            with self.subTest(kind=kind), self.assertRaises(cls):
                _raise_response({"ok": False, "error_kind": kind, "error": "no"})

    def test_session_wire(self) -> None:
        with patch.object(
            leanker,
            "run_cmd",
            side_effect=[{"ok": True, "session_id": 42}, {"ok": True}],
        ) as run:
            with leanker.Session(base="core", allowed_axioms=["A"]) as session:
                self.assertEqual(session.session_id, 42)
            self.assertEqual(
                run.call_args_list[0].args[0],
                {
                    "cmd": "session_open",
                    "base": "core",
                    "allowed_axioms": ["A"],
                    "jobs": 1,
                },
            )
            self.assertEqual(
                run.call_args_list[1].args[0],
                {"cmd": "session_close", "session_id": 42},
            )

    def test_claimset_wire(self) -> None:
        with patch.object(leanker, "run_cmd", return_value={"ok": True}) as run:
            leanker.ClaimSet("spec", "candidate", ["thm"]).verify()
            self.assertEqual(
                run.call_args.args[0],
                {
                    "cmd": "audit_claims",
                    "against": "spec",
                    "candidate": "candidate",
                    "require": ["thm"],
                },
            )

    def test_verify_vectors_wire(self) -> None:
        response = {"ok": True, "checked": 2, "assurance_level": "kernel_whnf_decide"}
        with patch.object(leanker, "run_cmd", return_value=response) as run:
            report = leanker.verify_vectors(
                ["1 == 1", "2 == 2"],
                source="vectors.lk",
                inline_source="def x: Nat = 1",
            )
            self.assertEqual(
                run.call_args.args[0],
                {
                    "cmd": "verify_vectors",
                    "assertions": ["1 == 1", "2 == 2"],
                    "source": "vectors.lk",
                    "inline_source": "def x: Nat = 1",
                },
            )
        self.assertEqual(report, leanker.VectorReport(2, "kernel_whnf_decide"))

    def test_verify_vectors_error(self) -> None:
        with (
            patch.object(
                leanker,
                "run_cmd",
                return_value={
                    "ok": False,
                    "error_kind": "missing_import",
                    "error": "no",
                },
            ),
            self.assertRaises(MissingImportError),
        ):
            leanker.verify_vectors(["1 == 1"])

    def test_live_ffi(self) -> None:
        result = leanker.run_cmd({"cmd": "check"})
        self.assertIsInstance(result, dict)

    def test_experimental_is_opt_in(self) -> None:
        code = "import sys; before = tuple(sys.meta_path); import leanker; assert tuple(sys.meta_path) == before"
        subprocess.run(
            [sys.executable, "-c", code], check=True, capture_output=True, text=True
        )
        self.assertTrue(callable(experimental.enable_env_import_hook))
        before = tuple(sys.meta_path)
        experimental.enable_env_import_hook()
        self.assertGreater(len(sys.meta_path), len(before))
        self.assertIsNotNone(
            next(f for f in sys.meta_path if type(f).__name__ == "_Finder")
        )


if __name__ == "__main__":
    unittest.main()
