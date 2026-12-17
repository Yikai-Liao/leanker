# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Release 0.1 contract tests."""

from __future__ import annotations

import importlib.util
import tarfile
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import leanker as lk
import leanker.__main__ as cli


class ReleaseTests(unittest.TestCase):
    def test_version_and_errors(self) -> None:
        self.assertEqual(lk.__version__, "0.1.0")
        for error in (
            lk.ProofRejectedError,
            lk.PolicyViolationError,
            lk.UnsupportedFormatError,
            lk.MissingImportError,
            lk.EngineInternalError,
        ):
            self.assertTrue(issubclass(error, lk.VerifyError))

    def test_library_name_platforms(self) -> None:
        for platform_name, expected in (
            ("win32", "leanker_ffi.dll"),
            ("linux", "libleanker_ffi.so"),
            ("darwin", "libleanker_ffi.dylib"),
        ):
            with (
                self.subTest(platform=platform_name),
                patch.object(lk.sys, "platform", platform_name),
                patch.object(Path, "exists", return_value=True),
            ):
                self.assertEqual(lk._find_cdylib().name, expected)

    def test_policy_forwarding_and_typed_failure(self) -> None:
        response: lk.JsonObject = {
            "ok": False,
            "error_kind": "policy_violation",
            "error": "denied",
        }
        with patch.object(lk, "run_cmd", return_value=response) as run:
            with self.assertRaises(lk.PolicyViolationError):
                lk.verify(
                    ["x"],
                    inline_sources=["src"],
                    jobs=3,
                    allowed_axioms=["A"],
                    require=["thm"],
                    olean_roots=[Path("lib")],
                )
            self.assertEqual(run.call_args.args[0]["jobs"], 3)
            self.assertEqual(run.call_args.args[0]["olean_roots"], ["lib"])
        session = lk.Session.__new__(lk.Session)
        session.session_id = 9
        with patch.object(lk, "run_cmd", return_value=response) as run:
            with self.assertRaises(lk.PolicyViolationError):
                session.verify(
                    ["x"],
                    jobs=3,
                    allowed_axioms=["A"],
                    require=["thm"],
                    olean_roots=[Path("lib")],
                )
            self.assertEqual(run.call_args.args[0]["allowed_axioms"], ["A"])
        claim = lk.ClaimSet("spec", "candidate")
        with patch.object(lk, "run_cmd", return_value=response) as run:
            with self.assertRaises(lk.PolicyViolationError):
                claim.verify(
                    strict=True,
                    jobs=3,
                    allowed_axioms=["A"],
                    require=["thm"],
                    olean_roots=[Path("lib")],
                )
            self.assertEqual(run.call_args.args[0]["require"], ["thm"])

    def test_cli_forwards_policy_options(self) -> None:
        with self.assertRaises(SystemExit) as version:
            cli.main(["--version"])
        self.assertEqual(version.exception.code, 0)
        ok_res: lk.JsonObject = {"ok": True}
        with patch.object(cli, "check", return_value=ok_res) as check_mock:
            self.assertEqual(
                cli.main(["check", "x", "--jobs", "2", "--require", "A,B", "--json"]),
                0,
            )
            self.assertEqual(check_mock.call_args.kwargs["jobs"], 2)
            self.assertEqual(check_mock.call_args.kwargs["require"], ["A", "B"])
        with patch.object(cli, "verify", return_value=ok_res) as verify_mock:
            self.assertEqual(
                cli.main(["verify", "x", "--allow-axioms", "Ax1,Ax2", "--json"]),
                0,
            )
            self.assertEqual(
                verify_mock.call_args.kwargs["allowed_axioms"], ["Ax1", "Ax2"]
            )
        with patch.object(cli.ClaimSet, "verify", return_value=ok_res):
            self.assertEqual(
                cli.main(["audit", "--against", "spec", "cand1", "cand2", "--json"]),
                0,
            )

    def test_macos_wheel_tags(self) -> None:
        pep517_path = Path(__file__).resolve().parents[1] / "_pep517.py"
        spec = importlib.util.spec_from_file_location("_pep517_tag_check", pep517_path)
        if spec is None or spec.loader is None:
            self.fail("unable to load _pep517 module")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        cases = (
            (None, "arm64", "macosx_11_0_arm64"),
            (None, "x86_64", "macosx_11_0_x86_64"),
            ("15.8", "x86_64", "macosx_15_0_x86_64"),
            ("26.7", "arm64", "macosx_26_0_arm64"),
            ("10.15", "x86_64", "macosx_10_15_x86_64"),
        )
        for target, machine, expected in cases:
            with (
                self.subTest(target=target, machine=machine),
                patch.object(mod.sys, "platform", "darwin"),
                patch.object(mod.platform, "machine", return_value=machine),
                patch.dict(
                    mod.os.environ,
                    {} if target is None else {"MACOSX_DEPLOYMENT_TARGET": target},
                    clear=True,
                ),
            ):
                self.assertEqual(mod._tag(), expected)

    def test_sdist_contents(self) -> None:
        pep517_path = Path(__file__).resolve().parents[1] / "_pep517.py"
        if not pep517_path.exists():
            self.skipTest("_pep517 backend not adjacent in installed layout")
        spec = importlib.util.spec_from_file_location("_pep517_check", pep517_path)
        if spec is None or spec.loader is None:
            self.fail("unable to load _pep517 module")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        with tempfile.TemporaryDirectory() as directory:
            filename = str(mod.build_sdist(directory))
            with tarfile.open(Path(directory) / filename) as archive:
                names = archive.getnames()
            for required in (
                "Cargo.toml",
                "Cargo.lock",
                "LICENSE",
                "README.md",
                "rust/leanker/Cargo.toml",
                "rust/leanker-ffi/Cargo.toml",
                "bench/rust/Cargo.toml",
                "python/leanker/__main__.py",
                "proofs/prop_id.claim.ndjson",
                "proofs/prop_id.leanker",
                "proofs/arxiv_2612_15100_proof.py",
            ):
                self.assertTrue(
                    any(name.endswith(required) for name in names), required
                )
            self.assertFalse(
                any("__pycache__" in name or name.endswith(".pyc") for name in names)
            )


if __name__ == "__main__":
    unittest.main()
