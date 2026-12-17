# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
import importlib.util
import py_compile
import tempfile
import unittest
from pathlib import Path

import leanker as lk


ROOT = Path(__file__).parents[2]
PROOF_PATH = ROOT / "proofs" / "arxiv_2612_15100_proof.py"
SPEC_PATH = ROOT / "proofs" / "arxiv_2612_15100_spec.py"
MODULE_SPEC = importlib.util.spec_from_file_location(
    "arxiv_2612_15100_proof", PROOF_PATH
)
if MODULE_SPEC is None or MODULE_SPEC.loader is None:
    raise ImportError(f"cannot load proof module from {PROOF_PATH}")
proof_mod = importlib.util.module_from_spec(MODULE_SPEC)
MODULE_SPEC.loader.exec_module(proof_mod)


class Arxiv261215100Tests(unittest.TestCase):
    def test_native_dual_execution(self) -> None:
        self.assertEqual(proof_mod.dyadic_lhs(lk.Nat(24)), 76)
        self.assertEqual(proof_mod.dyadic_rhs(lk.Nat(24)), 16777216)
        self.assertEqual(proof_mod.bucket_lhs(lk.Nat(4), lk.Nat(24)), 91)
        self.assertEqual(proof_mod.bucket_rhs(lk.Nat(4), lk.Nat(24)), 268435456)
        self.assertEqual(proof_mod.snapshot_drift(lk.Nat(4), lk.Nat(3)), 12)
        self.assertEqual(proof_mod.cell_probe_word(proof_mod.ProbeEntry(3, 99)), 99)
        self.assertIsInstance(proof_mod.first_probe_dyadic_chain(), lk.Proof)
        self.assertIsInstance(proof_mod.first_probe_dyadic_word_24(), lk.Proof)
        self.assertIsInstance(proof_mod.first_probe_bucket_headroom_24(), lk.Proof)
        self.assertIsInstance(
            proof_mod.depth_collapse_probe_roundtrip(lk.Nat(3), lk.Nat(99)), lk.Proof
        )
        self.assertIsInstance(
            proof_mod.depth_collapse_hit_branch(lk.Nat(3), lk.Nat(99), lk.Nat(0)),
            lk.Proof,
        )
        witness = lk.exists(
            proof_mod.cell_probe_word(proof_mod.ProbeEntry(0, w)) == 24 for w in lk.Nat
        )
        self.assertIsInstance(
            proof_mod.first_probe_witness_projection(witness), lk.Proof
        )
        self.assertIsInstance(proof_mod.depth_collapse_budget_chain(), lk.Proof)
        self.assertEqual(
            proof_mod.select_probe_cell(
                True, proof_mod.ProbeEntry(lk.Nat(7), lk.Nat(99)), lk.Nat(0)
            ),
            lk.Nat(7),
        )

    def test_finite_exploration_and_falsification(self) -> None:
        self.assertTrue(
            lk.forall(
                proof_mod.dyadic_lhs(w) < proof_mod.dyadic_rhs(w)
                for w in lk.Nat
                if w >= 5
            )
        )
        w, _ = lk.obtain(
            lk.exists(
                proof_mod.dyadic_lhs(lk.Nat(int(k)))
                < proof_mod.dyadic_rhs(lk.Nat(int(k)))
                for k in lk.Fin(8)
                if k.value >= 5
            )
        )
        self.assertEqual(w, lk.FinVal(5))
        with self.assertRaises(lk.CounterexampleError) as raised:
            lk.ensures(
                lk.forall(
                    proof_mod.dyadic_lhs(w) < proof_mod.dyadic_rhs(w)
                    for w in lk.Nat
                    if w >= 4
                )
            )
        self.assertEqual(raised.exception.counterexample, {"w": lk.Nat(4)})

    def test_all_proof_python_files_compile(self) -> None:
        for path in (ROOT / "proofs").rglob("*.py"):
            py_compile.compile(str(path), doraise=True)

    def test_live_kernel_verification(self) -> None:
        try:
            lk._find_cdylib()
        except FileNotFoundError:
            self.skipTest("Leanker C-ABI library is unavailable")
        result = lk.ClaimSet(SPEC_PATH, PROOF_PATH).verify()
        self.assertTrue(result.get("ok") is True, result)
        self.assertEqual(result.get("axioms"), [])
        self.assertEqual(len(result.get("verified_theorems", [])), 7)
        with lk.Session() as session:
            self.assertTrue(session.check([PROOF_PATH]).get("ok") is True)
        with lk.Session(allowed_axioms=()) as session:
            rejected = session.check(
                inline_sources=[
                    "import leanker as lk\n@lk.axiom\ndef bad() -> lk.Proof:\n    return lk.todo()"
                ]
            )
            self.assertIs(rejected.get("ok"), False)
        proof_text = PROOF_PATH.read_text()
        incomplete_text = proof_text.split(
            "@lk.theorem\ndef depth_collapse_budget_chain"
        )[0]
        with tempfile.TemporaryDirectory() as directory:
            for index, (body, expected_substr) in enumerate(
                (
                    (
                        "import leanker as lk\n"
                        '@lk.def_meta(export_name="Nat.div")\n'
                        "def custom_div(a: lk.Nat, b: lk.Nat) -> lk.Nat:\n"
                        "    return 1\n",
                        "reserved kernel primitive",
                    ),
                    (
                        proof_text
                        + "\n@lk.axiom\ndef extra_ax() -> lk.Proof:\n    ...\n",
                        "unpermitted axiom",
                    ),
                    (
                        incomplete_text,
                        "depth_collapse_budget_chain",
                    ),
                )
            ):
                bad_path = Path(directory) / f"bad_{index}.py"
                bad_path.write_text(body)
                res = lk.ClaimSet(SPEC_PATH, bad_path).verify()
                self.assertIs(res.get("ok"), False, res)
                self.assertIn(expected_substr, str(res.get("error", "")))
        report = lk.verify_vectors(
            [
                "dyadic_lhs(24) < dyadic_rhs(24)",
                "bucket_lhs(4, 24) < bucket_rhs(4, 24)",
                "dyadic_rhs(5) == 32",
            ],
            source=PROOF_PATH,
        )
        self.assertEqual(report.checked, 3)


if __name__ == "__main__":
    unittest.main()
