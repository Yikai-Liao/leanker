# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
import unittest
from unittest.mock import patch

import leanker as lk


class DualExecutionTests(unittest.TestCase):
    def test_exists_obtain_witnesses(self) -> None:
        witness, proof = lk.obtain(lk.exists(i.value == 2 for i in lk.Fin(4)))
        self.assertEqual(witness, lk.FinVal(2))
        self.assertIsInstance(proof, lk.Proof)
        witness2, _ = lk.obtain(lk.exists(lk.Fin(4), lambda i: i.value == 3))
        self.assertEqual(witness2, lk.FinVal(3))

    def test_bounded_nat_and_counterexample(self) -> None:
        self.assertTrue(lk.forall(3 * w + 4 < 2**w for w in lk.Nat if w >= 5))
        with self.assertRaises(lk.CounterexampleError) as raised:
            lk.ensures(lk.forall(3 * w + 4 < 2**w for w in lk.Nat if w >= 4))
        self.assertEqual(raised.exception.counterexample, {"w": lk.Nat(4)})
        with lk.finite_horizon(256):
            self.assertEqual(len(list(lk.Nat)), 256)

    def test_session_check_verify(self) -> None:
        with patch.object(
            lk, "run_cmd", side_effect=[{"ok": True, "session_id": 7}, {}, {}]
        ) as run:
            session = lk.Session()
            session.check(inline_sources=["x"])
            session.verify(["x"])
        self.assertEqual(run.call_args_list[1].args[0]["session_id"], 7)
        self.assertEqual(run.call_args_list[2].args[0]["session_id"], 7)


if __name__ == "__main__":
    unittest.main()
