# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
import ast
import unittest
from itertools import islice
from pathlib import Path

import leanker as lk


@lk.theorem
def h_ufreq_card(
    keys: lk.Finset[lk.FinVal], pins: tuple[lk.FinVal, ...], threshold: int
) -> lk.Proof:
    lk.given(threshold > 0, all(pin in keys for pin in pins))
    frequent = lk.finset(u for u in keys if sum(pin == u for pin in pins) >= threshold)
    total_pins = len(pins)
    lk.ensures(threshold * int(frequent.card) <= int(total_pins))
    h1 = lk.have(threshold * int(frequent.card) <= int(total_pins))
    if not isinstance(h1, lk.Proof):
        raise TypeError("expected proof token")
    lk.calc(threshold * int(frequent.card), ("<=", int(total_pins), lk.refl()))
    return lk.qed(threshold * int(frequent.card) <= int(total_pins), by=h1)


class FirstPrinciplesDslTests(unittest.TestCase):
    def test_public_sdk_modules_contain_zero_any(self) -> None:
        root = Path(__file__).parents[1] / "leanker"
        for name in (
            "__init__.py",
            "__main__.py",
            "carriers.py",
            "proof.py",
            "experimental.py",
            "env.py",
        ):
            tree = ast.parse((root / name).read_text())
            for node in ast.walk(tree):
                self.assertFalse(
                    isinstance(node, ast.Name) and node.id == "Any",
                    f"{name} contains Name(id='Any')",
                )
                self.assertFalse(
                    isinstance(node, ast.alias) and node.name == "Any",
                    f"{name} contains alias(name='Any')",
                )

    def test_env_symbol_call(self) -> None:
        from leanker.env import Sym

        self.assertIsInstance(Sym("Nat.add")(1, 2), Sym)

    def test_finite_depth_collapse_model(self) -> None:
        keys = lk.finset(i for i in lk.Fin(4))
        half = lk.Rat(1, 2)
        frequent = lk.finset(i for i in keys if int(i) % 2 == 0)
        weighted = lk.sum(half for _ in frequent)
        self.assertEqual(weighted, lk.Rat(1))
        self.assertEqual(keys.card, lk.Nat(4))
        self.assertEqual((keys & frequent).card, lk.Nat(2))
        self.assertTrue(lk.forall(i.value < 4 for i in keys))
        self.assertTrue(lk.exists(i.value == 2 for i in keys))
        self.assertIsInstance(
            lk.calc(lk.Rat(0), ("<=", half, lk.refl()), ("<=", weighted, lk.refl())),
            lk.Proof,
        )
        self.assertEqual(lk.double_count(model="DepthCollapse").name, "double_count")
        pins = (lk.FinVal(0), lk.FinVal(0), lk.FinVal(1), lk.FinVal(2))
        self.assertIsInstance(h_ufreq_card(keys, pins, 2), lk.Proof)

    def test_carriers_reject_machine_slippage(self) -> None:
        with self.assertRaises(TypeError):
            lk.Nat(1.0)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            lk.Int(1.0)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            lk.Rat(1.0)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            _ = lk.Nat(2) - lk.Nat(1)
        self.assertEqual(int(lk.U64(2**64 + 3)), 3)
        self.assertEqual(int(lk.U64(3) ^ lk.U64(1)), 2)

    def test_domain_iteration_and_proofs(self) -> None:
        self.assertEqual([int(x) for x in islice(lk.Nat, 4)], [0, 1, 2, 3])
        proof = lk.given(True, nonempty=True)
        self.assertIsInstance(lk.qed(True, by=proof), lk.Proof)
        self.assertIsInstance(lk.todo("exploration"), lk.Proof)

    def test_legacy_surface_is_not_top_level(self) -> None:
        names = dir(lk)
        self.assertNotIn("_raw", names)
        self.assertNotIn("param", names)
        self.assertNotIn("goal_type", names)
        self.assertNotIn("using", names)
        self.assertNotIn("prop", names)


if __name__ == "__main__":
    unittest.main()
