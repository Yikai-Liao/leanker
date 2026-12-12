#!/usr/bin/env python3
# SPDX-License-Identifier: BSD-2-Clause
"""End-to-end Compact Riemann Hypothesis (`grh-compact`) Python proof & strict `.olean` equivalence audit."""

from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

GRH_CACHE = Path.home() / ".cache" / "leanker-bench" / "grh"
GRH_REPO = Path.home() / ".cache" / "leanker-bench" / "grh-lean" / "grh-compact"
GRH_OLEAN_DIR = GRH_REPO / ".lake" / "build" / "lib" / "lean"
LIFT_OUT = Path.home() / ".cache" / "leanker" / "grh_compact_py" / "new_main.py"

# Withhold all 12 GRH spine declarations (`Statements.lean` 4 defs + `New/Main.lean` 3 GRH
# deduction theorems + `Main.lean` 5 target theorems) from `compact-solution.ndjson` so every
# single one is compiled from Python 3.12+ `.py` source and verified by `leanker`'s safe kernel.
WITHHOLD_GRH_SPINE_12 = [
    "RiemannZetaZerosOnLine",
    "DirichletLNonvanishingRightOfHalf",
    "DirichletLZerosOnLine",
    "PrimitiveDirichletLZerosOnLine",
    "New.zeta_zeros_on_line",
    "New.grh",
    "New.zeros_on_line",
    "riemannHypothesis",
    "riemannZeta_eq_zero_re",
    "LFunction_ne_zero_of_half_lt_re",
    "LFunction_eq_zero_re",
    "LFunction_eq_zero_re_of_isPrimitive",
]

LIFT_NEW_MAIN_SPINE = [
    "New.zeta_zeros_on_line",
    "New.grh",
    "New.zeros_on_line",
]


def main() -> int:
    import leanker as lk
    import main as grh_main
    import statements as grh_statements

    assert grh_statements is not None and grh_main is not None
    statements_py = HERE / "statements.py"
    main_py = HERE / "main.py"

    oracle_oleans = [
        GRH_OLEAN_DIR / "Statements.olean",
        GRH_OLEAN_DIR / "Challenge.olean",
    ]

    report = lk.verify(
        sources=[statements_py, LIFT_OUT, main_py],
        foundation_ndjson=GRH_CACHE / "compact-solution.ndjson",
        withhold=WITHHOLD_GRH_SPINE_12,
        lift_targets=LIFT_NEW_MAIN_SPINE,
        lift_out_path=LIFT_OUT,
        challenge_ndjson=GRH_CACHE / "challenge.ndjson",
        comparator_json=GRH_REPO / "comparator.json",
        oracle_oleans=oracle_oleans,
        check_withheld_equiv=True,
    )

    lifted_src = LIFT_OUT.read_text(encoding="utf-8")
    tree = ast.parse(lifted_src, filename=str(LIFT_OUT))
    fn_names = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]

    print(json.dumps({"report": report, "liftedPythonFunctions": fn_names}, indent=2))
    assert len(report["compiledConstants"]) == 12
    assert report["audit"]["ok"] is True
    assert len(report["audit"]["verifiedTheorems"]) == 5
    assert report["oleanEquiv"]["ok"] is True
    assert len(report["oleanEquiv"]["verifiedBinaryOleanDecls"]) == 9
    assert len(report["oleanEquiv"]["declCerts"]) == 12
    assert all(
        c["typeDefEq"] and c["valueDefEq"] for c in report["oleanEquiv"]["declCerts"]
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
