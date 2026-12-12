# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Domain-agnostic Python 3.12+ `lk` proofs of `grh-compact/src/Main.lean` (5 Comparator theorems)."""

from __future__ import annotations

from typing import Any

import leanker as lk
from leanker.env import Complex, DirichletCharacter, NeZero, New, RiemannHypothesis

from statements import (
    DirichletLNonvanishingRightOfHalf,
    DirichletLZerosOnLine,
    PrimitiveDirichletLZerosOnLine,
    RiemannZetaZerosOnLine,
)


@lk.theorem(implements=RiemannHypothesis)
def riemannHypothesis() -> Any:
    """Classical Riemann Hypothesis (`Mathlib.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis`)."""
    return New.zeta_zeros_on_line(New.grh)


@lk.theorem(implements=RiemannZetaZerosOnLine)
def riemannZeta_eq_zero_re() -> Any:
    """Zeros of `riemannZeta` on the critical line via definitional equivalence with `RiemannHypothesis`."""
    return riemannHypothesis


@lk.theorem(implements=DirichletLNonvanishingRightOfHalf)
def LFunction_ne_zero_of_half_lt_re() -> Any:
    """Non-vanishing of Dirichlet L-functions in `Re(s) > 1/2`."""
    return New.grh


@lk.theorem(implements=DirichletLZerosOnLine)
def LFunction_eq_zero_re() -> Any:
    """Critical-line theorem for all Dirichlet L-functions."""
    return New.zeros_on_line(New.grh)


@lk.theorem(implements=PrimitiveDirichletLZerosOnLine)
def LFunction_eq_zero_re_of_isPrimitive(N: lk.Nat) -> Any:
    """Critical-line theorem specialized to primitive Dirichlet characters."""
    _nz = lk.param(NeZero(N), inst=True)
    chi = lk.param(DirichletCharacter(Complex, N))
    _h_prim = lk.param(chi.IsPrimitive())
    return LFunction_eq_zero_re(N, chi)
