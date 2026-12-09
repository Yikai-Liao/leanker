# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Domain-agnostic Python 3.12+ `lk` statements of `grh-compact/src/Statements.lean`."""

from __future__ import annotations

import leanker as lk
from leanker.env import (
    Complex,
    DirichletCharacter,
    MulChar,
    Nat,
    NeZero,
    ZMod,
    riemannZeta,
)


@lk.prop
def RiemannZetaZerosOnLine() -> lk.Prop:
    """All non-trivial zeros `s != 1` of `riemannZeta` (excluding `-2, -4, ...`) satisfy `Re(s) = 1/2`."""
    s = lk.param(Complex)
    lk.requires(
        riemannZeta(s) == 0,
        ~lk.exists(Nat, lambda n: s == -2 * (Complex(n) + 1)),
        s != 1,
    )
    return s.re == 1 / 2


@lk.prop
def DirichletLNonvanishingRightOfHalf(N: lk.Nat) -> lk.Prop:
    """Generalized Riemann Hypothesis (right half-plane form): `L(s, chi) != 0` for `Re(s) > 1/2`."""
    _nz = lk.param(NeZero(N), inst=True)
    chi = lk.param(DirichletCharacter(Complex, N))
    s = lk.param(Complex)
    with lk.using(ZMod.commRing(N), MulChar.hasOne(ZMod(N), Complex)):
        lk.requires(
            1 / 2 < s.re,
            (chi != 1) | (s != 1),
        )
        return chi.LFunction(s) != 0


@lk.prop
def DirichletLZerosOnLine(N: lk.Nat) -> lk.Prop:
    """Every critical-strip zero `0 < Re(s) < 1` of any Dirichlet L-function lies on `Re(s) = 1/2`."""
    _nz = lk.param(NeZero(N), inst=True)
    chi = lk.param(DirichletCharacter(Complex, N))
    s = lk.param(Complex)
    lk.requires(
        0 < s.re,
        s.re < 1,
        chi.LFunction(s) == 0,
    )
    return s.re == 1 / 2


@lk.prop
def PrimitiveDirichletLZerosOnLine(N: lk.Nat) -> lk.Prop:
    """Every critical-strip zero `0 < Re(s) < 1` of a primitive Dirichlet L-function lies on `Re(s) = 1/2`."""
    _nz = lk.param(NeZero(N), inst=True)
    chi = lk.param(DirichletCharacter(Complex, N))
    lk.requires(chi.IsPrimitive())
    s = lk.param(Complex)
    lk.requires(
        0 < s.re,
        s.re < 1,
        chi.LFunction(s) == 0,
    )
    return s.re == 1 / 2
