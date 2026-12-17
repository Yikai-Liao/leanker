# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Zero-axiom dual-executable arXiv:2612.15100 proofs."""

from __future__ import annotations

import leanker as lk


class ProbeEntry(lk.Struct):
    """A probe cell and its associated word."""

    cell: lk.Nat
    word: lk.Nat


class CellPair(lk.Struct):
    """A pair of probe and collapsed-depth values."""

    first_probe: lk.Nat
    collapsed_depth: lk.Nat


def dyadic_lhs(w: lk.Nat) -> lk.Nat:
    """Return the dyadic lower-bound expression."""
    return 3 * w + 4


def dyadic_rhs(w: lk.Nat) -> lk.Nat:
    """Return the dyadic upper-bound expression."""
    return 2**w


def bucket_lhs(b: lk.Nat, w: lk.Nat) -> lk.Nat:
    """Return the bucket lower-bound expression."""
    return 3 * (w + 1) + 2**b


def bucket_rhs(b: lk.Nat, w: lk.Nat) -> lk.Nat:
    """Return the bucket upper-bound expression."""
    return 2 ** (b + w)


def snapshot_drift(steps: lk.Nat, per_step: lk.Nat) -> lk.Nat:
    """Return accumulated snapshot drift."""
    return steps * per_step


def cell_probe_word(entry: ProbeEntry) -> lk.Nat:
    """Return the word stored in a probe entry."""
    return entry.word


def select_probe_cell(hit: bool, entry: ProbeEntry, fallback: lk.Nat) -> lk.Nat:
    """Select the hit cell or the fallback value."""
    return entry.cell if hit else fallback


@lk.theorem
def first_probe_dyadic_chain() -> lk.Proof:
    """Bound the base w=5 dyadic probe count below 2**6."""
    lk.ensures(dyadic_lhs(5) < dyadic_rhs(6))
    return lk.calc(
        dyadic_lhs(5),
        ("==", 19, lk.decide()),
        ("<", dyadic_rhs(5), lk.decide()),
        ("<=", dyadic_rhs(6), lk.decide()),
    )


@lk.theorem
def first_probe_dyadic_word_24() -> lk.Proof:
    """Bound the w=24 dyadic probe count below 2**24."""
    lk.ensures(dyadic_lhs(24) < dyadic_rhs(24))
    h = lk.have(dyadic_lhs(24) < dyadic_rhs(24), by=lk.decide())
    return lk.qed(dyadic_lhs(24) < dyadic_rhs(24), by=h)


@lk.theorem
def first_probe_bucket_headroom_24() -> lk.Proof:
    """Bound the b=4, w=24 bucket probe count below 2**28."""
    lk.ensures(bucket_lhs(4, 24) < bucket_rhs(4, 24))
    h = lk.have(bucket_lhs(4, 24) < bucket_rhs(4, 24), by=lk.decide())
    return lk.qed(bucket_lhs(4, 24) < bucket_rhs(4, 24), by=h)


@lk.theorem
def depth_collapse_probe_roundtrip(c: lk.Nat, w: lk.Nat) -> lk.Proof:
    """Project the stored word from any ProbeEntry."""
    lk.ensures(cell_probe_word(ProbeEntry(c, w)) == w)
    return lk.qed(cell_probe_word(ProbeEntry(c, w)) == w, by=lk.refl())


@lk.theorem
def depth_collapse_hit_branch(c: lk.Nat, w: lk.Nat, fallback: lk.Nat) -> lk.Proof:
    """Select the probed cell on a hit branch."""
    lk.ensures(select_probe_cell(True, ProbeEntry(c, w), fallback) == c)
    return lk.qed(
        select_probe_cell(True, ProbeEntry(c, w), fallback) == c, by=lk.refl()
    )


@lk.theorem
def first_probe_witness_projection(
    hex: lk.exists(cell_probe_word(ProbeEntry(0, w)) == 24 for w in lk.Nat),
) -> lk.Proof:
    """Eliminate an existential probe witness into a word witness."""
    lk.ensures(lk.exists(u == 24 for u in lk.Nat))
    w, hw = lk.obtain(hex)
    return lk.qed(lk.exists(u == 24 for u in lk.Nat), by=lk.simp(hw))


@lk.theorem
def depth_collapse_budget_chain() -> lk.Proof:
    """Equate commuted 4x3 and 3x4 snapshot drift budgets."""
    lk.ensures(snapshot_drift(4, 3) == snapshot_drift(3, 4))
    return lk.calc(
        snapshot_drift(4, 3),
        ("==", 12, lk.decide()),
        ("==", snapshot_drift(3, 4), lk.decide()),
    )
