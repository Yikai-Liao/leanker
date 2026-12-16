# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Finite executable proof combinators."""

from __future__ import annotations

import builtins
import functools
import operator
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from fractions import Fraction
from typing import ParamSpec, TypeVar, cast

from .carriers import Finset, Formula, Int, Nat, Proof, Prop, Rat

P = ParamSpec("P")
T = TypeVar("T")
R = TypeVar("R")


def _truth(value: Prop) -> bool:
    return value if isinstance(value, bool) else bool(value)


def forall(gen: Iterable[Prop]) -> bool:
    return all(_truth(x) for x in gen)


def exists(gen: Iterable[Prop]) -> bool:
    return any(_truth(x) for x in gen)


def finset(gen: Iterable[T]) -> Finset[T]:
    return Finset(gen)


def sum_(gen: Iterable[int | Nat | Rat]) -> int | Nat | Rat:
    values = tuple(gen)
    if any(isinstance(x, Rat) for x in values):
        fractions = (_as_fraction(x) for x in values)
        return Rat(builtins.sum(fractions, Fraction(0)))
    total = builtins.sum(int(x) for x in values)
    return Nat(total) if all(isinstance(x, Nat) for x in values) else total


sum = sum_


def prod(gen: Iterable[int | Nat | Rat]) -> int | Nat | Rat:
    result: int | Nat | Rat = Nat(1)
    for value in gen:
        if isinstance(result, Rat):
            result = result * value
        else:
            result = int(result) * int(value)
    return result


def implies(p: Prop, q: Prop) -> bool:
    return not _truth(p) or _truth(q)


def iff(p: Prop, q: Prop) -> bool:
    return _truth(p) == _truth(q)


def monus(a: int, b: int) -> Nat:
    return Nat(max(0, a - b))


def floor(x: Rat) -> Int:
    return Int(x.value.numerator // x.value.denominator)


def theorem(fn: Callable[P, Proof]) -> Callable[P, Proof]:
    @functools.wraps(fn)
    def checked(*args: P.args, **kwargs: P.kwargs) -> Proof:
        result = fn(*args, **kwargs)
        if not isinstance(result, Proof):
            raise TypeError("theorem must return Proof")
        return result

    return cast(Callable[P, Proof], checked)


def given(*hyps: Prop, **named: Prop) -> Proof:
    facts = tuple(hyps) + tuple(named.values())
    if not all(_truth(x) for x in facts):
        raise AssertionError("given hypothesis is false")
    return Proof("given", facts)


def ensures(goal: Prop) -> None:
    if not _truth(goal):
        raise AssertionError("ensures goal is false")


def have(
    prop_or_fn: Prop | Callable[P, Proof], *, by: Proof | None = None
) -> Proof | Callable[P, Proof]:
    if callable(prop_or_fn) and by is None:
        fn = prop_or_fn

        @functools.wraps(fn)
        def checked(*args: P.args, **kwargs: P.kwargs) -> Proof:
            result = fn(*args, **kwargs)
            if not isinstance(result, Proof):
                raise TypeError("have-decorated function must return Proof")
            return result

        return checked
    prop = cast(Prop, prop_or_fn)
    if not _truth(prop):
        raise AssertionError("have proposition is false")
    return Proof("have", (prop,) + (() if by is None else by.facts))


def obtain(witness_or_fact: T) -> T:
    return witness_or_fact


def calc(start: T, *steps: tuple[str, T, object]) -> T:
    current = start
    for step in steps:
        if len(step) < 2:
            raise ValueError("calc step needs relation and right-hand side")
        relation, rhs = step[0], step[1]
        comparisons: dict[str, Callable[[object, object], bool]] = {
            "<=": cast(Callable[[object, object], bool], operator.le),
            "<": cast(Callable[[object, object], bool], operator.lt),
            ">=": cast(Callable[[object, object], bool], operator.ge),
            ">": cast(Callable[[object, object], bool], operator.gt),
            "==": operator.eq,
        }
        ok = comparisons[relation](current, rhs) if relation in comparisons else None
        if ok is None:
            raise ValueError(f"unknown calc relation: {relation}")
        if not ok:
            raise AssertionError(f"calc step failed: {current!r} {relation} {rhs!r}")
        current = rhs
    return current


def induct(n: Nat | int, start: int = 0) -> range:
    return range(start, int(n) + 1)


def qed(goal: Prop | None = None, *, by: Proof | None = None) -> Proof:
    if goal is not None:
        ensures(goal)
    return by if by is not None else Proof("qed")


def todo(msg: str = "") -> Proof:
    return Proof("todo", (Formula(msg or "unfinished"),))


@dataclass(frozen=True)
class _Hint:
    name: str
    args: tuple[object, ...]
    kwargs: dict[str, object]


def _hint(name: str, *args: object, **kwargs: object) -> _Hint:
    return _Hint(name, args, kwargs)


def refl() -> _Hint:
    return _hint("refl")


def simp(*args: object) -> _Hint:
    return _hint("simp", *args)


def ring() -> _Hint:
    return _hint("ring")


def omega(*args: object) -> _Hint:
    return _hint("omega", *args)


def linear(*args: object) -> _Hint:
    return _hint("linear", *args)


def nlinear(*args: object) -> _Hint:
    return _hint("nlinear", *args)


def decide() -> _Hint:
    return _hint("decide")


def double_count(**kw: object) -> _Hint:
    return _hint("double_count", **kw)


def _as_fraction(value: int | Nat | Rat) -> Fraction:
    return value.value if isinstance(value, Rat) else Fraction(int(value))
