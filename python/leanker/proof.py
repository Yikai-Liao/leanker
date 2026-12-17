# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Finite executable proof combinators."""

from __future__ import annotations

import builtins
import functools
import operator
import types
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from fractions import Fraction
from typing import ParamSpec, TypeVar, cast, overload

from .carriers import Finset, Formula, Int, Nat, Proof, Prop, Rat, WitnessedProp

P = ParamSpec("P")
T = TypeVar("T")
R = TypeVar("R")


def _truth(value: Prop) -> bool:
    return value if isinstance(value, bool) else bool(value)


def _bindings(it: object) -> dict[str, object]:
    if isinstance(it, types.GeneratorType) and it.gi_frame is not None:
        return {k: v for k, v in it.gi_frame.f_locals.items() if not k.startswith(".")}
    return {}


def forall(gen: Iterable[Prop]) -> WitnessedProp:
    it = iter(gen)
    for item in it:
        if not _truth(item):
            bindings = (
                dict(item.bindings)
                if isinstance(item, WitnessedProp)
                else _bindings(it)
            )
            return WitnessedProp(False, next(iter(bindings.values()), None), bindings)
    return WitnessedProp(True)


@overload
def exists(gen_or_domain: Iterable[Prop], /) -> WitnessedProp: ...


@overload
def exists(
    gen_or_domain: Iterable[T], pred: Callable[[T], Prop], /
) -> WitnessedProp: ...


def exists(
    gen_or_domain: Iterable[object], pred: Callable[..., Prop] | None = None
) -> WitnessedProp:
    it = iter(gen_or_domain)
    for item in it:
        result = pred(item) if pred is not None else cast(Prop, item)
        if _truth(result):
            bindings = _bindings(it)
            witness = item if pred is not None else next(iter(bindings.values()), None)
            return WitnessedProp(True, witness, bindings)
    return WitnessedProp(False)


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
        raise _counterexample("given hypothesis is false", facts)
    return Proof("given", facts)


def ensures(goal: Prop) -> None:
    if not _truth(goal):
        raise _counterexample("ensures goal is false", (goal,))


def _as_proof(by: Proof | _Hint | None) -> Proof | None:
    return Proof(by.name) if isinstance(by, _Hint) else by


def have(
    prop_or_fn: Prop | Callable[P, Proof], *, by: Proof | _Hint | None = None
) -> Proof | Callable[P, Proof]:
    by = _as_proof(by)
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
        raise _counterexample("have proposition is false", (prop,))
    return Proof("have", (prop,) + (() if by is None else by.facts))


def _counterexample(message: str, props: Iterable[Prop]) -> AssertionError:
    from . import CounterexampleError

    prop = next(
        (
            x
            for x in props
            if isinstance(x, WitnessedProp) and not x.truth and x.bindings
        ),
        None,
    )
    if isinstance(prop, WitnessedProp):
        return CounterexampleError(
            f"{message}; counterexample: {dict(prop.bindings)!r}",
            counterexample=prop.bindings,
        )
    return AssertionError(message)


def obtain(hex_or_pair: object) -> tuple[object, Proof]:
    if (
        isinstance(hex_or_pair, Proof)
        and hex_or_pair.facts
        and isinstance(hex_or_pair.facts[0], WitnessedProp)
    ):
        hex_or_pair = hex_or_pair.facts[0]
    if isinstance(hex_or_pair, WitnessedProp):
        if not hex_or_pair.truth:
            from . import CounterexampleError

            raise CounterexampleError(
                "existential witness does not exist",
                counterexample=hex_or_pair.bindings,
            )
        return hex_or_pair.witness, Proof("obtain", (hex_or_pair,))
    if (
        isinstance(hex_or_pair, tuple)
        and len(hex_or_pair) == 2
        and isinstance(hex_or_pair[1], Proof)
    ):
        return hex_or_pair
    if hex_or_pair is False:
        from . import CounterexampleError

        raise CounterexampleError(
            "existential witness does not exist", counterexample={}
        )
    return hex_or_pair, Proof("obtain", (cast(Prop, hex_or_pair),))


def calc(start: T, *steps: tuple[str, T, object]) -> Proof:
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
    return Proof("calc")


def induct(n: Nat | int, start: int = 0) -> range:
    return range(start, int(n) + 1)


def qed(goal: Prop | None = None, *, by: Proof | _Hint | None = None) -> Proof:
    by = _as_proof(by)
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
