# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Executable, nominal mathematical carriers for the first-principles DSL."""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Mapping
from contextvars import ContextVar, Token
from dataclasses import dataclass, field
from fractions import Fraction
from types import MappingProxyType
from typing import Generic, TypeVar, dataclass_transform, final

T = TypeVar("T")
K = TypeVar("K")
V = TypeVar("V")


@dataclass(frozen=True)
class Formula:
    expression: str

    def __bool__(self) -> bool:
        raise TypeError("a symbolic Formula is not a concrete proposition")


@final
@dataclass(frozen=True)
class WitnessedProp:
    truth: bool
    witness: object = None
    bindings: Mapping[str, object] = field(default_factory=dict)

    def __bool__(self) -> bool:
        return self.truth


Prop = bool | Formula | WitnessedProp

DEFAULT_FINITE_HORIZON = 64
_finite_horizon: ContextVar[int] = ContextVar(
    "leanker_finite_horizon", default=DEFAULT_FINITE_HORIZON
)


@final
class _FiniteHorizon:
    def __init__(self, limit: int) -> None:
        if limit < 0:
            raise ValueError("finite horizon must be non-negative")
        self._token: Token[int] | None = None
        self._limit = limit

    def __enter__(self) -> None:
        self._token = _finite_horizon.set(self._limit)

    def __exit__(self, *_: object) -> None:
        if self._token is not None:
            _finite_horizon.reset(self._token)
            self._token = None


def finite_horizon(limit: int) -> _FiniteHorizon:
    return _FiniteHorizon(limit)


@final
@dataclass(frozen=True)
class Proof:
    """Opaque token produced by a checked theorem step."""

    reason: str = ""
    facts: tuple[Prop, ...] = ()


class DomainMeta(type):
    def __iter__(cls) -> Iterator[Nat]:
        iterator = getattr(cls, "_domain_iter", None)
        if iterator is None:
            raise TypeError(f"{cls.__name__} is not a finite runtime domain")
        return iterator()


class Nat(int, metaclass=DomainMeta):
    def __new__(cls, value: object = 0) -> Nat:
        if isinstance(value, (bool, float)) or not isinstance(value, int):
            raise TypeError("Nat requires an int, not float or another machine value")
        if value < 0:
            raise ValueError("Nat cannot be negative")
        return int.__new__(cls, value)

    def __add__(self, other: int) -> Nat:
        return Nat(int(self) + _integer(other))

    def __mul__(self, other: int) -> Nat:
        return Nat(int(self) * _integer(other))

    def __floordiv__(self, other: int) -> Nat:
        return Nat(int(self) // _positive(other))

    def __mod__(self, other: int) -> Nat:
        return Nat(int(self) % _positive(other))

    def __sub__(self, other: object) -> Nat:
        raise TypeError("Nat subtraction is partial; use Int or monus(a, b)")

    @classmethod
    def _domain_iter(cls) -> Iterator[Nat]:
        for n in range(_finite_horizon.get()):
            yield cls(n)


class Int(int):
    def __new__(cls, value: object = 0) -> Int:
        if isinstance(value, (bool, float)) or not isinstance(value, int):
            raise TypeError("Int requires an int, not float")
        return int.__new__(cls, value)


@dataclass(frozen=True)
class Rat:
    value: Fraction

    def __init__(self, p: object = 0, q: object = 1) -> None:
        if (
            isinstance(p, float)
            or isinstance(q, float)
            or not isinstance(p, (int, Fraction))
            or not isinstance(q, int)
        ):
            raise TypeError("Rat rejects float inputs")
        object.__setattr__(self, "value", Fraction(p, q))

    @property
    def numerator(self) -> Int:
        return Int(self.value.numerator)

    @property
    def denominator(self) -> Nat:
        return Nat(self.value.denominator)

    def __add__(self, other: Rat | int) -> Rat:
        return Rat(self.value + _fraction(other))

    def __sub__(self, other: Rat | int) -> Rat:
        return Rat(self.value - _fraction(other))

    def __mul__(self, other: Rat | int) -> Rat:
        return Rat(self.value * _fraction(other))

    def __truediv__(self, other: Rat | int) -> Rat:
        return Rat(self.value / _fraction(other))

    def __neg__(self) -> Rat:
        return Rat(-self.value)

    def __lt__(self, other: Rat | int) -> bool:
        return self.value < _fraction(other)

    def __le__(self, other: Rat | int) -> bool:
        return self.value <= _fraction(other)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Rat) and self.value == other.value

    def __hash__(self) -> int:
        return hash(self.value)

    def __float__(self) -> float:
        return float(self.value)

    def __int__(self) -> int:
        return int(self.value)


@dataclass(frozen=True)
class Real:
    value: Fraction

    def __init__(self, value: int | Rat | Real | Fraction = 0) -> None:
        if isinstance(value, float) or not isinstance(
            value, (int, Rat, Real, Fraction)
        ):
            raise TypeError("Real rejects float inputs")
        object.__setattr__(
            self,
            "value",
            value.value if isinstance(value, (Rat, Real)) else Fraction(value),
        )

    def __add__(self, other: Real | Rat | int) -> Real:
        return Real(self.value + _fraction(other))

    def __mul__(self, other: Real | Rat | int) -> Real:
        return Real(self.value * _fraction(other))

    def __lt__(self, other: Real | Rat | int) -> bool:
        return self.value < _fraction(other)


@dataclass(frozen=True)
class Complex:
    real: Real
    imaginary: Real = Real()

    def __init__(
        self, real: int | Rat | Real = 0, imaginary: int | Rat | Real = 0
    ) -> None:
        object.__setattr__(self, "real", Real(real))
        object.__setattr__(self, "imaginary", Real(imaginary))


@dataclass(frozen=True)
class FinVal:
    value: Nat

    def __init__(self, value: int | Nat) -> None:
        object.__setattr__(self, "value", Nat(value))

    def __int__(self) -> int:
        return int(self.value)

    def __index__(self) -> int:
        return int(self.value)


class Fin(Generic[T]):
    def __init__(self, size: int) -> None:
        if isinstance(size, float) or not isinstance(size, int) or size < 0:
            raise TypeError("Fin size must be a non-negative int")
        self.size = size

    def __iter__(self) -> Iterator[FinVal]:
        return (FinVal(i) for i in range(self.size))


class Finset(Generic[T]):
    def __init__(self, values: Iterable[T] = ()) -> None:
        self._values = frozenset(values)

    def __iter__(self) -> Iterator[T]:
        return iter(self._values)

    def __contains__(self, value: object) -> bool:
        return value in self._values

    def __len__(self) -> int:
        return len(self._values)

    def __repr__(self) -> str:
        return f"Finset({self._values!r})"

    @property
    def card(self) -> Nat:
        return Nat(len(self._values))

    @property
    def powerset(self) -> Finset[Finset[T]]:
        items = tuple(self._values)
        return Finset(
            Finset(items[i] for i in range(len(items)) if mask >> i & 1)
            for mask in range(1 << len(items))
        )

    def __and__(self, other: Finset[T]) -> Finset[T]:
        return Finset(self._values & other._values)

    def __or__(self, other: Finset[T]) -> Finset[T]:
        return Finset(self._values | other._values)

    def __sub__(self, other: Finset[T]) -> Finset[T]:
        return Finset(self._values - other._values)


class Map(Mapping[K, V], Generic[K, V]):
    def __init__(self, values: Mapping[K, V] | Iterable[tuple[K, V]] = ()) -> None:
        self._values = MappingProxyType(dict(values))

    def __getitem__(self, key: K) -> V:
        return self._values[key]

    def __iter__(self) -> Iterator[K]:
        return iter(self._values)

    def __len__(self) -> int:
        return len(self._values)


class BitVec:
    def __init__(self, width: int, value: int = 0) -> None:
        if (
            isinstance(width, float)
            or isinstance(value, float)
            or width <= 0
            or not isinstance(width, int)
            or not isinstance(value, int)
        ):
            raise TypeError("BitVec requires positive width and integer value")
        self.width = width
        self.value = value % (1 << width)

    def _coerce(self, other: BitVec | int) -> int:
        return other.value if isinstance(other, BitVec) else _integer(other)

    def _new(self, value: int) -> BitVec:
        return type(self)(self.width, value)

    def __and__(self, other: BitVec | int) -> BitVec:
        return self._new(self.value & self._coerce(other))

    def __or__(self, other: BitVec | int) -> BitVec:
        return self._new(self.value | self._coerce(other))

    def __xor__(self, other: BitVec | int) -> BitVec:
        return self._new(self.value ^ self._coerce(other))

    def __invert__(self) -> BitVec:
        return self._new(~self.value)

    def __lshift__(self, other: int) -> BitVec:
        return self._new(self.value << _integer(other))

    def __rshift__(self, other: int) -> BitVec:
        return self._new(self.value >> _integer(other))

    def __int__(self) -> int:
        return self.value

    def __eq__(self, other: object) -> bool:
        return (
            isinstance(other, BitVec)
            and self.width == other.width
            and self.value == other.value
        )

    def __hash__(self) -> int:
        return hash((self.width, self.value))


class U64(BitVec):
    def __init__(self, value: int = 0) -> None:
        super().__init__(64, value)

    def _new(self, value: int) -> U64:
        return U64(value)


@dataclass_transform(frozen_default=True)
class Struct:
    def __init_subclass__(cls, **kwargs: object) -> None:
        super().__init_subclass__(**kwargs)
        dataclass(cls, frozen=True)


def _integer(value: int) -> int:
    if isinstance(value, (bool, float)) or not isinstance(value, int):
        raise TypeError("mathematical integer operation requires int")
    return int(value)


def _positive(value: int) -> int:
    value = _integer(value)
    if value <= 0:
        raise ZeroDivisionError("division by zero")
    return value


def _fraction(value: Rat | Real | int) -> Fraction:
    if isinstance(value, (Rat, Real)):
        return value.value
    return Fraction(_integer(value))
