"""Exact numeric inputs and type-sensitive equality at audit boundaries."""

from dataclasses import fields, is_dataclass
from fractions import Fraction
from typing import TypeGuard

DEFAULT_ALPHA = Fraction(1, 20)


def is_natural(value: object) -> TypeGuard[int]:
    """Recognize a nonnegative built-in integer, excluding booleans."""
    return type(value) is int and value >= 0


def validate_bool(value: bool, name: str) -> None:
    """Require an actual Boolean for a declared design switch."""
    if type(value) is not bool:
        raise ValueError(f"{name} must be a boolean, got {value!r}")


def as_fraction(value: Fraction | int) -> Fraction:
    """Keep rational inputs exact and reject implicit floating-point conversions."""
    if type(value) not in (Fraction, int):
        raise ValueError(f"expected an exact rational value, got {value!r}")
    return Fraction(value)


def validate_level(alpha: Fraction, name: str = "alpha") -> None:
    """Require an exact probability strictly between zero and one."""
    if not isinstance(alpha, Fraction) or not 0 < alpha < 1:
        raise ValueError(f"{name} must be a Fraction in (0, 1), got {alpha!r}")


def exactly_equal(left: object, right: object) -> bool:
    """Compare frozen records and tuples without coercing numeric field types."""
    if type(left) is not type(right):
        return False
    if is_dataclass(left) and not isinstance(left, type):
        return all(
            exactly_equal(getattr(left, f.name), getattr(right, f.name))
            for f in fields(left)
        )
    if isinstance(left, tuple) and isinstance(right, tuple):
        return len(left) == len(right) and all(
            exactly_equal(a, b) for a, b in zip(left, right, strict=True)
        )
    return left == right
