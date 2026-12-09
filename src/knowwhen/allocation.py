"""Predictable purchases from two finite strata with different label prices."""

from collections.abc import Sequence
from enum import StrEnum
from fractions import Fraction
from typing import assert_never


class Allocation(StrEnum):
    """Frozen choice of which stratum to buy next."""

    PROPORTIONAL = "proportional"
    VARIANCE = "variance"
    POOLED = "pooled"


type Histories = Sequence[Sequence[int]]
COSTS = (1, 2)


def priority(size: int, gains: Sequence[int], cost: int) -> Fraction:
    """Estimate variance reduction per label with two pseudo-observations."""
    m = len(gains)
    numerator = (sum(z * z for z in gains) + 2) * (m + 2) - sum(gains) ** 2
    return Fraction(size**2 * numerator, cost * (m + 1) * (m + 2) ** 3)


def select(
    allocation: Allocation,
    sizes: Sequence[int],
    gains: Histories,
    available: Sequence[int],
) -> int:
    """Choose an affordable stratum from purchases already made."""
    match allocation:
        case Allocation.POOLED:
            raise ValueError("Pooled sampling requires a uniform permutation.")
        case Allocation.PROPORTIONAL:
            scores = [
                Fraction(n, len(z) + 1) for n, z in zip(sizes, gains, strict=True)
            ]
        case Allocation.VARIANCE:
            scores = [
                priority(size, z, cost)
                for size, z, cost in zip(sizes, gains, COSTS, strict=True)
            ]
        case _:
            assert_never(allocation)
    return max(available, key=scores.__getitem__)
