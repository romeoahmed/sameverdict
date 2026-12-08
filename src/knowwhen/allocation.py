"""Predictable purchases from two finite strata with different label prices."""

from collections.abc import Sequence
from enum import StrEnum
from fractions import Fraction
from typing import assert_never


class Allocation(StrEnum):
    """Frozen choice of which stratum to buy next."""

    SINGLE = "single"
    PROPORTIONAL = "proportional"
    VARIANCE = "variance"
    INFORMATION = "information"
    POOLED = "pooled"


type Histories = Sequence[Sequence[int]]
COSTS = (1, 2)


def priority(size: int, gains: Sequence[int], cost: int) -> Fraction:
    """Estimate variance reduction per label with two pseudo-observations."""
    m = len(gains)
    numerator = (sum(z * z for z in gains) + 2) * (m + 2) - sum(gains) ** 2
    return Fraction(size**2 * numerator, cost * (m + 1) * (m + 2) ** 3)


def _variance(sizes: Sequence[int], gains: Histories) -> list[Fraction]:
    return [
        priority(n, z, cost) for n, z, cost in zip(sizes, gains, COSTS, strict=True)
    ]


def information(sizes: Sequence[int], gains: Histories) -> list[Fraction]:
    """Score a one-step log-growth bound at a constrained quadratic null fit."""
    remaining = [n - len(z) for n, z in zip(sizes, gains, strict=True)]
    # Two positive and one negative pseudo-observation regularize the alternative.
    mean = [Fraction(sum(z) + 1, len(z) + 3) for z in gains]
    variance = [
        Fraction(sum(v * v for v in z) + 3, len(z) + 3) - p * p
        for z, p in zip(gains, mean, strict=True)
    ]
    excess = sum(map(sum, gains)) + sum(
        n * p for n, p in zip(remaining, mean, strict=True)
    )
    if excess <= 0:
        return _variance(sizes, gains)
    slopes = [
        n * v / (len(z) + 1) for n, v, z in zip(remaining, variance, gains, strict=True)
    ]
    active = {i for i, n in enumerate(remaining) if n}
    displacement = [Fraction(0), Fraction(0)]
    while active:
        scale = excess / sum((remaining[i] * slopes[i] for i in active), Fraction())
        clipped = {i for i in active if scale * slopes[i] > 1 + mean[i]}
        for i in active:
            displacement[i] = min(1 + mean[i], scale * slopes[i])
        if not clipped:
            break
        excess -= sum(remaining[i] * displacement[i] for i in clipped)
        active -= clipped
    values = []
    for d, v, cost in zip(displacement, variance, COSTS, strict=True):
        second = v + d * d
        bet = min(Fraction(1, 4), d / (2 * second))
        values.append((bet * d - bet * bet * second) / cost)
    return values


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
        case Allocation.SINGLE:
            return available[0]
        case Allocation.PROPORTIONAL:
            scores = [
                Fraction(n, len(z) + 1) for n, z in zip(sizes, gains, strict=True)
            ]
        case Allocation.VARIANCE:
            scores = _variance(sizes, gains)
        case Allocation.INFORMATION:
            scores = information(sizes, gains)
        case _:
            assert_never(allocation)
    return max(available, key=scores.__getitem__)
