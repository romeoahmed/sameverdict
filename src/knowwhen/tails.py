"""Exact conditional sign tests for uniform draws from a finite population."""

from fractions import Fraction
from math import comb


def _upper_tail(total: int, successes: int, draws: int, threshold: int) -> Fraction:
    """Sum integer hypergeometric masses with their common denominator."""
    if threshold <= max(0, draws - (total - successes)):
        return Fraction(1)
    if threshold > min(successes, draws):
        return Fraction(0)
    numerator = sum(
        comb(successes, j) * comb(total - successes, draws - j)
        for j in range(threshold, min(successes, draws) + 1)
    )
    return Fraction(numerator, comb(total, draws))


def shifted_pvalue(
    positive: int, negative: int, *, sampled: int, population: int, null_gain: int = 0
) -> Fraction:
    """Test total gain <= null_gain at a fixed look, conditional on discordance."""
    h = positive + negative
    if min(positive, negative) < 0 or not h <= sampled <= population:
        raise ValueError("Invalid signed counts or sample size.")
    lo, hi = max(h, -null_gain), population - sampled + h
    if lo > hi:
        return Fraction(0)
    if positive == 0 or h <= null_gain:
        return Fraction(1)

    first = lo + (lo + null_gain) % 2
    last = hi - (hi + null_gain) % 2
    if first > last:
        return _upper_tail(lo, (lo + null_gain) // 2, h, positive)

    # Along this parity the sign of each two-step increment is affine in t.
    slope = 2 * positive - h - 1 - 2 * null_gain
    if slope < 0:
        # First boundary total with a nonpositive increment, rounded up to parity.
        root = -(null_gain * (h + 1) // slope) - 2
        peak = max(first, min(last, root + (root - first) % 2))
        candidates = (peak,)
    else:
        candidates = (first, last)
    return max(_upper_tail(t, (t + null_gain) // 2, h, positive) for t in candidates)


def affordable_looks(
    population: int, budget: int, *, unit_cost: int = 2
) -> tuple[int, ...]:
    """Schedule doubling looks from eight units and the final affordable look."""
    if population < 0 or budget < 0 or unit_cost < 1:
        raise ValueError("Sizes must be nonnegative and unit cost positive.")
    limit = min(population, budget // unit_cost)
    looks = []
    look = 8
    while look < limit:
        looks.append(look)
        look *= 2
    if limit:
        looks.append(limit)
    return tuple(looks)
