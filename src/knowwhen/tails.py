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


def fixed_pass(s: int, r: int, singles, pairs, alpha: Fraction) -> bool:
    """Test a fixed allocation by intersecting all compatible null gain splits."""
    if not isinstance(alpha, Fraction) or not 0 < alpha < 1:
        raise ValueError("Expected an exact level in (0,1).")

    def p(size, z, bound):
        return shifted_pvalue(
            z.count(1), z.count(-1), sampled=len(z), population=size, null_gain=bound
        )

    if len(singles) == s:
        return p(r, pairs, -sum(singles)) <= alpha
    if len(pairs) == r:
        return p(s, singles, -sum(pairs)) <= alpha
    t = alpha / 4

    # p_S(d) increases with d, p_P(-d) decreases. The intersection on
    # which both exceed t is an integer interval, possibly empty.
    def first(low, high, condition):
        while low < high:
            mid = (low + high) // 2
            if condition(mid):
                high = mid
            else:
                low = mid + 1
        return low

    lower, upper = max(-s, -r), min(s, r)
    # Every null is in a rectangle D_S<=d, D_P<=-d within these bounds.
    left = first(lower, upper + 1, lambda d: p(s, singles, d) > t)
    right = first(lower, upper + 1, lambda d: p(r, pairs, -d) <= t) - 1
    if left > right:
        return True
    both = max(p(s, singles, right), p(r, pairs, -left))
    return (both - t) ** 2 <= alpha - 2 * t + t * t
