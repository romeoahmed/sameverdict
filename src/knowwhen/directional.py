"""One-sided sign prediction with neutral bets on zero observations."""

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import comb


@lru_cache(maxsize=16384)
def _predictive(a: int, b: int) -> Fraction:
    """Histogram mass from a uniform prior on positive-sign rates in [1/2, 1]."""
    h = a + b
    return Fraction(sum(comb(h + 1, j) for j in range(a + 1)), (h + 1) * 2**h)


@dataclass(frozen=True, slots=True)
class _Sample:
    a: int
    b: int
    h: int
    low: int
    high: int


@lru_cache(maxsize=16384)
def _envelope(urn, d: int, *, witness: bool = False) -> Fraction:
    """Maximize sign histogram mass subject to gain <= d, or try a few urns."""
    lo, hi = max(urn.low, 2 * urn.a - d), urn.high
    if lo > hi:
        return Fraction(0)
    if urn.h == 0 or lo == urn.h:
        return Fraction(1)
    totals = (lo, (lo + hi) // 2, hi) if witness else range(lo, hi + 1)
    best = Fraction(0)
    for t in totals:
        k = min(urn.a * (t + 1) // urn.h, (t + d) // 2, t - urn.b)
        numerator = comb(k, urn.a) * comb(t - k, urn.b)
        denominator = comb(t, urn.h)
        if numerator * best.denominator > denominator * best.numerator:
            best = Fraction(numerator, denominator)
    return best


def directional_pass(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    *,
    binary: bool = False,
) -> bool:
    """Test the joint null by predicting only the signs of discordances."""
    if not isinstance(alpha, Fraction) or not 0 < alpha < 1:
        raise ValueError("Alpha must lie strictly between zero and one.")

    def sample(n: int, data: Sequence[int], two: bool) -> _Sample:
        if (
            type(n) is not int
            or n < len(data)
            or any(type(x) is not int or x not in (-1, 0, 1) for x in data)
        ):
            raise ValueError("Invalid signed sample or population size.")
        plus, minus = data.count(1), data.count(-1)
        h = plus + minus
        if two and h != len(data):
            raise ValueError("Binary prediction disagreements cannot yield zero gain.")
        return _Sample(plus, minus, h, n if two else h, n - len(data) + h)

    a, b = sample(s, single, binary), sample(r, paired, False)
    return _directional(a, b, alpha)


@lru_cache(maxsize=32768)
def _directional(a: _Sample, b: _Sample, alpha: Fraction) -> bool:
    threshold = alpha * _predictive(a.a, a.b) * _predictive(b.a, b.b)
    # Every compatible null is covered by some D_S <= d, D_P <= -d.
    low = 2 * a.a - a.high
    high = min(a.high - 2 * a.b, b.high - 2 * b.a)
    if low > high:
        return True
    for d in {low, high, max(low, min(high, 0)), (low + high) // 2}:
        if _envelope(a, d, witness=True) * _envelope(b, -d, witness=True) > threshold:
            return False

    def search(l: int, u: int, left: Fraction, right: Fraction) -> bool:
        # The rectangle bound is exact when l == u.
        if left * right <= threshold:
            return True
        if l == u:
            return False
        mid = (l + u) // 2
        return search(l, mid, _envelope(a, mid), right) and search(
            mid + 1, u, left, _envelope(b, -mid - 1)
        )

    return search(low, high, _envelope(a, high), _envelope(b, -low))
