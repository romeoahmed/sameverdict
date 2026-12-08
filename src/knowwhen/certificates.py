"""Exact, time-uniform evidence for a change on two finite strata."""

from collections.abc import Sequence
from fractions import Fraction
from functools import lru_cache
from math import comb

from knowwhen.directional import directional_pass

__all__ = ["bounded_pass", "directional_pass", "joint_pass"]


def _counts(size: int, observations: Sequence[int], binary: bool):
    """Validate the population and return observed sign counts."""
    if (
        type(size) is not int
        or size < len(observations)
        or any(type(x) is not int or x not in (-1, 0, 1) for x in observations)
    ):
        raise ValueError("Invalid signed sample or population size.")
    pos, neg = observations.count(1), observations.count(-1)
    zero = len(observations) - pos - neg
    if binary and zero:
        raise ValueError("Binary prediction disagreements cannot yield zero gain.")

    return pos, neg, zero


@lru_cache(maxsize=512)
def _profile(size: int, pos: int, neg: int, zero: int, binary: bool):
    profile = {}
    left = size - pos - neg - zero
    for gain in range(pos - neg - left, pos - neg + left + 1):
        low = max(neg, pos - gain)
        high = (size - gain - zero) // 2
        if binary:
            if (size - gain) % 2:
                continue
            low = high

        def mass(k: int, d: int = gain) -> int:
            return comb(k, neg) * comb(k + d, pos) * comb(size - 2 * k - d, zero)

        while low < high:
            mid = (low + high) // 2
            if mass(mid) < mass(mid + 1):
                low = mid + 1
            else:
                high = mid
        profile[gain] = mass(low)
    return profile


def joint_pass(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    *,
    binary: bool = False,
) -> bool:
    """Test nonpositive total gain at any predictable allocation and stopping time."""
    if not isinstance(alpha, Fraction) or not 0 < alpha < 1:
        raise ValueError("Alpha must lie strictly between zero and one.")
    a = _counts(s, single, binary)
    b = _counts(r, paired, False)
    return _symmetric(s, r, a, b, alpha, binary)


@lru_cache(maxsize=32768)
def _symmetric(s, r, a, b, alpha, binary):
    m, n = sum(a), sum(b)
    categories = 2 if binary else 3
    numer = alpha * comb(s, m) * comb(r, n)
    scale = comb(m + categories - 1, categories - 1) * comb(n + 2, 2)

    def witness(size, counts, cap, two):
        plus, minus, zero = counts
        lo = max(plus + minus, 2 * plus - cap, size if two else 0)
        hi = size - zero
        if lo > hi:
            return 0
        empirical = size * (plus + minus) // max(1, sum(counts))
        total = max(lo, min(hi, empirical))
        p = min(
            total - minus,
            plus * (total + 1) // max(1, plus + minus),
            (total + cap) // 2,
        )
        return comb(p, plus) * comb(total - p, minus) * comb(size - total, zero)

    a_est = s * (a[0] - a[1]) // max(1, m)
    b_est = r * (b[0] - b[1]) // max(1, n)
    for d in (0, a_est, -b_est, (a_est - b_est) // 2):
        if witness(s, a, d, binary) * witness(r, b, -d, False) * scale > numer:
            return False
    first = _profile(s, *a, binary)
    second = iter(_profile(r, *b, False).items())
    item = next(second, None)
    best = maximum = 0
    for gain in reversed(first):
        while item is not None and item[0] <= -gain:
            best = max(best, item[1])
            item = next(second, None)
        maximum = max(maximum, first[gain] * best)
    return numer >= scale * maximum


def _upper_capital(
    size: int, observed: Sequence[Fraction], total: Fraction, adaptive: bool
):
    """One-sided betting capital for a stratum with total at most total."""
    if total < -size:
        return None
    capital = Fraction(1)
    seen = Fraction(0)
    score, variation = Fraction(1), Fraction(4)
    for t, value in enumerate(observed):
        mean = min(Fraction(1), (total - seen) / (size - t))
        residual = value - mean
        bet = (
            min(Fraction(1, 2), max(Fraction(0), score / variation))
            if adaptive
            else Fraction(1, 4)
        )
        capital *= 1 + bet * residual
        score += residual
        variation += residual**2
        seen += value
        if seen - (size - t - 1) > total:
            return None
    return capital


def bounded_pass(
    s: int,
    r: int,
    single: Sequence[Fraction],
    paired: Sequence[Fraction],
    alpha: Fraction,
    *,
    boxes: int = 8,
    adaptive: bool = False,
) -> bool:
    """Certify bounded rational gains using a finite cover of the composite null."""
    if (
        not isinstance(alpha, Fraction)
        or not 0 < alpha < 1
        or type(boxes) is not int
        or boxes < 1
    ):
        raise ValueError("Invalid alpha or number of intervals.")
    for size, observed in ((s, single), (r, paired)):
        if (
            type(size) is not int
            or size < len(observed)
            or any(type(z) not in (int, Fraction) or not -1 <= z <= 1 for z in observed)
        ):
            raise ValueError("Invalid bounded sample or population size.")
    if len(single) == s and len(paired) == r:
        return sum(single) + sum(paired) > 0
    for j in range(boxes):
        low = Fraction(s * (2 * j - boxes), boxes)
        high = Fraction(s * (2 * (j + 1) - boxes), boxes)
        e1 = _upper_capital(s, single, high, adaptive)
        e2 = _upper_capital(r, paired, -low, adaptive)
        if e1 is not None and e2 is not None and alpha * e1 * e2 < 1:
            return False
    return True
