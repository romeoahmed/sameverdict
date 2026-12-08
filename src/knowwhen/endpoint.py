"""Fixed-budget upper tails for unpaired finite populations."""

from collections import Counter
from collections.abc import Iterator, Sequence
from fractions import Fraction
from itertools import product
from math import comb, prod

from knowwhen.bounded import as_fraction

type Rational = int | Fraction
type Mass = dict[Fraction, int]


def bounded_pvalue(
    size: int,
    observed: Sequence[Rational],
    *,
    lower: Rational = Fraction(-1),
    upper: Rational = Fraction(1),
    null_total: Rational = Fraction(0),
    binary: bool = False,
) -> Fraction:
    """Test a bounded total at one fixed uniform look, optionally on two endpoints.

    A binary declaration concerns the entire population. The general bound
    uses the extremal bounded population at the null total.
    """
    if type(binary) is not bool:
        raise ValueError("binary must be a boolean declaration about the population.")
    low, high, cap = map(as_fraction, (lower, upper, null_total))
    values = tuple(map(as_fraction, observed))
    m = len(values)
    if type(size) is not int or size < m or low > high:
        raise ValueError(
            "Expected a population at least as large as the sample and lower <= upper."
        )
    if any(z < low or z > high or (binary and z not in (low, high)) for z in values):
        raise ValueError("An observation is outside the declared support.")
    score = sum(values, Fraction(0))
    if score + (size - m) * low > cap:
        return Fraction(0)
    if cap >= size * high or not m:
        return Fraction(1)

    span = high - low
    successes, remainder = divmod(cap - size * low, span)
    denominator = comb(size, m)
    if binary:
        a = values.count(high)
        return Fraction(
            sum(
                comb(successes, j) * comb(size - successes, m - j)
                for j in range(max(a, m + successes - size), min(m, successes) + 1)
            ),
            denominator,
        )

    # At fixed total, pushing mass to the endpoints maximizes every convex
    # function of a uniform sample sum. At most one ID has intermediate gain.
    interior = int(bool(remainder))
    failures = size - successes - interior
    masses: Counter[Fraction] = Counter()
    for taken in range(min(m, interior) + 1):
        for plus in range(max(0, m - taken - failures), min(successes, m - taken) + 1):
            value = m * low + plus * span + taken * remainder
            masses[value] += comb(successes, plus) * comb(failures, m - taken - plus)
    if score > max(masses):
        return Fraction(0)
    # Minimize E[(X-t)+]/(score-t) at the supporting knots below score.
    tail_count, tail_sum = 0, Fraction(0)
    best = Fraction(1)
    for knot in sorted(masses, reverse=True):
        if knot < score:
            best = min(
                best, (tail_sum - knot * tail_count) / (denominator * (score - knot))
            )
        tail_count += masses[knot]
        tail_sum += knot * masses[knot]
    return best


def _counts(total: int, categories: int) -> Iterator[tuple[int, ...]]:
    if categories == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in _counts(total - first, categories - 1):
            yield (first, *tail)


def _urns(
    size: int, support: tuple[Fraction, ...], sample: tuple[Fraction, ...]
) -> Iterator[tuple[Fraction, Mass]]:
    """Enumerate compatible totals and scaled sample-sum multiplicities."""
    draws = len(sample)
    seen = tuple(sample.count(x) for x in support)
    weight = Fraction(size, draws)
    outcomes = [
        (hist, weight * sum(x * k for x, k in zip(support, hist, strict=True)))
        for hist in _counts(draws, len(support))
    ]
    for remaining in _counts(size - draws, len(support)):
        counts = tuple(i + j for i, j in zip(seen, remaining, strict=True))
        total = sum((x * k for x, k in zip(support, counts, strict=True)), Fraction(0))
        mass: Counter[Fraction] = Counter()
        for hist, score in outcomes:
            ways = prod(comb(n, k) for n, k in zip(counts, hist, strict=True))
            if ways:
                mass[score] += ways
        yield total, mass


def stratified_pvalue(
    sizes: Sequence[int],
    supports: Sequence[Sequence[Rational]],
    samples: Sequence[Sequence[Rational]],
    *,
    null_total: Rational = Fraction(0),
) -> Fraction:
    """Exact null envelope for the Horvitz-Thompson upper tail in small strata.

    Freeze a finite gain alphabet and a positive uniform draw count in each
    nonempty stratum. The draws in different strata must be independent.
    """
    cap = as_fraction(null_total)
    threshold, denominator = Fraction(0), 1
    families = []
    for n, alphabet, observed in zip(sizes, supports, samples, strict=True):
        support = tuple(map(as_fraction, alphabet))
        sample = tuple(map(as_fraction, observed))
        m = len(sample)
        if type(n) is not int or not (0 < m <= n or m == n == 0):
            raise ValueError("Each nonempty stratum requires a positive fixed sample.")
        if (
            not support
            or len(set(support)) != len(support)
            or set(sample).difference(support)
        ):
            raise ValueError(
                "Expected a distinct finite alphabet containing the observations."
            )
        if m:
            families.append(tuple(_urns(n, support, sample)))
            threshold += Fraction(n, m) * sum(sample)
            denominator *= comb(n, m)
    largest = 0
    for urns in product(*families):
        if sum(total for total, _ in urns) <= cap:
            tails = product(*(mass.items() for _, mass in urns))
            tail = sum(
                prod(w for _, w in draw)
                for draw in tails
                if sum(x for x, _ in draw) >= threshold
            )
            largest = max(largest, tail)
            if largest == denominator:
                break
    return Fraction(largest, denominator)
