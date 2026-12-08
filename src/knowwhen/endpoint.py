"""Fixed-budget upper tails for unpaired finite populations."""

from bisect import bisect_left
from collections import Counter
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, lcm, prod

from knowwhen.validation import as_fraction, is_natural, validate_bool

type Rational = int | Fraction
type Mass = dict[Fraction, int]


@dataclass(frozen=True, slots=True)
class _StopLoss:
    """Supporting knots of the stop-loss transform in integer lattice units."""

    scale: int
    maximum: int
    denominator: int
    # At each knot store the mass and first moment strictly above it.
    segments: tuple[tuple[int, int, int], ...]

    def pvalue(self, score: Fraction) -> Fraction:
        scaled = score * self.scale
        if scaled > self.maximum:
            return Fraction(0)
        # The derivative on the right of a knot has the sign of
        # E[X | X > knot] - score. Conditional tail means increase.
        a, b = scaled.as_integer_ratio()
        index = bisect_left(self.segments, 0, key=lambda row: row[2] * b - a * row[1])
        if index == len(self.segments):
            return Fraction(1)
        knot, count, moment = self.segments[index]
        if scaled <= knot:
            return Fraction(1)
        return min(
            Fraction(1),
            Fraction((moment - knot * count) * b, self.denominator * (a - b * knot)),
        )


@lru_cache(maxsize=8)
def _stop_loss(
    widths: tuple[tuple[Fraction, int], ...], draws: int, cap: Fraction
) -> _StopLoss:
    """Build one extremal sample-sum law for all ranks of the frozen design."""
    scale = lcm(cap.denominator, *(w.denominator for w, _ in widths))
    room = int(cap * scale)
    size = sum(n for _, n in widths)
    # Keys count selected full-width entries and their total in lattice units.
    states = {(0, 0): 1}
    filled = 0
    for width, multiplicity in widths:
        if not room or not width:
            break
        step = int(width * scale)
        n = min(multiplicity, room // step)
        if n:
            choices = tuple(comb(n, j) for j in range(min(n, draws) + 1))
            next_states: Counter[tuple[int, int]] = Counter()
            for (count, score), weight in states.items():
                for j in range(min(n, draws - count) + 1):
                    next_states[count + j, score + step * j] += weight * choices[j]
            states = dict(next_states)
            room -= n * step
            filled += n
        if n < multiplicity:
            break

    # All other entries are zero, except for a single possible partial entry.
    zeros = size - filled - bool(room)
    completions = tuple(comb(zeros, k) for k in range(min(zeros, draws) + 1))
    mass: Counter[int] = Counter()
    for (count, score), weight in states.items():
        k = draws - count
        if k <= zeros:
            mass[score] += weight * completions[k]
        if room and 1 <= k <= zeros + 1:
            mass[score + room] += weight * completions[k - 1]

    count, moment = 0, 0
    segments = []
    for knot in sorted(mass, reverse=True):
        if count:
            segments.append((knot, count, moment))
        count += mass[knot]
        moment += knot * mass[knot]
    return _StopLoss(scale, max(mass), count, tuple(reversed(segments)))


def bounded_pvalue(
    widths: Sequence[Rational],
    observed: Sequence[Rational],
    *,
    null_total: Rational,
    binary: bool = False,
) -> Fraction:
    """Test a fixed uniform sample sum using frozen, row-minimum-shifted widths.

    Each population value lies in [0, widths[i]]. With a binary declaration
    every value is either zero or the largest width, giving an exact tail.
    Otherwise the extremal bounded population supplies a stop-loss upper bound.
    """
    validate_bool(binary, "binary")
    cap = as_fraction(null_total)
    histogram = Counter(map(as_fraction, widths))
    width = max(histogram, default=Fraction())
    if min(histogram, default=Fraction()) < 0:
        raise ValueError("Row widths must be nonnegative.")
    if binary and set(histogram).difference((0, width)):
        raise ValueError("Binary support requires a common nonzero width.")
    size, m = len(widths), len(observed)
    values = tuple(map(as_fraction, observed))
    if m > size:
        raise ValueError("Sample exceeds the frozen population size.")
    if any(z < 0 or z > width or (binary and z not in (0, width)) for z in values):
        raise ValueError("An observation is outside the declared support.")
    score = sum(values, Fraction())
    if score > cap:
        return Fraction(0)
    if not m or not width:
        return Fraction(1)
    if binary:
        successes = min(histogram[width], cap // width)
        a = values.count(width)
        return Fraction(
            sum(
                comb(successes, j) * comb(size - successes, m - j)
                for j in range(max(a, m + successes - size), min(m, successes) + 1)
            ),
            comb(size, m),
        )
    groups = tuple(sorted(histogram.items(), reverse=True))
    capacity = sum((w * n for w, n in groups), Fraction())
    return _stop_loss(groups, m, min(cap, capacity)).pvalue(score)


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
        if not is_natural(n) or not (0 < m <= n or m == n == 0):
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
