"""Count first-decisive prefixes once, then choose how to complete or weight them."""

from collections import Counter, defaultdict
from collections.abc import Iterator
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cache, lru_cache
from itertools import pairwise
from math import comb, perm
from typing import NamedTuple

from sameverdict import Rule, Schedule

type Histogram = tuple[int, int, int]  # wins, ties, losses
type Purchase = tuple[int, int]  # feedback rounds, units bought


class Outcome(NamedTuple):
    stop: int
    rounds: int
    paid: int
    approved: bool


def _blocks(k: int, limits: Histogram) -> Iterator[tuple[int, int, int, int]]:
    """Histograms fitting the remaining counts and their distinct orderings."""
    wins, ties, losses = limits
    for a in range(max(0, k - ties - losses), min(k, wins) + 1):
        for z in range(max(0, k - a - losses), min(k - a, ties) + 1):
            yield a, z, k - a - z, comb(k, a) * comb(k - a, z)


@lru_cache(maxsize=2)
def _prefixes(
    rule: Rule, schedule: Schedule, limits: Histogram, static: bool = False
) -> dict[Histogram, Counter[Purchase]]:
    """Group serial prefixes by histogram and the purchase that covers the stop.

    A request is paid for in full. Inside it we can skip to the next
    possible decision, but must keep the paid endpoint until then.
    """
    m = rule.size
    if len(schedule.prices) != m:
        raise ValueError("Supply one price per panel position.")
    fixed = dict(pairwise((0, *schedule.checkpoints(rule.minimum)))) if static else {}
    wins, ties, losses = limits

    @cache
    def blocks(k: int) -> list[tuple[int, int, int, int]]:
        return list(_blocks(k, limits))

    rows = [defaultdict[tuple[int, int, int, int], int](int) for _ in range(m + 1)]
    rows[0][0, 0, 0, 0] = 1
    ends = defaultdict[Histogram, Counter[Purchase]](Counter)
    for t, row in enumerate(rows):
        for (a, z, r, paid), paths in row.items():
            b = t - a - z
            gap = min(rule.gaps(a, z, b))
            if gap == 0:
                ends[a, z, b][r, paid] += paths
                continue
            if paid == t:
                paid = fixed[t] if static else schedule.end(t, gap)
                r += 1
            step = min(gap, paid - t)
            dest = rows[t + step]
            for w, u, l, ways in blocks(step):
                if a + w <= wins and z + u <= ties and b + l <= losses:
                    dest[a + w, z + u, r, paid] += ways * paths
        row.clear()
    return dict(ends)


def _all(
    rule: Rule, schedule: Schedule | None, binary: bool
) -> dict[Histogram, Counter[Purchase]]:
    """Share counts across populations with the same cutoff table and order policy."""
    m = rule.size
    return _prefixes(rule, schedule or Schedule((1,) * m), (m, 0 if binary else m, m))


def purchases_given_stop(
    rule: Rule,
    stop: int,
    approved: bool,
    ties: int,
    *,
    schedule: Schedule | None = None,
) -> dict[Purchase, Fraction]:
    """Law of (rounds, units paid) given a serial entry under exchangeable order.

    The deciding quota is met exactly. Count ties through the serial stop,
    even when the proposed schedule would buy past it. The default buys
    the smaller gap, with unlimited capacity and no extra purchases.
    """
    m = rule.size
    if not 0 <= ties <= stop <= m:
        raise ValueError("Expected ties <= stop <= panel size.")
    wins = rule.cutoffs[m - ties] - (0 if approved else m + 1 - stop)
    counts = _all(rule, schedule, ties == 0).get((wins, ties, stop - ties - wins))
    if not counts:
        raise ValueError("This serial entry is impossible under the given rule.")
    total = counts.total()
    return {purchase: Fraction(n, total) for purchase, n in counts.items()}


def ordered_draws(
    rule: Rule, population: Histogram, schedule: Schedule | None = None
) -> Counter[Outcome]:
    """Joint law before normalization under a uniform ordered sample of IDs."""
    n, m = sum(population), rule.size
    wins, ties, losses = ([perm(k, i) for i in range(m + 1)] for k in population)
    suffixes = [perm(n - t, m - t) for t in range(m + 1)]
    result = Counter[Outcome]()
    for (a, z, b), purchases in _all(rule, schedule, population[1] == 0).items():
        t = a + z + b
        weight = wins[a] * ties[z] * losses[b] * suffixes[t]
        if weight:
            approved = a >= rule.cutoffs[m - z]
            for (r, paid), count in purchases.items():
                result[Outcome(t, r, paid, approved)] += count * weight
    assert result.total() == perm(n, m)
    return result


@dataclass
class Profile:
    """Counts for one histogram, weighted by the number of placements."""

    round_counts: Counter[int] = field(default_factory=Counter)
    label_sum: int = 0

    @property
    def rounds(self) -> Fraction:
        return Fraction(
            sum(r * n for r, n in self.round_counts.items()), self.round_counts.total()
        )

    @property
    def labels(self) -> Fraction:
        return Fraction(self.label_sum, self.round_counts.total())

    def misses(self, deadline: int) -> int:
        """Number of orders that need further feedback after the deadline."""
        return sum(n for r, n in self.round_counts.items() if r > deadline)

    def percentile(self, percent: int) -> int:
        """First round by which at least this percentage of placements have stopped."""
        target = self.round_counts.total() * percent
        done = 0
        for r, count in sorted(self.round_counts.items()):
            done += count
            if 100 * done >= target:
                return r
        raise ValueError("Percent must be at most 100.")


def ordered_probability(
    m: int, population: Histogram, counts: dict[Histogram, int]
) -> Fraction:
    """Weight each successful vote word by its number of distinct ID assignments."""
    wins, ties, losses = ([perm(c, i) for i in range(m + 1)] for c in population)
    successes = sum(
        k * wins[a] * ties[z] * losses[b] for (a, z, b), k in counts.items()
    )
    return Fraction(successes, perm(sum(population), m))


def profiles(
    rule: Rule,
    *,
    extra: int = 0,
    static: bool = False,
    capacity: int | None = None,
    population: Histogram | None = None,
) -> dict[Histogram, Profile]:
    """Count orders for each histogram attainable from the given population.

    Omit the population to cover every panel. A census has just one histogram.
    """
    m = rule.size
    schedule = Schedule((1,) * m, extra, capacity)
    limits = population or (m, m, m)
    result = defaultdict[Histogram, Profile](Profile)
    # Append the unread suffix in one step. Its order changes neither the
    # decision nor the charge, even if the final request overshot the stop.
    for (a, z, b), purchases in _prefixes(rule, schedule, limits, static).items():
        remaining = limits[0] - a, limits[1] - z, limits[2] - b
        for w, u, l, ways in _blocks(m - a - z - b, remaining):
            profile = result[a + w, z + u, b + l]
            for (r, paid), n in purchases.items():
                profile.round_counts[r] += n * ways
                profile.label_sum += paid * n * ways
    for (a, z, _), profile in result.items():
        assert profile.round_counts.total() == comb(m, a) * comb(m - a, z)
    if population is None:
        assert len(result) == comb(m + 2, 2)
    else:
        wins, ties, losses = limits
        assert sum(
            comb(wins, a) * comb(ties, z) * comb(losses, b) for a, z, b in result
        ) == comb(sum(limits), m)
    return dict(result)
