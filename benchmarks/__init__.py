"""Exact comparison of feedback schedules over uniformly permuted panels."""

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cache
from itertools import pairwise
from math import comb, perm

from sameverdict import Rule, Schedule

# Fixed study design, independent of the library defaults.
DISAGREEMENTS = 512
PANEL_SIZE = 64
ALPHA = Fraction(1, 20)

type Histogram = tuple[int, int, int]  # wins, ties, losses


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
    fixed = dict(pairwise((0, *schedule.checkpoints(rule.minimum)))) if static else {}
    max_wins, max_ties, max_losses = population or (m, m, m)

    @cache
    def blocks(size: int) -> list[tuple[int, int, int, int]]:
        return [
            (w, z, size - w - z, comb(size, w) * comb(size - w, z))
            for w in range(min(size, max_wins) + 1)
            for z in range(min(size - w, max_ties) + 1)
        ]

    # At each (prefix length, wins, ties, rounds), count prefixes and sum labels.
    rows = [
        defaultdict[tuple[int, int, int], list[int]](lambda: [0, 0])
        for _ in range(m + 1)
    ]
    rows[0][0, 0, 0] = [1, 0]
    for t, row in enumerate(rows[:-1]):
        for (wins, ties, rounds), (paths, labels) in row.items():
            losses = t - wins - ties
            gap = min(rule.gaps(wins, ties, losses))
            if gap <= 0:
                # Complete unread suffixes for counting only. No purchase or feedback.
                step = 1
            else:
                end = fixed[t] if static else schedule.end(t, gap)
                step = end - t
                rounds += 1
                labels += paths * step

            for w, z, b, ways in blocks(step):
                if (
                    wins + w > max_wins
                    or ties + z > max_ties
                    or losses + b > max_losses
                ):
                    continue
                dest = rows[t + step][wins + w, ties + z, rounds]
                dest[0] += paths * ways
                dest[1] += labels * ways
        row.clear()

    result = defaultdict[Histogram, Profile](Profile)
    for (a, z, rounds), (count, labels) in rows[m].items():
        totals = result[a, z, m - a - z]
        totals.round_counts[rounds] = count
        totals.label_sum += labels
    for (a, z, _), profile in result.items():
        assert profile.round_counts.total() == comb(m, a) * comb(m - a, z)
    if population is None:
        assert len(result) == comb(m + 2, 2)
    else:
        # The retained histograms must account for every size-m subset.
        covered = sum(
            comb(max_wins, w) * comb(max_ties, z) * comb(max_losses, l)
            for w, z, l in result
        )
        assert covered == comb(sum(population), m)
    return dict(result)
