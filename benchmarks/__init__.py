"""Exact comparison of feedback schedules over uniformly permuted panels."""

from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cache
from itertools import pairwise
from math import comb

from sameverdict import Rule, Schedule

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

    def percentile(self, percent: int) -> int:
        """First round by which at least this percentage of placements have stopped."""
        target = self.round_counts.total() * percent
        done = 0
        for r, count in sorted(self.round_counts.items()):
            done += count
            if 100 * done >= target:
                return r
        raise ValueError("Percent must be at most 100.")


def profiles(
    rule: Rule,
    *,
    extra: int = 0,
    static: bool = False,
    capacity: int | None = None,
    target: Histogram | None = None,
) -> dict[Histogram, Profile]:
    """Average over every word, optionally keeping only one final histogram."""
    m = rule.size
    schedule = Schedule((1,) * m, extra, capacity)
    fixed = dict(pairwise((0, *schedule.checkpoints(rule.minimum)))) if static else {}
    max_wins, max_ties, max_losses = target or (m, m, m)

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
    assert len(result) == (1 if target else comb(m + 2, 2))
    return dict(result)
