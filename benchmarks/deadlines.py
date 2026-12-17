"""Translate panel distributions into deadlines valid for every fixed population."""

from fractions import Fraction
from itertools import pairwise, zip_longest
from math import comb

from benchmarks import Histogram, Profile, profiles
from sameverdict import Rule, Schedule


def worst_miss(
    panels: dict[Histogram, Profile], totals: list[list[int]], deadline: int
) -> tuple[Fraction, Histogram]:
    """Maximum probability of missing a deadline, with a population attaining it."""
    m = sum(next(iter(panels)))
    n = len(totals) - 1
    rows = [[0] * (m + 1 - w) for w in range(m + 1)]
    for (w, z, _), profile in panels.items():
        rows[w][z] = sum(c for r, c in profile.round_counts.items() if r > deadline)

    # Every longer word ends with a win, tie or loss. At each length, rows
    # index wins and columns index ties. Out-of-range predecessors count zero.
    for _ in range(n - m):
        rows = [
            [
                win + tie + loss
                for win, tie, loss in zip_longest(prev, [0, *row], row, fillvalue=0)
            ]
            for prev, row in pairwise([[], *rows, []])
        ]

    # Compare the ratios as integers. Reduce only the largest one.
    best, total, witness = 0, 1, (0, 0, n)
    for w, row in enumerate(rows):
        for z, count in enumerate(row):
            ways = totals[w][z]
            if count * total > best * ways:
                best, total, witness = count, ways, (w, z, n - w - z)
    return Fraction(best, total), witness


def deadlines(population: int, rule: Rule) -> None:
    """Find and certify the least number of rounds covering 99% of uniform draws."""
    n = population
    totals = [
        [comb(n, w) * comb(n - w, z) for z in range(n - w + 1)] for w in range(n + 1)
    ]
    print(
        f"\nUniform draws · all {comb(n + 2, 2):,} fixed populations · adaptive rounds"
    )
    print(
        "extra   hard   p99    max miss at p99    one round earlier    worst (W, T, L)"
    )
    for e in range(4):
        panels = profiles(rule, extra=e)
        r = max(p.percentile(99) for p in panels.values())
        # Any population is a mixture of panels. Start from their common bound.
        risk, witness = worst_miss(panels, totals, r)
        assert risk <= Fraction(1, 100)
        while True:
            earlier, counts = worst_miss(panels, totals, r - 1)
            if earlier > Fraction(1, 100):
                break
            r, risk, witness = r - 1, earlier, counts
        hard = len(Schedule((1,) * rule.size, e).checkpoints(rule.minimum))
        print(f"{e:5} {hard:6} {r:5} {risk:17.4%} {earlier:20.4%}    {witness}")
