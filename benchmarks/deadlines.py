"""Translate panel distributions into deadlines valid for every fixed population."""

from collections.abc import Iterator, Mapping, Sequence
from fractions import Fraction
from itertools import pairwise, zip_longest
from math import comb

from benchmarks.counting import Histogram, Profile, ordered_probability, profiles
from sameverdict import Rule, Schedule


def fastest(schedule: Schedule, d: int) -> Iterator[int]:
    """Maximal endpoints with two undecided quotas, before clipping to a stop."""
    m, t = len(schedule.prices), 0
    while d and t < m:
        t = schedule.end(t, min(d, (m + 1 - t) // 2))
        yield t


def guaranteed(schedule: Schedule, q: int) -> Iterator[int]:
    """Largest serial stop certain to finish by each round for verdict quota q.

    A pivot of height u only applies to stops at or above u. Run each
    least path once and treat all smaller stops as covered by that path.
    See Cutoff.guaranteed_iff.
    """
    m = len(schedule.prices)
    d = min(q, m + 1 - q)
    if not d:
        return
    # The smaller side can decide without a meeting. Otherwise q ≤ u ≤ m.
    reached = [0] * (1 if q == d else d)
    while True:
        bound = m
        for i, t in enumerate(reached):
            if t == m:
                continue
            u = q + i
            gap = max(1, d - t, min(u - t, m + 1 - u))
            reached[i] = schedule.end(t, gap)
            bound = min(bound, max(u - 1, reached[i]))
        yield bound
        if bound == m:
            return


def slowest(q: int, p: int, h: int) -> int:
    """Last round at unit prices with no extra allowance or capacity limit.

    Orient q toward the logged verdict. The other quota falls from p
    to h, one more than the unread length. See Cutoff.unit_rounds_at_stop_iff.
    """
    if q == 0:
        return 0
    return 1 + max((q - 1) // h, (q - 1) // p + p - h)


def minimum_distance(
    intervals: Mapping[tuple[int, int], Fraction], target: Sequence[Fraction]
) -> Fraction:
    """Least total variation between a compatible law and a proposed histogram.

    Each record can split its mass over an inclusive interval of indices
    into target, which includes round zero. Both laws have unit mass.
    See tight_intervals_optimal and the derivation in docs/serial-logs.md.
    """
    starts = [Fraction()] * len(target)
    best = [Fraction()]
    for b in range(len(target)):
        # At b, starts[a] counts intervals starting at a and ending by b.
        cost = best[b]
        deficit = Fraction()
        for a in range(b, -1, -1):
            starts[a] += intervals.get((a, b), 0)
            deficit += starts[a] - target[a]
            cost = max(cost, best[a] + deficit)
        best.append(cost)
    return best[-1]


def peak_units(m: int, d: int, r: int) -> int:
    """Peak purchase in round r (one-based). No request is issued at zero."""
    return min(d, (m + 1 - d) // r) if r else 0


def reservations(m: int, d: int, *deadlines: int) -> list[int]:
    """Least capacities preserving the requested deadlines, or all finish times.

    At zero allowance only the next protected deadline matters in each
    round. After the latest possible finish a cumulative constraint
    replaces the individual minima. See Cutoff.by_deadline_iff.
    """
    if d == 0:
        return []
    last = m + 1 - d
    slots = []
    for h in sorted(set(deadlines)) if deadlines else range(1, last + 1):
        if not 1 <= h <= last:
            raise ValueError("A deadline must lie between 1 and m + 1 - d.")
        for i in range(len(slots), h):
            peak = peak_units(m, d, i + 1)
            slots.append(min(peak, 1 + (last - h) // i) if i else d)
    return slots


def order_risk(
    panels: dict[Histogram, Profile], population: Histogram, deadline: int
) -> tuple[Fraction, Fraction]:
    """Miss probability under uniform order and its maximum with the same subsets."""
    m = sum(next(iter(panels)))
    late = {h: row.misses(deadline) for h, row in panels.items()}
    # Every subset with at least one late order can be sent to such an order.
    possible = {h: panels[h].round_counts.total() for h, count in late.items() if count}
    return ordered_probability(m, population, late), ordered_probability(
        m, population, possible
    )


def worst_miss(
    panels: dict[Histogram, Profile], totals: list[list[int]], deadline: int
) -> tuple[Fraction, Histogram]:
    """Maximum probability of missing a deadline, with a population attaining it."""
    m = sum(next(iter(panels)))
    n = len(totals) - 1
    rows = [[0] * (m + 1 - w) for w in range(m + 1)]
    for (w, z, _), profile in panels.items():
        rows[w][z] = profile.misses(deadline)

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
        "extra   hard   p99    max miss at p99    one round earlier    worst (W, Z, L)    order cap"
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
        nominal, cap = order_risk(panels, witness, r)
        assert nominal == risk
        print(
            f"{e:5} {hard:6} {r:5} {risk:17.7%} {earlier:20.4%}    {witness!s:17} {cap:12.5%}"
        )
    print(
        "Order cap is the miss probability at this same population under worst within-panel order."
    )
