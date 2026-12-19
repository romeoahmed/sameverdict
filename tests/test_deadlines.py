"""Compare the grouped recurrences with complete orders on a small population."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product

import pytest

from benchmarks.counting import Profile, ordered_probability, profiles
from benchmarks.deadlines import minimum_distance, order_risk, worst_miss
from benchmarks.power import timely_counts, timely_power
from benchmarks.tails import fair_bound, suffix_counter
from sameverdict import Plan, Rule, run


@pytest.mark.parametrize(("static", "extra"), [(False, 0), (False, 1), (True, 1)])
def test_profiles_and_deadlines_match_direct_orders(static: bool, extra: int):
    n, m = 8, 6
    rule = Rule.sign_test(n, m, Fraction(1, 5))
    plan = Plan(rule, tuple(range(m)), static=static, extra=extra)
    sampled = defaultdict(Profile)
    population = defaultdict(Counter)
    panel_counts = defaultdict(Counter)
    direct = Counter()
    totals = [[0] * (n - w + 1) for w in range(n + 1)]
    for panel in product((-1, 0, 1), repeat=m):
        receipt = run(plan, lambda ids, p=panel: {i: p[i] for i in ids})
        wins, ties = panel.count(1), panel.count(0)
        assert receipt.approved == (wins >= rule.cutoffs[m - ties])
        histogram = wins, ties, m - wins - ties
        row = sampled[histogram]
        row.round_counts[receipt.rounds] += 1
        row.label_sum += receipt.labels
        for rest in product((-1, 0, 1), repeat=n - m):
            word = panel + rest
            w, z = word.count(1), word.count(0)
            full = w, z, n - w - z
            population[full][receipt.rounds] += 1
            panel_counts[full][histogram] += 1
            totals[w][z] += 1
            if receipt.approved and receipt.rounds <= 2:
                direct[full] += 1

    panels = profiles(rule, static=static, extra=extra)
    assert panels == sampled
    for r in range(m + 1):
        expected = {
            h: Fraction(sum(count for t, count in row.items() if t > r), row.total())
            for h, row in population.items()
        }
        risk, witness = worst_miss(panels, totals, r)
        assert risk == max(expected.values()) == expected[witness]
        count = sum(
            n
            for h, n in panel_counts[witness].items()
            if max(sampled[h].round_counts) > r
        )
        assert order_risk(panels, witness, r) == (
            risk,
            Fraction(count, population[witness].total()),
        )

    joint = {
        h: Fraction(direct[h], row.total())
        for h, row in population.items()
        if h[0] - h[2] >= 2
    }
    power, worst, _, _ = timely_power(n, 2, rule, panels, 2)
    assert power == min(joint.values()) == joint[worst]

    if not static:
        # With no ties the smallest gain alone witnesses minimum timely power.
        binary = (5, 0, 3)
        feasible = profiles(rule, extra=extra, population=binary)
        on_time = ordered_probability(m, binary, timely_counts(rule, feasible, 2))
        assert on_time == min(p for h, p in joint.items() if not h[1])


def test_log_distance_matches_the_closest_histogram():
    # Two records can each move to any of three rounds. The other three are fixed.
    intervals = {(0, 0): Fraction(1, 5), (1, 3): Fraction(2, 5), (3, 3): Fraction(2, 5)}
    possible = [Counter((0, i, j, 3, 3)) for i, j in product(range(1, 4), repeat=2)]
    for times in combinations_with_replacement(range(4), 5):
        target = Counter(times)
        moved = min((law - target).total() for law in possible)
        mass = [Fraction(target[i], 5) for i in range(4)]
        assert minimum_distance(intervals, mass) == Fraction(moved, 5)


@pytest.mark.parametrize("extra", [0, 1])
def test_suffix_reduction_on_actual_majorities(extra: int):
    # Arrange a one-vote majority so the first order leaves these fair bits.
    u, rounds = 6, 2
    q = u + extra + 1
    m = 2 * q - 1
    plan = Plan(Rule.threshold(m, q), tuple(range(m)), extra=extra)
    late = excess = 0
    for suffix in product((-1, 1), repeat=u):
        x = suffix.count(1)
        votes = (1,) * (q - x) + (-1,) * (x + extra) + suffix
        receipt = run(plan, lambda ids, p=votes: {i: p[i] for i in ids})
        late += receipt.rounds > 1 + rounds
        excess += max(0, receipt.rounds - 1 - rounds)
    assert fair_bound(suffix_counter(extra), u, rounds) == Fraction(late, 1 << u)
    mean = fair_bound(suffix_counter(extra, excess=True), u, rounds)
    assert mean == Fraction(excess, 1 << u)
