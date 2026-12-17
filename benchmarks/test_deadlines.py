"""Compare the grouped recurrences with complete orders on a small population."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

import pytest

from benchmarks import Profile, profiles
from benchmarks.deadlines import worst_miss
from sameverdict import Plan, Rule, run


@pytest.mark.parametrize(("static", "extra"), [(False, 0), (False, 1), (True, 1)])
def test_profiles_and_deadlines_match_direct_orders(static: bool, extra: int):
    n, m = 8, 6
    rule = Rule.sign_test(n, m, Fraction(1, 5))
    plan = Plan(rule, tuple(range(m)), static=static, extra=extra)
    sampled = defaultdict(Profile)
    population = defaultdict(Counter)
    totals = [[0] * (n - w + 1) for w in range(n + 1)]
    for panel in product((-1, 0, 1), repeat=m):
        receipt = run(plan, lambda ids, p=panel: {i: p[i] for i in ids})
        wins, ties = panel.count(1), panel.count(0)
        assert receipt.approved == (wins >= rule.cutoffs[m - ties])
        row = sampled[wins, ties, m - wins - ties]
        row.round_counts[receipt.rounds] += 1
        row.label_sum += receipt.labels
        for rest in product((-1, 0, 1), repeat=n - m):
            word = panel + rest
            w, z = word.count(1), word.count(0)
            population[w, z, n - w - z][receipt.rounds] += 1
            totals[w][z] += 1

    panels = profiles(rule, static=static, extra=extra)
    assert panels == sampled
    for r in range(m + 1):
        expected = {
            h: Fraction(sum(count for t, count in row.items() if t > r), row.total())
            for h, row in population.items()
        }
        risk, witness = worst_miss(panels, totals, r)
        assert risk == max(expected.values()) == expected[witness]
