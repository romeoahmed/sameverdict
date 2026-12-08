"""Exact power of two audit schedules on the same small fixed population."""

from fractions import Fraction
from itertools import product
from math import comb

from knowwhen.certificates import joint_pass
from knowwhen.tails import affordable_looks, shifted_pvalue


def test_power_and_cost_reversal_at_eight_pairs():
    """Enumerate every sign history and weight it by its permutation probability."""
    population = 16
    limit = 8
    level = Fraction(1, 20)
    assert affordable_looks(population, 2 * limit) == (limit,)
    probability = {"joint": Fraction(0), "scheduled": Fraction(0)}
    for path in product((-1, 1), repeat=limit):
        a = path.count(1)
        b = limit - a
        stop = next(
            (
                m
                for m in range(1, limit + 1)
                if joint_pass(0, population, (), path[:m], level)
            ),
            None,
        )
        scheduled = shifted_pvalue(a, b, population=population, sampled=limit) <= level
        if a == limit:
            # In the all-positive population this path occurs with probability one.
            assert stop == 7 and scheduled
        if b <= 6:
            # In the population with ten gains and six losses, all orders within
            # a fixed sample histogram have equal probability.
            mass = Fraction(
                comb(10, a) * comb(6, b), comb(population, limit) * comb(limit, a)
            )
            probability["joint"] += mass * (stop is not None)
            probability["scheduled"] += mass * scheduled
    assert probability == {"joint": Fraction(3, 286), "scheduled": Fraction(17, 286)}
