"""Enumerate finite populations, reveal orders and composite nulls by definition."""

from fractions import Fraction as F
from functools import partial
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial

import pytest

from knowwhen.bounded import bounded_pass
from knowwhen.certificates import pooled_pass, stratified_pass


def _adaptive_path(single, paired, budget, passed, alpha):
    s, r = len(single), len(paired)
    i = j = 0
    while i < s or j < r:
        # Prefer double-cost observations after a positive cheap observation.
        use_p = j < r and budget >= 2 and (i == s or (i and single[i - 1] > 0))
        if use_p:
            budget -= 2
            j += 1
        elif budget and i < s:
            budget -= 1
            i += 1
        else:
            break
        if passed(s, r, single[:i], paired[:j], alpha):
            return True
    return False


@pytest.mark.parametrize(
    "passed",
    [
        partial(stratified_pass, method=method)
        for method in ("joint", "directional", "rate", "robust")
    ]
    + [bounded_pass, partial(bounded_pass, adaptive=True)],
)
def test_anytime_size_for_all_small_nulls_under_adaptive_cost_allocation(passed):
    """Enumerate every permutation with its design probability."""
    s = r = 2
    alpha = F(2, 5)
    for a, b in product(combinations_with_replacement((-1, 0, 1), 2), repeat=2):
        if sum(a) + sum(b) > 0:
            continue
        for budget in range(1, 6):
            rejects = sum(
                _adaptive_path(singles, pairs, budget, passed, alpha)
                for singles, pairs in product(permutations(a), permutations(b))
            )
            assert F(rejects, factorial(s) * factorial(r)) <= alpha
    for alpha in (F(1, 20), F(1, 2)):
        assert not _adaptive_path((1,) * 5, (-1,) * 5, 11, passed, alpha)


def test_budget_stopped_hypergeometric_randomization_inflates_size():
    """Show why a budget stop invalidates fixed-size inference."""
    # Each item is (cost, gain). The conditional rate integrates a uniform tie break.
    population = ((1, -1), (2, 1), (2, 1), (2, -1))
    alpha = F(1, 20)
    size = F(0)
    for order in permutations(population):
        budget = 5
        drawn = []
        for cost, gain in order:
            if budget < 2:
                break
            drawn.append(gain)
            budget -= cost
        m, a = len(drawn), drawn.count(1)
        masses = {
            j: F(comb(2, j) * comb(2, m - j), comb(4, m))
            for j in range(max(0, m - 2), min(m, 2) + 1)
        }
        greater = sum(v for j, v in masses.items() if j > a)
        size += min(1, max(0, (alpha - greater) / masses[a]))
    assert size / factorial(4) == F(1, 15) > alpha


def test_bounded_census_and_impossibility():
    """Resolve exact and logically forced gains at rational-valued losses."""
    assert bounded_pass(2, 1, [F(1, 7), F(1, 8)], [F(-1, 6)], F(1, 100))
    assert not bounded_pass(1, 1, [F(1, 7)], [F(-1, 7)], F(1, 100))
    assert bounded_pass(3, 1, [F(9, 10)] * 3, [], F(1, 100), boxes=16)
    with pytest.raises(ValueError, match="bounded"):
        bounded_pass(1, 0, [F(8, 7)], [], F(1, 10))
    with pytest.raises(ValueError, match="Binary"):
        stratified_pass(1, 0, [0], [], F(1, 10), method="joint", binary=True)


def test_predeclared_binary_domain_tightens_evidence_on_the_same_path():
    """Two-class predictive gain and the smaller null both favor the binary test."""
    # Six observed positive singleton disagreements in a larger mixed population.
    single, pairs = (1,) * 6, (1,)
    # The ternary ordered predictor gives 143/14 and the binary one 286/7.
    level = F(7, 286)
    assert stratified_pass(14, 2, single, pairs, level, method="joint", binary=True)
    assert not stratified_pass(14, 2, single, pairs, level, method="joint")


@pytest.mark.parametrize("alpha", [F(0), F(1), F(-1), 0.05])
def test_invalid_levels_cannot_certify_even_a_profitable_census(alpha):
    """Reject out-of-domain levels and inexact inputs before taking shortcuts."""
    for test in (pooled_pass, partial(stratified_pass, method="directional")):
        with pytest.raises(ValueError, match="alpha"):
            test(1, 0, (1,), (), alpha)
