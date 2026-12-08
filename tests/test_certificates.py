"""Enumerate finite populations, reveal orders and composite nulls by definition."""

from collections import Counter
from fractions import Fraction as F
from functools import partial
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial

import pytest

from knowwhen.certificates import bounded_pass, directional_pass, joint_pass


def _ordered_probability(population, sample):
    counts = Counter(population)
    p = F(1)
    for t, value in enumerate(sample):
        p *= F(counts[value], len(population) - t)
        if p == 0:
            break
        counts[value] -= 1
    return p


def _brute_e(s, r, singles, pairs, binary) -> F | None:
    alphabets = ((-1, 1) if binary else (-1, 0, 1), (-1, 0, 1))
    populations = [
        list(combinations_with_replacement(a, size))
        for a, size in zip(alphabets, (s, r), strict=True)
    ]
    maximum = max(
        _ordered_probability(a, singles) * _ordered_probability(b, pairs)
        for a, b in product(*populations)
        if sum(a) + sum(b) <= 0
    )
    q = F(1)
    for a, sample in zip(alphabets, (singles, pairs), strict=True):
        for i, value in enumerate(sample):
            q *= F(1 + sample[:i].count(value), len(a) + i)
    return q / maximum if maximum else None


@pytest.mark.parametrize("binary", [True, False])
def test_composite_profile_matches_sequential_likelihood_at_exact_threshold(binary):
    """Check optimizing and inclusive threshold arithmetic against ordered draws."""
    for s, r in product(range(4), repeat=2):
        for m, n in product(range(s + 1), range(r + 1)):
            alphabet = (-1, 1) if binary else (-1, 0, 1)
            for singles, pairs in product(
                combinations_with_replacement(alphabet, m),
                combinations_with_replacement((-1, 0, 1), n),
            ):
                e = _brute_e(s, r, singles, pairs, binary)
                levels = [F(1, 10), F(1, 2)]
                if e is not None and e > 1:
                    levels.extend([F(1) / e, F(1) / (e + F(1, 100))])
                for alpha in levels:
                    assert joint_pass(s, r, singles, pairs, alpha, binary=binary) == (
                        e is None or alpha * e >= 1
                    )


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
    [joint_pass, directional_pass, bounded_pass, partial(bounded_pass, adaptive=True)],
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
        joint_pass(1, 0, [0], [], F(1, 10), binary=True)


def test_predeclared_binary_domain_tightens_evidence_on_the_same_path():
    """Two-class predictive gain and the smaller null both favor the binary test."""
    # Six observed positive singleton disagreements in a larger mixed population.
    single, pairs = (1,) * 6, (1,)
    unconstrained = _brute_e(14, 2, single, pairs, False)
    binary = _brute_e(14, 2, single, pairs, True)
    assert unconstrained is not None and binary is not None
    assert binary >= F(len(single) + 2, 2) * unconstrained
    level = 1 / binary
    assert joint_pass(14, 2, single, pairs, level, binary=True)
    assert not joint_pass(14, 2, single, pairs, level)
