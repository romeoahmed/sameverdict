"""Check finite-population endpoint bounds against labeled subsets by definition."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb

import pytest

from knowwhen.endpoint import bounded_pvalue, stratified_pvalue


def test_convex_endpoint_dominates_each_true_tail_at_every_attainable_score():
    """Enumerate interior values, noninteger caps, censuses and degenerate urns."""
    support = (F(-1), F(-1, 3), F(1, 2), F(1))
    for population in combinations_with_replacement(support, 5):
        for cap in (F(-1, 2), F(0), F(2, 3)):
            if sum(population) > cap:
                continue
            for m in range(6):
                subsets = list(combinations(population, m))
                scores = list(map(sum, subsets))
                for sample in set(subsets):
                    actual = F(sum(x >= sum(sample) for x in scores), len(subsets))
                    assert actual <= bounded_pvalue(5, sample, null_total=cap) <= 1


def test_point_support_decides_the_null_before_sampling():
    """A constant population offers no sampling uncertainty."""
    for null, expected in ((F(-1, 2), 0), (F(0), 1)):
        assert bounded_pvalue(3, (), lower=0, upper=0, null_total=null) == expected


def test_binary_endpoint_is_the_exact_largest_hypergeometric_tail():
    """Sharpness for a promised two-valued urn follows from the largest null."""
    lo, hi, cap = F(-1, 4), F(3, 4), F(2, 3)
    population = (lo,) * 4 + (hi,) * 2
    for sample in combinations_with_replacement((lo, hi), 3):
        ways = sum(sum(row) >= sum(sample) for row in combinations(population, 3))
        assert bounded_pvalue(
            6, sample, null_total=cap, lower=lo, upper=hi, binary=True
        ) == F(ways, comb(6, 3))
    with pytest.raises(ValueError, match="support"):
        bounded_pvalue(6, [F(1, 2)], lower=lo, upper=hi, binary=True)


def test_stratified_envelope_matches_population_and_subset_enumeration():
    """Two offset binary urns and a ternary shared urn have unequal sample rates."""
    supports = ((-1, 0, 1), (F(-1, 4), F(3, 4)), (F(-3, 4), F(1, 4)))
    sizes, draws = (2, 3, 2), (1, 2, 1)

    def score(rows):
        return sum(
            F(n, m) * sum(row) for n, m, row in zip(sizes, draws, rows, strict=True)
        )

    pvalues = {}
    for null in product(
        *(
            combinations_with_replacement(v, n)
            for v, n in zip(supports, sizes, strict=True)
        )
    ):
        if sum(map(sum, null)) > 0:
            continue
        possible = list(
            product(*(combinations(v, m) for v, m in zip(null, draws, strict=True)))
        )
        scores = list(map(score, possible))
        for sample in set(possible):
            tail = F(sum(t >= score(sample) for t in scores), len(scores))
            pvalues[sample] = max(pvalues.get(sample, 0), tail)
    for sample in product(
        *(
            combinations_with_replacement(v, m)
            for v, m in zip(supports, draws, strict=True)
        )
    ):
        assert stratified_pvalue(sizes, supports, sample) == pvalues.get(sample, 0)
