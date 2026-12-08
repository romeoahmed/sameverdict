"""Check finite-population endpoint bounds against labeled subsets by definition."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb

import pytest
from hypothesis import given
from hypothesis import strategies as st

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
                    assert (
                        actual
                        <= bounded_pvalue(
                            [2] * 5, [v + 1 for v in sample], null_total=cap + 5
                        )
                        <= 1
                    )


def test_point_support_decides_the_null_before_sampling():
    """A constant population offers no sampling uncertainty."""
    for null, expected in ((F(-1, 2), 0), (F(0), 1)):
        assert bounded_pvalue([0] * 3, (), null_total=null) == expected


def test_binary_endpoint_is_the_exact_largest_hypergeometric_tail():
    """Sharpness for a promised two-valued urn follows from the largest null."""
    lo, hi, cap = F(-1, 4), F(3, 4), F(2, 3)
    population = (lo,) * 4 + (hi,) * 2
    for sample in combinations_with_replacement((lo, hi), 3):
        ways = sum(sum(row) >= sum(sample) for row in combinations(population, 3))
        assert bounded_pvalue(
            [hi - lo] * 6,
            [v - lo for v in sample],
            null_total=cap - 6 * lo,
            binary=True,
        ) == F(ways, comb(6, 3))
    with pytest.raises(ValueError, match="support"):
        bounded_pvalue([1] * 6, [F(1, 2)], null_total=2, binary=True)


def test_heterogeneous_extremizer_matches_definition_with_a_partial_row():
    """Check all finite boxes on eighths and every attainable interior score."""
    widths = (F(1), F(3, 4), F(1, 2), F(1, 4))
    for cap in (F(1, 8), F(9, 8), F(17, 8), F(19, 8)):
        remaining = cap
        extreme = []
        for w in widths:
            extreme.append(min(w, remaining))
            remaining -= extreme[-1]
        feasible = [
            y
            for y in product(
                *(tuple(F(i, 8) for i in range(int(8 * w) + 1)) for w in widths)
            )
            if sum(y) <= cap
        ]
        for m in range(1, len(widths) + 1):
            sums = [sum(row) for row in combinations(extreme, m)]
            knots = sorted(set(sums))
            tails = [sum(max(x - t, 0) for x in sums) / len(sums) for t in knots]
            largest = max(sums)
            # All attainable scores share a grid. Collect the worst true tail
            # directly over the labeled nulls, without the extremizer formula.
            worst = [F(0)] * (int(8 * largest) + 1)
            for y in feasible:
                totals = sorted(
                    (int(8 * sum(a)) for a in combinations(y, m)), reverse=True
                )
                for k, score in enumerate(totals, 1):
                    worst[score] = max(worst[score], F(k, len(totals)))
            for j in reversed(range(len(worst) - 1)):
                worst[j] = max(worst[j], worst[j + 1])
            for j, actual in enumerate(worst):
                score = F(j, 8)
                sample = [score / m] * m
                direct = min(
                    [
                        F(1),
                        *(
                            v / (score - t)
                            for t, v in zip(knots, tails, strict=True)
                            if t < score
                        ),
                    ]
                )
                assert actual <= direct
                assert bounded_pvalue(widths, sample, null_total=cap) == direct


@given(st.data())
def test_random_widths_dominate_true_tails_monotonically(data):
    """Random nulls have bounded upper tails at all their attainable scores."""
    widths = data.draw(
        st.lists(st.fractions(0, 2, max_denominator=8), min_size=1, max_size=6)
    )
    values = [w * data.draw(st.fractions(0, 1, max_denominator=4)) for w in widths]
    cap = sum(values) + data.draw(st.fractions(0, 1, max_denominator=4))
    m = data.draw(st.integers(0, len(widths)))
    subsets = list(combinations(values, m))
    scores = list(map(sum, subsets))
    last = F(1)
    for sample in sorted(set(subsets), key=sum):
        score = sum(sample)
        actual = F(sum(z >= score for z in scores), len(scores))
        p = bounded_pvalue(widths, sample, null_total=cap)
        assert actual <= p <= last
        assert p <= bounded_pvalue(widths, sample, null_total=cap + F(1, 3))
        assert p <= bounded_pvalue([max(widths)] * len(widths), sample, null_total=cap)
        last = p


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
