"""Independent finite-population calculations and replacement invariants."""

from math import comb

import numpy as np
import pytest
from numpy.testing import assert_array_equal

from knowwhen.repair import (
    binomial_pvalue,
    conditional_pvalue,
    paired_pvalue,
    population_bounds,
    replacement,
)


def test_replacement_preserves_count_and_inputs():
    """Caps and matching preserve acceptance size even at tied score boundaries."""
    baseline = np.array([0, 0, 0, 1, 1, 1], dtype=float)
    proposal = baseline[::-1].copy()
    ties = np.array([4, 1, 5, 3, 0, 2])
    before = baseline.copy(), proposal.copy()
    for limit in (None, 0, 1, 9):
        change = replacement(baseline, proposal, count=3, tie_order=ties, limit=limit)
        assert change.baseline.sum() == change.proposed.sum() == 3
        assert not np.intersect1d(change.outgoing, change.incoming).size
        assert len(change.outgoing) == (3 if limit is None else min(3, limit))
    assert_array_equal(baseline, before[0])
    assert_array_equal(proposal, before[1])
    capped = replacement(baseline, proposal, count=3, tie_order=ties, limit=2)
    assert_array_equal(capped.outgoing, [0, 2])
    assert_array_equal(capped.incoming, [4, 5])


def test_paired_test_controls_every_small_null_population():
    """Check the false-adoption rate at each attainable discordant sample count."""
    levels = np.array([0.01, 0.05, 0.2, 0.5])
    for size in range(1, 11):
        for sampled in range(1, size + 1):
            for h in range(sampled + 1):
                pvalues = np.array(
                    [
                        paired_pvalue(a, h - a, sampled=sampled, population=size)
                        for a in range(h + 1)
                    ]
                )
                rejects = pvalues[:, None] <= levels
                for discordant in range(h, size - sampled + h + 1):
                    for positives in range(discordant // 2 + 1):
                        negatives = discordant - positives
                        ways = [
                            comb(positives, a) * comb(negatives, h - a)
                            for a in range(h + 1)
                        ]
                        assert np.all(
                            ways @ rejects <= levels * comb(discordant, h) + 1e-12
                        )


def test_census_resolves_every_strict_gain_and_no_null():
    """Complete disagreement labels recover the exact decision, including ties."""
    for size in range(11):
        for positive in range(size + 1):
            for negative in range(size - positive + 1):
                pvalue = paired_pvalue(
                    positive, negative, sampled=size, population=size
                )
                assert pvalue == (0.0 if positive > negative else 1.0)


def test_population_bounds_invert_both_tails_and_cover_the_true_total():
    """Invert exact sample counts, including empty draws and censuses."""
    alpha = 1 / 8
    for size in range(1, 15):
        for sampled in range(size + 1):
            draws = comb(size, sampled)
            ways = np.array(
                [
                    [
                        comb(total, x) * comb(size - total, sampled - x)
                        for x in range(sampled + 1)
                    ]
                    for total in range(size + 1)
                ]
            )
            lower_tail = ways.cumsum(axis=1)
            upper_tail = ways[:, ::-1].cumsum(axis=1)[:, ::-1]
            intervals = np.array(
                [
                    population_bounds(x, sampled=sampled, population=size, alpha=alpha)
                    for x in range(sampled + 1)
                ]
            )
            totals = np.arange(size + 1)[:, None]
            covered = (intervals[:, 0] <= totals) & (totals <= intervals[:, 1])
            assert_array_equal(
                covered, np.minimum(lower_tail, upper_tail) > draws * alpha / 2
            )
            assert np.all((ways * ~covered).sum(axis=1) <= alpha * draws)


@pytest.mark.parametrize("counts", [(1, 1, 1, 5), (-1, 0, 2, 3), (0, 0, 4, 3)])
def test_invalid_pair_counts_are_rejected(counts):
    """Impossible histories must not produce an apparently valid certificate."""
    positive, negative, sampled, population = counts
    with pytest.raises(ValueError, match="feasible"):
        paired_pvalue(positive, negative, sampled=sampled, population=population)


def test_endpoint_reduction_equals_the_combinatorial_supremum():
    """An independent finite sum checks the removed nuisance-parameter search."""
    for observed in range(1, 14):
        for positive in range(observed // 2 + 1, observed + 1):
            running = 0.0
            negative = observed - positive
            binomial = binomial_pvalue(positive, negative)
            tail = sum(comb(observed, a) for a in range(positive, observed + 1))
            assert binomial == pytest.approx(tail / 2**observed)
            chernoff = observed**observed / (
                (2 * positive) ** positive * (2 * negative) ** negative
            )
            assert conditional_pvalue(positive, negative) == pytest.approx(chernoff)
            assert binomial <= chernoff + 2e-15
            for upper in range(observed, 60):
                successes = upper // 2
                tail = sum(
                    comb(successes, count) * comb(upper - successes, observed - count)
                    for count in range(positive, min(observed, successes) + 1)
                    if 0 <= observed - count <= upper - successes
                ) / comb(upper, observed)
                running = max(running, tail)
                exact = paired_pvalue(
                    positive, observed - positive, sampled=observed, population=upper
                )
                assert exact == pytest.approx(running, rel=2e-13, abs=2e-15)
                assert exact <= binomial + 2e-15
