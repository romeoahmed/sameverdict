"""Independent finite-population calculations and replacement invariants."""

from itertools import combinations, permutations
from math import comb

import numpy as np
import pytest
from numpy.testing import assert_array_equal

from knowwhen.repair import (
    accept_count,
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
    assert_array_equal(
        accept_count(baseline, count=3, tie_order=ties),
        accept_count(np.exp(baseline), count=3, tie_order=ties),
    )


def test_paired_test_controls_every_small_null_population():
    """Enumerate sampling probabilities, including zeros, rather than simulating."""
    levels = np.array([0.01, 0.05, 0.2, 0.5])
    for size in range(1, 11):
        for sampled in range(1, size + 1):
            pvalues = {
                (positive, negative): np.asarray(
                    [
                        paired_pvalue(
                            positive, negative, sampled=sampled, population=size
                        ),
                        conditional_pvalue(positive, negative),
                        binomial_pvalue(positive, negative),
                    ]
                )
                for positive in range(sampled + 1)
                for negative in range(sampled - positive + 1)
            }
            assert all(pvalue[0] <= pvalue[1] + 1e-12 for pvalue in pvalues.values())
            for positives in range(size + 1):
                for negatives in range(positives, size - positives + 1):
                    zeros = size - positives - negatives
                    rejection = np.zeros((3, len(levels)))
                    for (positive, negative), pvalue in pvalues.items():
                        zero = sampled - positive - negative
                        if positive > positives or negative > negatives or zero > zeros:
                            continue
                        probability = (
                            comb(positives, positive)
                            * comb(negatives, negative)
                            * comb(zeros, zero)
                            / comb(size, sampled)
                        )
                        rejection += probability * (pvalue[:, None] <= levels)
                    assert np.all(rejection <= levels + 1e-12)


def test_census_resolves_every_strict_gain_and_no_null():
    """Complete disagreement labels recover the exact decision, including ties."""
    for size in range(11):
        for positive in range(size + 1):
            for negative in range(size - positive + 1):
                pvalue = paired_pvalue(
                    positive, negative, sampled=size, population=size
                )
                assert pvalue == (0.0 if positive > negative else 1.0)


def test_hypergeometric_bounds_have_finite_population_coverage():
    """Exact combinatorial sampling checks both endpoints and the empty sample."""
    for size in range(1, 15):
        for sampled in range(size + 1):
            intervals = [
                population_bounds(x, sampled=sampled, population=size, alpha=0.1)
                for x in range(sampled + 1)
            ]
            for total in range(size + 1):
                missed = 0.0
                for observed, (lower, upper) in enumerate(intervals):
                    if observed > total or sampled - observed > size - total:
                        continue
                    if not lower <= total <= upper:
                        missed += (
                            comb(total, observed)
                            * comb(size - total, sampled - observed)
                            / comb(size, sampled)
                        )
                assert missed <= 0.1 + 1e-12


def test_assortative_pairing_minimizes_expected_discordance():
    """Enumerate all matches for independent Bernoulli errors with known means."""
    outgoing = np.array([0.2, 0.5, 0.8, 0.9])
    incoming = np.array([0.01, 0.1, 0.3, 0.6])
    matched = np.sum(outgoing + incoming - 2 * outgoing * incoming)
    for ordering in permutations(incoming):
        values = np.array(ordering)
        assert matched <= np.sum(outgoing + values - 2 * outgoing * values) + 1e-12


def test_total_gain_variance_identity_for_all_small_samples():
    """Enumerate sample subsets independently of the finite-population formula."""
    values = np.array([1, 1, -1, 0, 0, 0])
    size = len(values)
    total, discordance = values.sum(), np.square(values).sum()
    for sampled in range(1, size + 1):
        estimates = [
            size / sampled * values[list(indices)].sum()
            for indices in combinations(range(size), sampled)
        ]
        expected = (
            size**2
            / sampled
            * (1 - sampled / size)
            * (discordance - total**2 / size)
            / (size - 1)
        )
        assert np.mean(estimates) == pytest.approx(total)
        assert np.var(estimates) == pytest.approx(expected)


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
                binomial = binomial_pvalue(positive, observed - positive)
                assert exact <= binomial + 2e-15
                assert (
                    binomial
                    <= conditional_pvalue(positive, observed - positive) + 2e-15
                )
