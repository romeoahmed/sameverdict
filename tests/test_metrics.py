"""Scientific invariants for risk, ties, and deterministic acceptance policies."""

from itertools import permutations

import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st
from numpy.testing import assert_allclose

from knowwhen.metrics import (
    coverage_threshold,
    generalized_auc,
    ranking_metrics,
    risk_coverage_curve,
    selective_metrics,
)

samples = st.lists(
    st.tuples(st.booleans(), st.integers(-10, 10)), min_size=1, max_size=80
)


@given(samples)
def test_rank_invariance_and_full_coverage(observations):
    """Strictly increasing transforms and row permutations preserve expected risk."""
    errors, scores = np.asarray(observations).T
    curve = risk_coverage_curve(errors, scores)
    assert_allclose(curve.risk, risk_coverage_curve(errors, 3 * scores + 7).risk)
    assert_allclose(curve.risk, risk_coverage_curve(errors[::-1], scores[::-1]).risk)
    assert curve.risk[-1] == pytest.approx(errors.mean())
    assert curve.coverage[-1] == 1


def test_ties_equal_exact_randomization_average():
    """Analytic tie handling matches exhaustive randomization on a tiny example."""
    errors = np.array([1, 0, 0, 1])
    scores = np.array([0, 1, 1, 1])
    possible_risks = [
        np.cumsum([errors[0], *order]) / np.arange(1, 5)
        for order in permutations(errors[1:])
    ]
    assert_allclose(
        risk_coverage_curve(errors, scores).risk, np.mean(possible_risks, axis=0)
    )
    assert_allclose(risk_coverage_curve(errors, np.zeros(4)).risk, errors.mean())
    near_tie = [1.0, np.nextafter(1.0, 2.0)]
    assert_allclose(risk_coverage_curve([0, 1], near_tie).risk, [0, 0.5])


@given(samples, st.floats(min_value=0, max_value=1, allow_nan=False))
def test_validation_threshold_respects_budget(observations, coverage):
    """Whole-block acceptance stays within its empirical budget even with ties."""
    errors, scores = np.asarray(observations).T
    threshold = coverage_threshold(scores, coverage=coverage)
    result = selective_metrics(errors, scores, threshold=threshold)
    feasible = [value for value in set(scores) if (scores <= value).mean() <= coverage]
    assert threshold == max(feasible, default=-np.inf)
    accepted = errors[scores <= threshold]
    assert result == {
        "accepted": len(accepted),
        "coverage": len(accepted) / len(scores),
        "risk": accepted.mean() if len(accepted) else None,
    }


def test_exactly_attainable_coverage_survives_float_roundoff():
    """15/22 multiplied by 22 rounds below 15."""
    assert coverage_threshold(np.arange(22), coverage=15 / 22) == 14


def test_undefined_cases_are_not_reported_as_perfection():
    """No answers have no conditional risk; no errors have no error-capture ratio."""
    assert selective_metrics([1, 0], [0, 1], threshold=-np.inf)["risk"] is None
    assert ranking_metrics([0, 0], [0, 1])["error_capture_20"] is None


def test_retrospective_risk_and_capture_split_a_boundary_tie():
    """Seven correct predictions precede three tied rows containing two errors."""
    metrics = ranking_metrics([0] * 8 + [1, 1], [0] * 7 + [1] * 3)
    assert metrics["risk_80"] == pytest.approx((2 / 3) / 8)
    assert metrics["risk_90"] == pytest.approx((4 / 3) / 9)
    assert metrics["error_capture_20"] == pytest.approx(2 / 3)


@given(samples)
def test_generalized_auc_matches_pairwise_error_ranking(observations):
    """Independent pairwise counting checks the integrated curve, including ties."""
    errors, scores = np.asarray(observations).T
    # Each error contributes once for every strictly later sample, and half for
    # every tied sample (including itself). This needs no sorting or integration.
    weights = (scores[:, None] < scores).sum(axis=1)
    weights = weights + 0.5 * (scores[:, None] == scores).sum(axis=1)
    expected = np.dot(errors, weights) / len(errors) ** 2
    assert generalized_auc(errors, scores) == pytest.approx(expected)


@given(st.integers(2, 80), st.data())
def test_moving_an_error_forward_has_the_derived_cost(count, data):
    """The harmonic swap cost explains AURC's early sensitivity."""
    early = data.draw(st.integers(0, count - 2))
    late = data.draw(st.integers(early + 1, count - 1))
    before, after = np.zeros(count), np.zeros(count)
    before[late], after[early] = 1, 1
    scores = np.arange(count)
    delta = (
        risk_coverage_curve(after, scores).aurc
        - risk_coverage_curve(before, scores).aurc
    )
    expected = sum(1 / j for j in range(early + 1, late + 1)) / count
    assert delta == pytest.approx(expected)
