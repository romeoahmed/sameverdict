"""Semantic checks for residuals, probability scores, and calibration."""

import numpy as np
import pytest
from numpy.testing import assert_allclose, assert_array_equal
from scipy.stats import entropy

from knowwhen.scores import (
    Neighborhood,
    correct_uncertainty,
    delta_knn,
    fit_temperature,
    local_calibration,
    neighborhoods,
    probability_scores,
    temperature_score,
    trust_scores,
)


def test_local_correction_keeps_scores_outside_the_probability_interval():
    """Full correction transfers Reference error minus uncertainty to each query."""
    reference = np.array([[0], [1], [8], [9]])
    query = np.array([[0.5], [8.5]])
    uncertainty = np.array([0.9, 0.1])
    uncertainty.flags.writeable = False
    (neighbors,) = neighborhoods(
        reference, (query,), [1, 1, 0, 0], [0.2, 0.4, 0.6, 0.8], max_neighbors=2
    )
    errors, residuals = neighbors.local_means(2)
    assert_allclose(errors, [1, 0])
    assert_allclose(residuals, [0.7, -0.7])
    assert_array_equal(
        correct_uncertainty(uncertainty, residuals, strength=0), uncertainty
    )
    assert_allclose(
        correct_uncertainty(uncertainty, residuals, strength=1), [1.6, -0.6]
    )


def test_probability_scores_match_multiclass_definitions():
    """Use unsorted class columns, tied winners, and a saturated probability."""
    p = np.array([[0.3, 0.5, 0.2], [0.45, 0.1, 0.45], [0, 1, 0]])
    scores = probability_scores(p)
    assert_allclose(scores["maximum_probability"], [0.5, 0.55, 0])
    assert_allclose(scores["entropy"], entropy(p, axis=1))
    assert_allclose(scores["probability_margin"], [-0.2, 0, -1])
    assert_allclose(
        scores["logit_margin"], [np.log(0.6), 0, np.log(np.finfo(float).tiny)]
    )


def test_temperature_recovers_observed_frequency_at_equal_logit_margins():
    """With three of four winners correct, the NLL optimum assigns them 75%."""
    logits = np.array([[0, 8], [8, 0], [0, 8], [8, 0]], dtype=float)
    temperature = fit_temperature(logits, [1, 0, 0, 0])
    assert temperature == pytest.approx(8 / np.log(3), rel=1e-5)
    assert_allclose(
        temperature_score(logits + np.arange(4)[:, None], temperature),
        [0.25] * 4,
        rtol=1e-5,
    )


def test_trust_trims_isolated_support_and_keeps_cutoff_ties():
    """After trimming the outlier at 100, the nearest class supports are 2 and 11."""
    scores = trust_scores(
        np.array([[0], [1], [2], [100], [10], [11]]),
        [0, 0, 0, 0, 1, 1],
        np.array([[99], [99]]),
        [0, 1],
        density_k=1,
        trim=0.5,
    )
    assert_allclose(scores, [-88 / 97, -97 / 88])


def test_shrinkage_uses_the_sample_variance_of_the_mean():
    """At mean ±1/2 and standard error 1/4, three quarters of the signal remains."""
    residuals = np.array(
        [[0.25, 0.75], [-0.25, -0.75], [0.3, 0.3], [-0.5, 0.5], [-0.4, 0.6]]
    )
    neighbors = Neighborhood(
        np.arange(residuals.size).reshape(residuals.shape),
        np.zeros(residuals.size),
        residuals.ravel(),
    )
    assert_allclose(neighbors.shrunk_residual(2), [0.375, -0.375, 0.3, 0, 0])


def test_lore_normalizes_laplacian_weights_within_each_confidence_bin():
    """Check unequal two-dimensional distances, an empty bin, and extreme bandwidth."""
    reference = np.array([[0, 0], [1, 1], [3, 0]])
    errors = [0, 1, 1]
    uncertainty = [0.1, 0.1, 0.4]
    query_u = np.array([0.1, 0.4, 0.8])
    query_u.flags.writeable = False
    scores = local_calibration(
        reference, np.zeros((3, 2)), errors, uncertainty, query_u, gamma=1
    )
    assert_allclose(scores, [1 / (1 + np.e), 1, 0.8])
    scores = local_calibration(
        reference, [[10, 10]], errors, uncertainty, [0.1], gamma=1e-100
    )
    assert_array_equal(scores, [1])


def test_delta_knn_compares_correct_and_error_populations():
    """The mean-log-distance variant agrees with a separate analytic calculation."""
    values = delta_knn(
        np.array([[0.0], [2.0], [4.0], [8.0]]),
        np.array([[1.0]]),
        np.array([0, 0, 1, 1]),
        k=5,
    )
    assert_allclose(values, [-np.log(21) / 2])
    with pytest.raises(ValueError, match="both error classes"):
        delta_knn(np.zeros((4, 1)), np.ones((1, 1)), np.zeros(4), k=1)
