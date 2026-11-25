"""Semantic checks for residuals, probability scores, and calibration."""

import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st
from numpy.testing import assert_allclose, assert_array_equal
from scipy.special import softmax

from knowwhen.scores import (
    Neighborhood,
    correct_uncertainty,
    delta_knn,
    error_residuals,
    fit_temperature,
    local_calibration,
    neighborhoods,
    probability_scores,
    temperature_score,
    trust_scores,
)


@given(st.lists(st.floats(0, 1, allow_nan=False), min_size=1, max_size=100))
def test_residual_identity_and_zero_correction(uncertainty):
    """Observed error equals uncertainty plus residual, without input mutation."""
    uncertainty = np.asarray(uncertainty)
    before = uncertainty.copy()
    labels = np.arange(len(uncertainty)) % 2
    predictions = np.zeros_like(labels)
    residual = error_residuals(labels != predictions, uncertainty)
    assert_allclose(uncertainty + residual, labels)
    assert_array_equal(
        correct_uncertainty(uncertainty, residual, strength=0), uncertainty
    )
    assert_array_equal(uncertainty, before)


def test_local_correction_matches_conditional_error_when_neighborhood_is_constant():
    """Full correction recovers local error when reported uncertainty is constant."""
    reference = np.arange(4, dtype=float)[:, None]
    errors = np.array([1, 0, 1, 0])
    (neighborhood,) = neighborhoods(
        reference, (np.array([[1.5]]),), errors, np.full(4, 0.1), max_neighbors=4
    )
    local_error, local_residual = neighborhood.local_means(4)
    assert_allclose(correct_uncertainty([0.1], local_residual, strength=1), local_error)
    assert_allclose(local_error, [0.5])
    assert_allclose(correct_uncertainty([0.9], local_residual, strength=1), [1.3])


def test_probability_scores_handle_certainty_and_class_permutation():
    """Zeros in a probability vector yield finite entropy and consistent rankings."""
    probabilities = np.array([[1, 0, 0], [0.2, 0.3, 0.5], [1 / 3] * 3])
    original = probability_scores(probabilities)
    reordered = probability_scores(probabilities[:, ::-1])
    for name, values in original.items():
        assert np.isfinite(values).all()
        assert_allclose(values, reordered[name])
        assert values[0] < values[-1]
    with pytest.raises(ValueError, match="summing"):
        probability_scores([[0.2, 0.3]])


def test_temperature_preserves_classes_and_improves_reference_nll():
    """Overconfident, imperfect binary logits benefit from softer probabilities."""
    logits = np.array([[0, 8], [8, 0], [0, 8], [8, 0]], dtype=float)
    labels = np.array([1, 0, 0, 0])
    temperature = fit_temperature(logits, labels)
    before = softmax(logits, axis=1)
    after = softmax(logits / temperature, axis=1)
    assert_array_equal(before.argmax(axis=1), after.argmax(axis=1))
    assert (
        -np.log(after[np.arange(4), labels]).mean()
        < -np.log(before[np.arange(4), labels]).mean()
    )
    assert_allclose(
        temperature_score(logits + 17, temperature),
        temperature_score(logits, temperature),
    )


def test_trust_prefers_agreement_with_local_class_support():
    """A prediction supported by nearby reference labels is more trustworthy."""
    reference = np.array([[-2], [-1], [1], [2]], dtype=float)
    scores = trust_scores(
        reference, np.array([0, 0, 1, 1]), np.array([[-1.5], [-1.5]]), np.array([0, 1])
    )
    assert scores[0] < scores[1]


def test_shrinkage_respects_signal_and_noise():
    """Constant nonzero evidence survives; balanced noisy evidence is suppressed."""
    residuals = np.array([0.3, 0.3, -0.5, 0.5, -0.4, 0.6])
    neighbors = Neighborhood(
        np.array([[0, 1], [2, 3], [4, 5]]),
        np.zeros(6),
        residuals,
    )
    assert_allclose(neighbors.shrunk_residual(2), [0.3, 0, 0])
    assert_allclose(residuals, [0.3, 0.3, -0.5, 0.5, -0.4, 0.6])


def test_lore_uses_confidence_bins_and_normalized_laplacian_weights():
    """A hand calculation covers weighted means, exact bins, and the empty fallback."""
    reference = np.array([[0.0], [1.0], [2.0]])
    uncertainty = np.array([0.1, 0.1, 0.4])
    query_u = np.array([0.1, 0.4, 0.8])
    values = local_calibration(
        reference,
        np.array([[0.5], [1.0], [7.0]]),
        np.array([0, 1, 1]),
        uncertainty,
        query_u,
        gamma=0.4,
    )
    assert_allclose(values, [0.5, 1, 0.8])
    assert_array_equal(query_u, [0.1, 0.4, 0.8])
    nearest = local_calibration(
        reference, np.array([[0.1]]), [0, 1, 1], uncertainty, [0.1], gamma=1e-100
    )
    assert_array_equal(nearest, [0])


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
