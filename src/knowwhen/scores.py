"""Post-hoc error scores: smaller values always mean greater confidence."""

from dataclasses import dataclass

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.spatial.distance import cdist
from scipy.special import logsumexp, softmax, xlogy
from sklearn.neighbors import NearestNeighbors


def probability_scores(probabilities):
    """Compute probability, entropy, probability-margin, and logit-margin scores.

    Logit differences equal log-probability differences. Clamping at the smallest
    normal float prevents log(0) for numerically saturated predictions.
    """
    probabilities = np.asarray(probabilities, dtype=float)
    if (
        probabilities.ndim != 2
        or probabilities.shape[1] < 2
        or not np.isfinite(probabilities).all()
        or (probabilities < 0).any()
        or (probabilities > 1).any()
        or not np.allclose(probabilities.sum(axis=1), 1)
    ):
        msg = "Expected finite, nonnegative probability rows summing to one."
        raise ValueError(msg)
    top = np.partition(probabilities, -2, axis=1)[:, -2:]
    return {
        "maximum_probability": 1 - top[:, 1],
        "entropy": -xlogy(probabilities, probabilities).sum(axis=1),
        "probability_margin": top[:, 0] - top[:, 1],
        "logit_margin": np.log(np.maximum(top[:, 0], np.finfo(float).tiny))
        - np.log(np.maximum(top[:, 1], np.finfo(float).tiny)),
    }


def error_residuals(errors, uncertainty):
    """Subtract reported uncertainty from observed binary classification errors."""
    errors = np.asarray(errors, dtype=float)
    uncertainty = np.asarray(uncertainty, dtype=float)
    if (
        errors.ndim != 1
        or errors.shape != uncertainty.shape
        or not np.isin(errors, [0, 1]).all()
        or not np.isfinite(uncertainty).all()
        or ((uncertainty < 0) | (uncertainty > 1)).any()
    ):
        msg = "Expected aligned binary errors and uncertainty in [0, 1]."
        raise ValueError(msg)
    return errors - uncertainty


def correct_uncertainty(uncertainty, local_residuals, *, strength):
    """Apply a shrunk residual correction without clipping or mutating inputs.

    The output is a ranking score, not a calibrated probability. Clipping would
    lose ranking information by creating ties outside the probability interval.
    """
    uncertainty = np.asarray(uncertainty, dtype=float)
    local_residuals = np.asarray(local_residuals, dtype=float)
    if (
        uncertainty.ndim != 1
        or uncertainty.shape != local_residuals.shape
        or not np.isfinite(uncertainty).all()
        or not np.isfinite(local_residuals).all()
        or not 0 <= strength <= 1
    ):
        msg = "Expected aligned finite vectors and strength in [0, 1]."
        raise ValueError(msg)
    return uncertainty + strength * local_residuals


def fit_temperature(logits, labels):
    """Fit positive temperature on reference NLL, leaving class predictions fixed.

    Optimization is bounded to temperatures exp(-3) through exp(3). Log
    probabilities are valid logits up to a rowwise additive constant.
    """
    logits = np.asarray(logits, dtype=float)
    labels = np.asarray(labels)
    if (
        logits.ndim != 2
        or logits.shape[0] == 0
        or logits.shape[1] < 2
        or labels.shape != (logits.shape[0],)
        or not np.issubdtype(labels.dtype, np.integer)
        or not np.isfinite(logits).all()
        or ((labels < 0) | (labels >= logits.shape[1])).any()
    ):
        msg = "Expected finite logits and aligned, valid integer class indices."
        raise ValueError(msg)

    def loss(log_temperature):
        scaled = logits / np.exp(log_temperature)
        return float(
            (logsumexp(scaled, axis=1) - scaled[np.arange(len(labels)), labels]).mean()
        )

    result = minimize_scalar(loss, bounds=(-3, 3), method="bounded")
    if not result.success:
        msg = "Temperature optimization did not converge."
        raise RuntimeError(msg)
    return float(np.exp(result.x))


def temperature_score(logits, temperature):
    """Return maximum-probability uncertainty after fixed temperature scaling."""
    if not np.isfinite(temperature) or temperature <= 0:
        msg = "Temperature must be positive and finite."
        raise ValueError(msg)
    return 1 - softmax(np.asarray(logits) / temperature, axis=1).max(axis=1)


@dataclass(frozen=True, slots=True)
class Neighborhood:
    """Reference neighbor order and associated errors and residuals.

    Arrays are treated as immutable by convention. Geometry must be fitted on
    training data, and reference errors must come from the frozen classifier.
    """

    indices: np.ndarray
    errors: np.ndarray
    residuals: np.ndarray

    def local_means(self, k):
        """Return local error and residual averages using exactly k neighbors."""
        if not 1 <= k <= self.indices.shape[1]:
            msg = "Neighbor count must fit the stored neighborhood."
            raise ValueError(msg)
        neighbors = self.indices[:, :k]
        local_error = self.errors[neighbors].mean(axis=1)
        residual = self.residuals[neighbors].mean(axis=1)
        return local_error, residual

    def shrunk_residual(self, k):
        """Shrink correction by a positive-part estimate of local signal strength.

        If m is the residual mean and v estimates its variance, use
        m * max(0, 1 - v / m**2). This is a plug-in heuristic: neighborhood
        bias and uncertainty in v are not covered by a risk guarantee.
        """
        if not 2 <= k <= self.indices.shape[1]:
            raise ValueError("Variance shrinkage needs at least two stored neighbors.")
        values = self.residuals[self.indices[:, :k]]
        mean = values.mean(axis=1)
        variance = values.var(axis=1, ddof=1) / k
        factor = np.zeros_like(mean)
        nonzero = mean != 0
        factor[nonzero] = np.maximum(0, 1 - variance[nonzero] / mean[nonzero] ** 2)
        return factor * mean


def neighborhoods(reference, queries, errors, uncertainty, *, max_neighbors):
    """Fit one reference index and query each split without using query labels."""
    errors = np.asarray(errors, dtype=float)
    residuals = error_residuals(errors, uncertainty)
    if len(reference) != len(errors):
        msg = "Reference coordinates and errors must have the same length."
        raise ValueError(msg)
    index = NearestNeighbors(n_neighbors=max_neighbors).fit(reference)
    return tuple(
        Neighborhood(index.kneighbors(query, return_distance=False), errors, residuals)
        for query in queries
    )


def trust_scores(reference, labels, queries, predictions, *, density_k=10, trim=0.1):
    """Compute negative Trust Score with per-class density filtering.

    Retain each class's densest 90% by its kth-other-neighbor radius, then compare
    distance to the predicted class with distance to the nearest alternative.
    Reference labels supply class membership. Zero distances are floored at
    machine epsilon; exact ties in density retain every point at the cutoff.
    This is an explicit implementation of Jiang et al.'s distance-ratio idea.
    """
    reference = np.asarray(reference, dtype=float)
    queries = np.asarray(queries, dtype=float)
    labels = np.asarray(labels)
    predictions = np.asarray(predictions)
    classes = np.unique(labels)
    if (
        labels.shape != (len(reference),)
        or predictions.shape != (len(queries),)
        or len(classes) < 2
        or density_k < 1
        or not 0 <= trim < 1
    ):
        msg = "Trust needs aligned labels, >=2 classes, positive k, and trim in [0, 1)."
        raise ValueError(msg)
    distances = []
    for label in classes:
        points = reference[labels == label]
        count = min(density_k + 1, len(points))
        index = NearestNeighbors(n_neighbors=count).fit(points)
        radii = index.kneighbors(points)[0][:, -1]
        retained = points[radii <= np.quantile(radii, 1 - trim)]
        index = NearestNeighbors(n_neighbors=1).fit(retained)
        distances.append(index.kneighbors(queries)[0][:, 0])
    distances = np.column_stack(distances)
    columns = np.searchsorted(classes, predictions)
    if (columns >= len(classes)).any() or not np.array_equal(
        classes[columns], predictions
    ):
        msg = "Every predicted class must occur in the reference set."
        raise ValueError(msg)
    rows = np.arange(len(predictions))
    own = distances[rows, columns]
    distances[rows, columns] = np.inf
    other = distances.min(axis=1)
    return -other / np.maximum(own, np.finfo(float).eps)


def local_calibration(
    reference, queries, errors, uncertainty, query_uncertainty, *, gamma
):
    """Apply LoRe's 15-bin Laplacian-kernel local accuracy recalibration.

    Return error rather than accuracy so smaller means more confident. Geometry
    is supplied by the caller and must be fitted without query labels. Empty
    reference bins retain original uncertainty, an explicit finite-data fallback.
    Rowwise exponent shifts prevent underflow without changing normalized weights.
    """
    reference, queries = np.asarray(reference), np.asarray(queries)
    errors, uncertainty = np.asarray(errors), np.asarray(uncertainty)
    query_uncertainty = np.asarray(query_uncertainty, dtype=float)
    if (
        reference.ndim != 2
        or queries.ndim != 2
        or reference.shape[1] != queries.shape[1]
        or reference.shape[1] == 0
        or errors.shape != (len(reference),)
        or uncertainty.shape != errors.shape
        or query_uncertainty.shape != (len(queries),)
        or not np.isfinite(reference).all()
        or not np.isfinite(queries).all()
        or not np.isin(errors, [0, 1]).all()
        or not ((uncertainty >= 0) & (uncertainty <= 1)).all()
        or not ((query_uncertainty >= 0) & (query_uncertainty <= 1)).all()
        or not np.isfinite(gamma)
        or gamma <= 0
    ):
        raise ValueError("Expected aligned finite LoRe inputs and positive bandwidth.")
    reference_bins = np.minimum(((1 - uncertainty) * 15).astype(int), 14)
    query_bins = np.minimum(((1 - query_uncertainty) * 15).astype(int), 14)
    scores = query_uncertainty.copy()
    for index in range(15):
        selected = reference_bins == index
        locations = np.flatnonzero(query_bins == index)
        if not selected.any() or not locations.size:
            continue
        points, bin_errors = reference[selected], errors[selected]
        for start in range(0, len(locations), 256):
            rows = locations[start : start + 256]
            distance = cdist(queries[rows], points, metric="cityblock")
            distance -= distance.min(axis=1, keepdims=True)
            weights = np.exp(-distance / (reference.shape[1] * gamma))
            scores[rows] = weights @ bin_errors / weights.sum(axis=1)
    return scores


def delta_knn(reference, queries, errors, *, k):
    """Return negative mean-log-distance Delta-KNN confidence (Heng and Soh).

    Query separate correct and error reference populations. Use the mean of log
    distances as in the paper's implemented variant, with k reduced separately
    when a population is small. Both populations must be nonempty; the caller
    must record an unavailable comparator if Reference has no errors or successes.
    """
    reference = np.asarray(reference, dtype=float)
    queries = np.asarray(queries, dtype=float)
    errors = np.asarray(errors)
    if (
        reference.ndim != 2
        or queries.ndim != 2
        or reference.shape[1] != queries.shape[1]
        or not np.isfinite(reference).all()
        or not np.isfinite(queries).all()
        or errors.shape != (len(reference),)
        or not np.isin(errors, [0, 1]).all()
        or len(np.unique(errors)) != 2
        or not isinstance(k, (int, np.integer))
        or k < 1
    ):
        raise ValueError(
            "Delta-KNN needs finite aligned inputs and both error classes."
        )
    distances = []
    for error in (0, 1):
        points = reference[errors == error]
        index = NearestNeighbors(n_neighbors=min(k, len(points))).fit(points)
        values = index.kneighbors(queries)[0]
        distances.append(np.log(np.maximum(values, np.finfo(float).eps)).mean(axis=1))
    return distances[0] - distances[1]
