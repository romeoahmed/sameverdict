"""Selective risk with explicit tie and empty-selection semantics."""

from dataclasses import dataclass

import numpy as np


@dataclass(frozen=True, slots=True)
class Curve:
    """Expected prefix risks under uniform random ordering within score ties."""

    coverage: np.ndarray
    risk: np.ndarray
    cumulative_errors: np.ndarray

    @property
    def aurc(self):
        """Return the discrete mean prefix risk, including full coverage."""
        return float(self.risk.mean())


def _validated(errors, scores):
    errors = np.asarray(errors, dtype=float)
    scores = np.asarray(scores, dtype=float)
    if (
        errors.ndim != 1
        or scores.shape != errors.shape
        or errors.size == 0
        or not np.isfinite(scores).all()
        or not np.isin(errors, [0, 1]).all()
    ):
        msg = "Expected equally sized, nonempty binary errors and finite scores."
        raise ValueError(msg)
    return errors, scores


def risk_coverage_curve(errors, scores):
    """Rank low scores first, averaging over every possible order inside ties.

    The discrete AURC averages risks at coverages 1/n through 1. It is not a
    trapezoidal integral with an invented zero-coverage risk. Within a tied block,
    the expected error of each position is the block's error fraction. This also
    makes constant scores behave like random rejection without simulation noise.
    """
    errors, scores = _validated(errors, scores)
    order = np.argsort(scores, kind="stable")
    ordered = scores[order]
    starts = np.r_[0, np.flatnonzero(ordered[1:] != ordered[:-1]) + 1]
    sizes = np.diff(np.r_[starts, len(errors)])
    block_errors = np.add.reduceat(errors[order], starts)
    expected_errors = np.repeat(block_errors / sizes, sizes)
    cumulative = np.cumsum(expected_errors)
    counts = np.arange(1, len(errors) + 1)
    return Curve(counts / len(errors), cumulative / counts, cumulative)


def ranking_metrics(errors, scores):
    """Summarize retrospective ranking; fractional ties mean randomized ordering."""
    curve = risk_coverage_curve(errors, scores)
    count = len(curve.risk)
    accepted = max(1, int(np.floor(0.8 * count)))
    total_errors = curve.cumulative_errors[-1]
    return {
        "aurc": curve.aurc,
        "risk_80": float(curve.risk[accepted - 1]),
        "risk_90": float(curve.risk[max(1, int(np.floor(0.9 * count))) - 1]),
        "error_capture_20": (
            float((total_errors - curve.cumulative_errors[accepted - 1]) / total_errors)
            if total_errors > 0
            else None
        ),
    }


def coverage_threshold(scores, *, coverage):
    """Choose the largest observed tie block fitting a validation coverage budget.

    Deterministic acceptance uses score <= threshold. A boundary tie is entirely
    rejected if it would exceed the budget. The resulting threshold is an
    empirical operating choice, not a population coverage or risk guarantee.
    """
    scores = np.asarray(scores, dtype=float)
    if (
        scores.ndim != 1
        or scores.size == 0
        or not np.isfinite(scores).all()
        or not 0 <= coverage <= 1
    ):
        msg = "Expected nonempty finite scores and coverage in [0, 1]."
        raise ValueError(msg)
    values, counts = np.unique(scores, return_counts=True)
    # Compare empirical fractions directly: floor(coverage * n) can lose one
    # sample when an exactly attainable fraction rounds down in multiplication.
    feasible = np.cumsum(counts) / len(scores) <= coverage
    return float(values[feasible][-1]) if feasible.any() else -np.inf


def selective_metrics(errors, scores, *, threshold):
    """Evaluate a fixed policy; conditional risk is None when no sample is accepted."""
    errors, scores = _validated(errors, scores)
    mask = acceptance_mask(scores, threshold=threshold)
    accepted = int(mask.sum())
    return {
        "accepted": accepted,
        "coverage": float(mask.mean()),
        "risk": float(errors[mask].mean()) if accepted else None,
    }


def acceptance_mask(scores, *, threshold):
    """Accept low-score predictions without changing their class labels.

    Return one boolean per finite score. Negative infinity rejects all and positive
    infinity accepts all. Keep labels and this mask separate so abstention cannot
    be confused with a legitimate class value such as -1.
    """
    scores = np.asarray(scores, dtype=float)
    if scores.ndim != 1 or not np.isfinite(scores).all() or np.isnan(threshold):
        msg = "Expected finite vector scores and a threshold other than NaN."
        raise ValueError(msg)
    return scores <= threshold


def generalized_auc(errors, scores):
    """Integrate unconditional accepted-error mass over coverage, including zero.

    Linear interpolation between expected tie-randomized prefixes gives the
    empirical AUGRC. Unlike conditional risk, accepted-error mass is zero when
    no prediction is accepted. This secondary metric never selects parameters.
    """
    curve = risk_coverage_curve(errors, scores)
    return float(
        np.trapezoid(
            np.r_[0, curve.cumulative_errors / len(curve.coverage)],
            np.r_[0, curve.coverage],
        )
    )
