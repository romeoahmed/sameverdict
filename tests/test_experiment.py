"""Small checks of sample isolation, validation selection, and saved evidence."""

import numpy as np
import pytest
from numpy.testing import assert_array_equal

from knowwhen.data import load_dataset
from knowwhen.evidence import audit_run
from knowwhen.experiment import choose_local, run_trial, write_manifest
from knowwhen.scores import neighborhoods


def test_report_evidence_requires_every_requested_trial(tmp_path):
    """An empty or partially completed run cannot be reported as a complete study."""
    write_manifest(tmp_path, datasets=["digits"], models=["logistic"], seeds=[0, 1])
    with pytest.raises(ValueError, match="Incomplete"):
        audit_run(tmp_path)


@pytest.mark.parametrize("method", ["residual", "local_error", "blend", "shrinkage"])
def test_changing_test_queries_cannot_change_validation_selection(method):
    """A different deployment batch changes scores, not the chosen local policy."""
    reference = np.arange(100, dtype=float)[:, None]
    errors = np.arange(100) % 3 == 0
    uncertainty = np.linspace(0.01, 0.5, 100)
    validation = np.array([[10.5], [40.5], [80.5]])
    selected = []
    for queries in (np.array([[0.5], [1.5]]), np.array([[99.5], [90.5]])):
        pair = neighborhoods(
            reference, (validation, queries), errors, uncertainty, max_neighbors=50
        )
        result = choose_local(
            np.array([0, 1, 0]),
            (np.array([0.1, 0.2, 0.3]), np.array([0.2, 0.4])),
            pair,
            method=method,
        )
        selected.append(result.parameters)
    assert selected[0] == selected[1]


def test_extended_trial_preserves_classifier_and_existing_selectors(tmp_path):
    """Exploratory controls cannot change the fixed classifier or v1 scores."""
    dataset = load_dataset("digits")
    base_path, extended_path = tmp_path / "base", tmp_path / "extended"
    run_trial(dataset, model="logistic", seed=42, output=base_path)
    write_manifest(
        extended_path,
        datasets=["digits"],
        models=["logistic"],
        seeds=[42],
        extended=True,
    )
    run_trial(dataset, model="logistic", seed=42, output=extended_path, extended=True)
    with (
        np.load(base_path / "digits/logistic/42/predictions.npz") as base,
        np.load(extended_path / "digits/logistic/42/predictions.npz") as extended,
    ):
        for name in base.files:
            assert_array_equal(base[name], extended[name])
        assert "test_shrinkage" in extended.files
    audit_run(extended_path)
