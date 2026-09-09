"""Small checks of sample isolation, validation selection, and saved evidence."""

import json

import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st
from numpy.testing import assert_allclose, assert_array_equal

from knowwhen.data import load_dataset, split_indices
from knowwhen.evidence import audit_run
from knowwhen.experiment import choose_local, run_trial, write_manifest
from knowwhen.metrics import ranking_metrics
from knowwhen.scores import neighborhoods


@given(st.integers(0, 10000))
def test_split_is_a_reproducible_partition(seed):
    """Each original sample belongs to exactly one split, with every class present."""
    labels = np.tile(np.arange(3), 100)
    split = split_indices(labels, seed=seed)
    again = split_indices(labels, seed=seed)
    arrays = [split.train, split.reference, split.validation, split.test]
    assert_array_equal(np.sort(np.concatenate(arrays)), np.arange(len(labels)))
    assert_array_equal(split.test, again.test)
    for indices in arrays:
        assert_array_equal(np.unique(labels[indices]), [0, 1, 2])


def test_saved_trial_metrics_can_be_reconstructed(tmp_path):
    """Persisted predictions reproduce published metrics without refitting a model."""
    write_manifest(tmp_path, datasets=["digits"], models=["logistic"], seeds=[42])
    result = run_trial(
        load_dataset("digits"), model="logistic", seed=42, output=tmp_path
    )
    path = tmp_path / "digits" / "logistic" / "42"
    assert json.loads((path / "result.json").read_text()) == result
    with np.load(path / "predictions.npz") as arrays:
        for method, values in result["selectors"].items():
            rebuilt = ranking_metrics(arrays["test_errors"], arrays[f"test_{method}"])
            assert_allclose(rebuilt["aurc"], values["test"]["aurc"])
        accepted = (
            arrays["test_residual"]
            <= result["selectors"]["residual"]["policies"]["0.8"]["threshold"]
        )
        assert (
            int(accepted.sum())
            == result["selectors"]["residual"]["policies"]["0.8"]["test"]["accepted"]
        )
    _, audited, _ = audit_run(tmp_path)
    assert len(audited) == 1
    result["selectors"]["residual"]["test"]["aurc"] += 0.1
    (path / "result.json").write_text(json.dumps(result))
    with pytest.raises(ValueError, match="do not replay"):
        audit_run(tmp_path)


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
