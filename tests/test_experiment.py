"""Selection isolation and compatibility of the two frozen ranking studies."""

from dataclasses import replace

import numpy as np
import pytest
from numpy.testing import assert_array_equal

from knowwhen import experiment
from knowwhen.data import load_dataset, split_indices
from knowwhen.evidence import audit_run
from knowwhen.experiment import choose_local, run_trial, write_manifest
from knowwhen.scores import Neighborhood


@pytest.fixture(scope="module")
def extended_run(tmp_path_factory):
    """Fit the extended selectors once for both partition and protocol comparisons."""
    root = tmp_path_factory.mktemp("ranking") / "extended"
    write_manifest(
        root, datasets=["digits"], models=["logistic"], seeds=[42], extended=True
    )
    result = run_trial(
        load_dataset("digits"), model="logistic", seed=42, output=root, extended=True
    )
    return root, result["selectors"]


def test_validation_selection_ignores_held_out_features_and_labels(
    extended_run, tmp_path, monkeypatch
):
    """Refit on a fixed split after replacing every Test feature and class label."""
    data = load_dataset("digits")
    split = split_indices(data.labels, seed=42)
    # Fix sample membership before changing labels used by the stratified splitter.
    monkeypatch.setattr(experiment, "split_indices", lambda labels, *, seed: split)
    changed = replace(data, features=data.features.copy(), labels=data.labels.copy())
    changed.features[split.test] = 0
    changed.labels[split.test] = (data.labels[split.test] + 1) % 10
    _, before = extended_run
    after = run_trial(
        changed, model="logistic", seed=42, output=tmp_path, extended=True
    )["selectors"]
    assert before["maximum_probability"]["test"] != after["maximum_probability"]["test"]
    for method, original in before.items():
        replay = after[method]
        assert replay["parameters"] == original["parameters"]
        assert replay["validation"] == original["validation"]
        for budget, policy in original["policies"].items():
            assert replay["policies"][budget]["threshold"] == policy["threshold"]
            assert replay["policies"][budget]["validation"] == policy["validation"]


def test_extended_trial_preserves_classifier_and_existing_selectors(
    extended_run, tmp_path
):
    """Exploratory controls cannot change the fixed classifier or v1 scores."""
    extended_path, _ = extended_run
    run_trial(load_dataset("digits"), model="logistic", seed=42, output=tmp_path)
    with (
        np.load(tmp_path / "digits/logistic/42/predictions.npz") as base,
        np.load(extended_path / "digits/logistic/42/predictions.npz") as extended,
    ):
        for name in base.files:
            assert_array_equal(base[name], extended[name])
    audit_run(extended_path)


def test_tied_candidate_aurcs_favor_zero_strength_then_the_largest_neighborhood():
    """With no Validation errors every candidate ties, even with different scores."""
    neighbors = Neighborhood(np.arange(50)[None, :], np.ones(50), np.ones(50))
    uncertainties = (np.array([0.2]), np.array([0.7]))
    selected = choose_local(
        [0], uncertainties, (neighbors, neighbors), method="residual"
    )
    assert selected.parameters["strength"] == 0
    assert selected.parameters["k"] == 50
    assert_array_equal(selected.test, [0.7])
