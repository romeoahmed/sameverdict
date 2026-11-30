"""Offline comparator checks on real fixed partitions and shared acceptances."""

import sys

import numpy as np
import pytest
from numpy.testing import assert_array_equal

from knowwhen import budget_comparison as comparison
from knowwhen import budget_study as study
from knowwhen.artifacts import read_json
from knowwhen.budget import select
from knowwhen.budget_cache import build_inputs, prepare_cache, validate_cache
from knowwhen.budget_protocol import allocation, development_config
from knowwhen.cli import main
from knowwhen.data import load_dataset


@pytest.fixture(scope="module")
def completed(tmp_path_factory):
    """Generate one real development trial with the same inputs for every arm."""
    root = tmp_path_factory.mktemp("comparison")
    run, cache = root / "run", root / "cache"
    config = development_config()
    prepare_cache(config, cache)
    study.run_study(config, cache, run)
    return run, cache


def test_retraining_cannot_access_unreleased_labels(completed):
    """Perturb withheld outcomes after splitting and reproduce all policy arrays."""
    run, cache = completed
    config = read_json(run / "config.json")
    _, public, private = validate_cache(cache, config)
    dataset = load_dataset("digits")
    train = public["train_ids"]
    frozen = []
    for perturb in (False, True):
        if perturb:
            private["deployment_labels"] = (private["deployment_labels"] + 1) % 10
            limits = allocation(config)
            for pool, cost in (("reference", "history"), ("validation", "validation")):
                withheld = public[f"{pool}_order"][limits[cost] :]
                labels = private[f"{pool}_labels"]
                labels[withheld] = (labels[withheld] + 1) % 10
        inputs = build_inputs(public, private, config)
        plan = select(inputs)
        arrays, _ = comparison._freeze_policies(
            config, plan, inputs, train, dataset.features[train], dataset.labels[train]
        )
        frozen.append(arrays)
    for name, original in frozen[0].items():
        assert_array_equal(original, frozen[1][name])
    arrays = frozen[0]
    for name, pools in (
        ("retrain_history", ("fixed_fit_ids", "history_ids")),
        (
            "retrain_history_validation",
            ("fixed_fit_ids", "history_ids", "validation_ids"),
        ),
    ):
        ids = np.concatenate([arrays[key] for key in pools])
        assert_array_equal(arrays[f"{name}_fit_ids"], ids)
        assert not np.intersect1d(arrays["deployment_ids"], ids).size


def test_shared_acceptance_does_not_cancel_cross_model_errors():
    """Two fully overlapping policies can have different accepted error counts."""
    labels = np.array([0, 1, 1])
    mask = np.array([True, True, False])
    selected = comparison._outcomes(labels, np.array([0, 0, 1]), mask)
    retrained = comparison._outcomes(labels, np.array([0, 1, 0]), mask)
    assert selected["batch_errors"] == retrained["batch_errors"] == 1
    assert selected["accepted_errors"] - retrained["accepted_errors"] == 1


def test_cli_reproduction_rejects_corrupted_fit_ids(tmp_path, monkeypatch):
    """Recompute all arms, independently count errors and detect altered fitting IDs."""
    case = tmp_path / "case"
    args = ["knowwhen", "budget", "--output", str(case), "--export-packet"]
    monkeypatch.setattr(sys, "argv", args)
    main()
    output = case / "comparison"
    with np.load(case / "packet/input_B.npz", allow_pickle=False) as packet:
        assert "history_labels" in packet and "deployment_labels" not in packet
    monkeypatch.setattr(sys, "argv", ["knowwhen", "audit", str(case)])
    main()
    summary = read_json(output / "summary.json")
    with np.load(output / "predictions.npz", allow_pickle=False) as archive:
        arrays = {name: archive[name] for name in archive.files}
    labels = load_dataset("digits").labels[arrays["deployment_ids"]]
    for arm, values in summary["arms"].items():
        model = "fixed" if arm.startswith("fixed") else arm
        probabilities = arrays[f"{model}_probabilities"]
        predictions = arrays["classes"][probabilities.argmax(axis=1)]
        assert_array_equal(predictions, arrays[f"{model}_predictions"])
        mask = arrays[f"{arm}_accepted"]
        assert int(mask.sum()) == summary["accepted"] == 216
        assert (
            int(np.count_nonzero(labels[mask] != predictions[mask]))
            == values["accepted_errors"]
        )
    assert summary["released_history"] + summary["released_validation"] == 144
    assert summary["evaluation_labels"] == 270
    arrays["retrain_history_fit_ids"] = arrays["retrain_history_fit_ids"][::-1]
    np.savez_compressed(output / "predictions.npz", **arrays)
    with pytest.raises(ValueError, match="retrain_history_fit_ids"):
        main()
    monkeypatch.setattr(sys, "argv", args)
    with pytest.raises(FileExistsError):
        main()
