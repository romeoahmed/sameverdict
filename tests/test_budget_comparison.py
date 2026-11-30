"""Offline comparator checks on real fixed partitions and shared acceptances."""

import sys
from copy import deepcopy

import numpy as np
import pytest
from numpy.testing import assert_array_equal

from knowwhen import budget_comparison as comparison
from knowwhen import budget_study as study
from knowwhen.artifacts import read_json
from knowwhen.budget_protocol import development_config
from knowwhen.cli import main
from knowwhen.data import load_dataset


def test_retraining_cannot_access_unreleased_labels():
    """Perturb withheld outcomes and preserve both models and their fitting IDs."""
    config = development_config()
    fitted = study.fit_split("digits", 9100)
    changed = deepcopy(fitted)
    hidden = np.concatenate(
        [
            changed.split.test,
            changed.arrays["history_ids"][112:],
            changed.arrays["validation_ids"][32:],
        ]
    )
    labels = changed.dataset.labels
    labels[hidden] = (labels[hidden] + 1) % 10
    frozen = []
    train = fitted.split.train
    for split in (fitted, changed):
        inputs = split.inputs(config)
        arrays = comparison._refit_policies(
            config,
            inputs,
            train,
            split.dataset.features[train],
            split.dataset.labels[train],
        )
        frozen.append(arrays)
    for name, original in frozen[0].items():
        assert_array_equal(original, frozen[1][name])
    inputs = fitted.inputs(config)
    history_fit = np.concatenate([train, inputs["history_ids"]])
    full_fit = np.concatenate([history_fit, inputs["validation_ids"]])
    assert_array_equal(frozen[0]["retrain_history_fit_ids"], history_fit)
    assert_array_equal(frozen[0]["retrain_history_validation_fit_ids"], full_fit)
    assert not np.intersect1d(fitted.split.test, full_fit).size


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
    args = ["knowwhen", "budget", "--output", str(case)]
    monkeypatch.setattr(sys, "argv", args)
    main()
    monkeypatch.setattr(sys, "argv", ["knowwhen", "audit", str(case)])
    main()
    summary = read_json(case / "summary.json")
    with np.load(case / "predictions.npz", allow_pickle=False) as archive:
        arrays = {name: archive[name] for name in archive.files}
    labels = load_dataset("digits").labels[arrays["deployment_ids"]]
    plan = read_json(case / "plan.json")
    baseline = set(plan["baseline_ids"])
    proposed = baseline.difference(plan["outgoing_ids"]).union(plan["incoming_ids"])
    fixed = {"fixed_baseline": baseline, "fixed_selected": proposed}
    for arm, values in summary["arms"].items():
        model = "fixed" if arm.startswith("fixed") else arm
        probabilities = arrays[f"{model}_probabilities"]
        predictions = probabilities.argmax(axis=1)
        mask = (
            np.isin(arrays["deployment_ids"], list(fixed[arm]))
            if arm in fixed
            else arrays[f"{arm}_accepted"]
        )
        assert int(mask.sum()) == summary["accepted"] == 216
        assert (
            int(np.count_nonzero(labels[mask] != predictions[mask]))
            == values["accepted_errors"]
        )
    assert len(plan["history_ids"]) + len(plan["validation_ids"]) == 144
    assert summary["evaluation_labels"] == 270
    arrays["retrain_history_fit_ids"] = arrays["retrain_history_fit_ids"][::-1]
    np.savez_compressed(case / "predictions.npz", **arrays)
    with pytest.raises(ValueError, match="retrain_history_fit_ids"):
        main()
    monkeypatch.setattr(sys, "argv", args)
    with pytest.raises(FileExistsError):
        main()
