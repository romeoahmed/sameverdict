"""Reproduce all four policies from the purchased IDs and the original data."""

import json
import sys

import numpy as np
import pytest
from numpy.testing import assert_allclose, assert_array_equal
from sklearn.linear_model import LogisticRegression
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from threadpoolctl import threadpool_limits

from knowwhen.artifacts import read_json
from knowwhen.budget_comparison import run_condition, verify_condition
from knowwhen.budget_protocol import EXCHANGE_SIZE, budget_config
from knowwhen.cli import main
from knowwhen.data import load_dataset, split_indices


@pytest.fixture
def budget_case(tmp_path, monkeypatch):
    """Run a Digits split with different baseline and proposed acceptance sets."""
    case = tmp_path / "case"
    args = ["knowwhen", "budget", "--seed=58", "--history-fraction=0.25"]
    monkeypatch.setattr(sys, "argv", [*args, "--output", str(case)])
    main()
    return case


def test_recorded_policies_match_independent_refits(budget_case):
    """Check probabilities, acceptances and per-policy errors against raw rows."""
    plan = read_json(budget_case / "plan.json")
    summary = read_json(budget_case / "summary.json")
    with np.load(budget_case / "predictions.npz") as archive:
        arrays = dict(archive)
    data = load_dataset("digits")
    split = split_indices(data.labels, seed=58)
    assert_array_equal(arrays["deployment_ids"], split.test)
    history = np.r_[split.train, plan["history_ids"]]
    packet = np.r_[history, plan["validation_ids"]]
    assert not np.intersect1d(packet, split.test).size
    assert summary["evaluation_labels"] == len(split.test)
    accepted = int(0.8 * len(split.test))
    assert summary["accepted"] == accepted
    truth = data.labels[split.test]
    baseline = set(plan["baseline_ids"])
    proposed = baseline.difference(plan["outgoing_ids"]).union(plan["incoming_ids"])
    assert baseline != proposed
    ties = np.random.default_rng(60)
    ties.permutation(len(split.validation))
    batch_ties = ties.permutation(len(split.test))

    def outcomes(errors, mask):
        assert mask.sum() == accepted
        return {
            "batch_errors": np.count_nonzero(errors),
            "accepted_errors": np.count_nonzero(errors[mask]),
        }

    expected = {}
    for name, ids in (
        ("fixed", split.train),
        ("retrain_history", history),
        ("retrain_history_validation", packet),
    ):
        model = make_pipeline(
            StandardScaler(), LogisticRegression(max_iter=1000, random_state=58)
        )
        with threadpool_limits(limits=1):
            model.fit(data.features[ids], data.labels[ids])
            probabilities = model.predict_proba(data.features[split.test])
        assert_allclose(
            arrays[f"{name}_probabilities"], probabilities, atol=1e-12, rtol=1e-12
        )
        errors = probabilities.argmax(axis=1) != truth
        order = np.lexsort((batch_ties, -probabilities.max(axis=1)))
        mask = np.zeros(len(truth), dtype=bool)
        mask[order[:accepted]] = True
        if name == "fixed":
            assert set(split.test[mask]) == baseline
            expected["fixed_baseline"] = outcomes(errors, mask)
            expected["fixed_selected"] = outcomes(
                errors, np.isin(split.test, list(proposed))
            )
        else:
            assert_array_equal(arrays[f"{name}_fit_ids"], ids)
            assert_array_equal(arrays[f"{name}_accepted"], mask)
            expected[name] = outcomes(errors, mask)
    assert summary["arms"] == expected


def test_cli_audit_rejects_changed_fit_ids(budget_case, monkeypatch):
    """Swapping training identities must invalidate an otherwise reproducible record."""
    monkeypatch.setattr(sys, "argv", ["knowwhen", "audit", str(budget_case)])
    main()
    path = budget_case / "predictions.npz"
    with np.load(path) as archive:
        arrays = dict(archive)
    arrays["retrain_history_fit_ids"] = arrays["retrain_history_fit_ids"][::-1]
    np.savez(path, **arrays)
    with pytest.raises(ValueError, match="retrain_history_fit_ids"):
        main()


def test_audit_reads_ids_from_the_saved_plan(budget_case):
    """An equal-valued float must not pass as a purchased integer ID."""
    path = budget_case / "plan.json"
    plan = read_json(path)
    plan["history_ids"][0] = float(plan["history_ids"][0])
    path.write_text(json.dumps(plan), encoding="utf-8")
    with pytest.raises(ValueError, match="integer sample IDs"):
        verify_condition(budget_case)


def test_capped_audit_replays_its_own_purchases(tmp_path):
    """Substituting the full exchange's purchases must invalidate the capped audit."""
    case = tmp_path / "case"
    config = budget_config("local_noise", seed=9300, protocol=EXCHANGE_SIZE)
    summary = run_condition(config, case)
    plan = read_json(case / "plan.json")
    outgoing = plan["outgoing_ids"]
    incoming = plan["incoming_ids"]
    assert len(outgoing) > 56
    accepted = (set(plan["baseline_ids"]) - set(outgoing[-56:])) | set(incoming[:56])
    data = load_dataset("local_noise")
    with np.load(case / "predictions.npz") as arrays:
        ids = arrays["deployment_ids"]
        errors = arrays["fixed_probabilities"].argmax(axis=1) != data.labels[ids]
    assert (
        len(accepted.intersection(ids[errors])) == summary["capped"]["proposed_errors"]
    )
    assert verify_condition(case) == summary
    full = case / "queries.json"
    capped = case / "capped/queries.json"
    capped.write_bytes(full.read_bytes())
    with pytest.raises(ValueError, match="Query event"):
        verify_condition(case)
