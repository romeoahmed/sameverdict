"""Check data leakage, identities, label accounting, and integration boundaries."""

from dataclasses import replace

import numpy as np
import pytest
from numpy.testing import assert_array_equal

from knowwhen import budget_study as study
from knowwhen.artifacts import read_json
from knowwhen.budget_protocol import allocation, development_config


@pytest.fixture(scope="module")
def prepared():
    """Fit a real Digits split once for the purchase and isolation checks."""
    return study.fit_split("digits", 9100)


@pytest.mark.parametrize("total", [128, 256])
@pytest.mark.parametrize("fraction", [0.25, 0.5, 0.75])
def test_allocations_release_the_same_ordered_pool_prefixes(prepared, total, fraction):
    """Recover each purchased ID from the frozen label-blind random order."""
    config = development_config(total=total, fraction=fraction)
    history = int((total - 32) * fraction)
    assert allocation(config) == {
        "history": history,
        "validation": 32,
        "audit": total - 32 - history,
    }
    data = prepared.inputs(config)
    order = np.random.default_rng(9101)
    for pool, ids, count in (
        ("history", prepared.split.reference, history),
        ("validation", prepared.split.validation, 32),
    ):
        purchased = order.permutation(ids)[:count]
        assert_array_equal(data[f"{pool}_ids"], purchased)
        assert_array_equal(data[f"{pool}_labels"], prepared.dataset.labels[purchased])
    assert_array_equal(data["deployment_ids"], prepared.split.test)
    assert "deployment_labels" not in data and "deployment_errors" not in data


def test_hidden_labels_cannot_reach_selection(prepared):
    """Changing all withheld labels leaves every selection input identical."""
    config = development_config(total=128, fraction=0.25)
    before = prepared.inputs(config)
    labels = prepared.dataset.labels.copy()
    withheld = np.concatenate(
        (
            prepared.arrays["deployment_ids"],
            prepared.arrays["history_ids"][24:],
            prepared.arrays["validation_ids"][32:],
        )
    )
    labels[withheld] = (labels[withheld] + 1) % 10
    after = replace(prepared, dataset=replace(prepared.dataset, labels=labels)).inputs(
        config
    )
    for key, expected in before.items():
        assert_array_equal(after[key], expected)


def test_quota_access_is_atomic_and_deduplicated():
    """An over-budget pair releases nothing; repeat access cannot inflate cost."""
    access = study.LabelAccess(
        [10, 20, 30, 40], [0, 1, 1, 0], np.array([10, 20]), np.array([30, 40]), 3
    )
    assert access.query_pair(0) == (0, 1)
    assert access.spent == 2
    assert access.query_pair(0) == (0, 1)
    assert len(access.events) == 1
    with pytest.raises(ValueError, match="quota"):
        access.query_pair(1)
    assert access.spent == 2
    with pytest.raises(ValueError, match="index"):
        access.query_pair(-1)
    events = access.events
    events[0]["labels"][0] = 99
    assert access.events[0]["labels"][0] == 0


def test_failed_audit_preserves_actual_purchases(tmp_path, monkeypatch):
    """The plan precedes the first purchase, whose charge survives interruption."""
    plan = {"outgoing_ids": [10], "incoming_ids": [20]}
    monkeypatch.setattr(study, "select", lambda inputs: plan)

    def interrupted(frozen, query_pair, config):
        assert read_json(tmp_path / "plan.json") == frozen == plan
        assert query_pair(0) == (1, 0)
        raise RuntimeError("interrupted after purchase")

    monkeypatch.setattr(study, "audit", interrupted)
    with pytest.raises(RuntimeError, match="after purchase"):
        study.run_study(
            development_config(), {"deployment_ids": [10, 20]}, [1, 0], tmp_path
        )
    assert read_json(tmp_path / "queries.json") == [{"pair_index": 0, "labels": [1, 0]}]
    assert not (tmp_path / "decision.json").exists()
