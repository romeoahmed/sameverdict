"""Check data leakage, identities, label accounting, and integration boundaries."""

from copy import deepcopy

import numpy as np
import pytest

from knowwhen import budget_study as study
from knowwhen.artifacts import read_json
from knowwhen.budget_protocol import allocation, development_config, validate_config


@pytest.fixture(scope="module")
def prepared():
    """Fit a real Digits split once for the purchase and isolation checks."""
    return study.fit_split("digits", 9100)


@pytest.mark.parametrize(
    "total,fraction,history,audit",
    [
        (128, 0.25, 24, 72),
        (128, 0.5, 48, 48),
        (128, 0.75, 72, 24),
        (256, 0.25, 56, 168),
        (256, 0.5, 112, 112),
        (256, 0.75, 168, 56),
    ],
)
def test_six_real_prefixes(prepared, total, fraction, history, audit):
    """Every condition releases its declared labels with identical batch predictions."""
    config = development_config(total=total, fraction=fraction)
    assert allocation(config) == {
        "history": history,
        "validation": 32,
        "audit": audit,
    }
    data = prepared.inputs(config)
    reference = prepared.inputs(development_config())
    assert len(data["history_labels"]) == history
    assert len(data["validation_labels"]) == 32
    assert "deployment_labels" not in data and "deployment_errors" not in data
    assert np.array_equal(
        data["deployment_probabilities"], reference["deployment_probabilities"]
    )
    assert np.array_equal(
        data["history_ids"][: min(history, 112)],
        reference["history_ids"][: min(history, 112)],
    )
    assert len(
        set(
            np.concatenate(
                [
                    data["history_ids"],
                    data["validation_ids"],
                    data["deployment_ids"],
                ]
            )
        )
    ) == history + 32 + len(data["deployment_ids"])


def test_hidden_labels_cannot_reach_selection(prepared):
    """Changing all withheld labels leaves every selection input identical."""
    config = development_config(total=128, fraction=0.25)
    before = prepared.inputs(config)
    perturbed = deepcopy(prepared)
    withheld = np.concatenate(
        (
            prepared.arrays["deployment_ids"],
            prepared.arrays["history_ids"][24:],
            prepared.arrays["validation_ids"][32:],
        )
    )
    labels = perturbed.dataset.labels
    labels[withheld] = (labels[withheld] + 1) % 10
    after = perturbed.inputs(config)
    for key, expected in before.items():
        np.testing.assert_array_equal(after[key], expected)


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


def test_failed_audit_preserves_actual_purchases(prepared, tmp_path, monkeypatch):
    """Persist a purchased pair even if the audit fails before recording a decision."""
    path = tmp_path
    select = study.select

    def one_exchange(inputs):
        plan = select(inputs)
        outgoing = plan["baseline_ids"][0]
        incoming = next(
            int(i) for i in inputs["deployment_ids"] if i not in plan["baseline_ids"]
        )
        predictions = dict(
            zip(inputs["deployment_ids"], inputs["deployment_predictions"], strict=True)
        )
        return {
            **plan,
            "outgoing_ids": [outgoing],
            "incoming_ids": [incoming],
            "outgoing_predictions": [int(predictions[outgoing])],
            "incoming_predictions": [int(predictions[incoming])],
        }

    def interrupted(plan, query_pair, config):
        assert plan == read_json(path / "plan.json")
        query_pair(0)
        raise RuntimeError("interrupted after purchase")

    monkeypatch.setattr(study, "select", one_exchange)
    monkeypatch.setattr(study, "audit", interrupted)
    with pytest.raises(RuntimeError, match="after purchase"):
        config = development_config()
        study.run_study(
            config,
            prepared.inputs(config),
            prepared.dataset.labels[prepared.split.test],
            path,
        )
    events = read_json(path / "queries.json")
    assert len(events) == 1 and events[0]["pair_index"] == 0
    assert not (path / "decision.json").exists()


def test_config_rejects_an_unknown_protocol():
    """A saved development condition must identify its frozen design."""
    config = {**development_config(), "protocol": "formal"}
    with pytest.raises(ValueError, match="development"):
        validate_config(config)
