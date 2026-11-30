"""Cross-check budget selection and fixed-batch audit decisions."""

from copy import deepcopy

import numpy as np
import pytest

from knowwhen.budget import audit, deployment_scores, select
from knowwhen.budget_evidence import evaluate
from knowwhen.budget_protocol import CANDIDATES, COVERAGE, development_config
from knowwhen.budget_study import LabelAccess


def test_scores_and_choice_match_scalar_neighbor_calculation():
    """Independently enumerate distances and apply the configured blend weight."""
    rng = np.random.default_rng(3)
    history = rng.normal(size=(24, 2))
    errors = rng.integers(0, 2, len(history))
    inputs = {
        "history_errors": errors,
        "history_geometry": history,
        "history_ids": np.arange(24),
    }
    expected = {}
    for name, size, start in (("validation", 32, 24), ("deployment", 27, 56)):
        query = rng.normal(size=(size, 2))
        maximum = rng.uniform(0.51, 0.99, size)
        probabilities = np.column_stack((maximum, 1 - maximum))
        inputs.update(
            {
                f"{name}_ids": rng.permutation(size) + start,
                f"{name}_geometry": query,
                f"{name}_probabilities": probabilities,
                f"{name}_tie_keys": rng.permutation(size),
            }
        )
        neighbors = [
            np.argsort(((history - row) ** 2).sum(axis=1))[:10] for row in query
        ]
        local = np.array([errors[indices].mean() for indices in neighbors])
        expected[name] = [-maximum, local, (1 - maximum + local) / 2]
    for candidate, scores in zip(CANDIDATES, expected["deployment"], strict=True):
        np.testing.assert_allclose(deployment_scores(inputs, candidate), scores)

    inputs["deployment_predictions"] = np.arange(27) % 2

    def accepted(name, scores):
        return sorted(
            range(len(scores)), key=lambda i: (scores[i], inputs[f"{name}_tie_keys"][i])
        )[: int(COVERAGE * len(scores))]

    validation_errors = np.ones(32, dtype=int)
    validation_errors[accepted("validation", expected["validation"][2])] = 0
    inputs["validation_errors"] = validation_errors
    plan = select(inputs)
    counts = [
        sum(validation_errors[accepted("validation", s)])
        for s in expected["validation"]
    ]
    assert counts.index(min(counts)) == 2
    assert plan["selected_candidate"] == CANDIDATES[2]
    assert plan["validation_errors"] == counts
    before = set(accepted("deployment", expected["deployment"][0]))
    after = set(accepted("deployment", expected["deployment"][2]))
    for key, positions in (("outgoing", before - after), ("incoming", after - before)):
        ordered = sorted(
            positions,
            key=lambda i: (
                expected["deployment"][2][i],
                inputs["deployment_tie_keys"][i],
            ),
        )
        assert plan[f"{key}_ids"] == inputs["deployment_ids"][ordered].tolist()
        assert (
            plan[f"{key}_predictions"]
            == inputs["deployment_predictions"][ordered].tolist()
        )

    inputs["validation_errors"] = np.zeros(32, dtype=int)
    plan = select(inputs)
    assert plan["selected_candidate"] == CANDIDATES[0]
    assert not plan["outgoing_ids"]


def _fixture(size, direction):
    """Construct a fixed 80% acceptance set with size genuine exchanges."""
    config = development_config()
    q = 4 * max(1, size)
    ids = np.arange(q + max(1, size))
    outgoing = list(range(size))
    incoming = list(range(q, q + size))
    labels = np.zeros(len(ids), dtype=int)
    labels[outgoing if direction > 0 else incoming] = abs(direction)
    predictions = np.zeros_like(labels)
    baseline = list(range(q))
    plan = {
        "baseline_ids": baseline,
        "outgoing_ids": outgoing,
        "incoming_ids": incoming,
        "outgoing_predictions": [0] * size,
        "incoming_predictions": [0] * size,
        "history_ids": list(range(10000, 10112)),
        "validation_ids": list(range(10112, 10144)),
    }
    access = LabelAccess(ids.tolist(), labels.tolist(), outgoing, incoming, 112)
    decision = audit(plan, access.query_pair, config)
    data = {"ids": ids, "labels": labels, "predictions": predictions}
    return plan, decision, data, access.events, config


@pytest.mark.parametrize(
    "size,direction,reason,approved,sampled",
    [
        (0, 0, "no_exchange", False, 0),
        (7, 1, "full_census", True, 7),
        (7, -1, "full_census", False, 7),
        (33, 1, "early_pass", True, 8),
        (100, 0, "budget_exhausted", False, 32),
        (513, -1, "budget_exhausted", False, 32),
    ],
)
def test_stop_and_independent_replay(size, direction, reason, approved, sampled):
    """Check empty, odd census, first-pass and truncated schedules."""
    plan, decision, data, ledger, config = _fixture(size, direction)
    result = evaluate(plan, decision, data, ledger, config)
    assert decision["approved"] is approved
    assert decision["stop_reason"] == reason
    assert decision["audit_labels"] == 2 * sampled
    assert result["final_errors"] == result["baseline_errors"] - (
        direction * size if approved else 0
    )
    if size == 100:
        assert [item["sampled_pairs"] for item in decision["checks"]] == [8, 16, 32]
        assert decision["checks"][0]["alpha"] == 0.05 / (2 * 5)


@pytest.mark.parametrize(
    "where,key,value",
    [
        ("plan", "outgoing_ids", [1, 1]),
        ("event", "labels", [0, 0]),
        ("event", "pair_index", -1),
        ("decision", "audit_labels", 0),
        ("check", "pvalue", 1.0),
        ("check", "positive", 10),
        ("check", "alpha", 0.05),
        ("decision", "stop_reason", "full_census"),
        ("decision", "approved", False),
        ("plan", "incoming_predictions", []),
    ],
)
def test_replay_rejects_damaged_records(where, key, value):
    """Raw observations, statistical records and final decisions must agree."""
    plan, decision, data, ledger, config = _fixture(33, 1)
    records = {
        "event": ledger[0],
        "check": decision["checks"][0],
        "decision": decision,
        "plan": plan,
    }
    records[where][key] = value
    with pytest.raises(ValueError):
        evaluate(plan, decision, data, ledger, config)


def test_replay_checks_recorded_pair_identity_and_index_type():
    """Endpoint order and the integer query position identify the charged labels."""
    plan, decision, data, events, config = _fixture(33, 1)
    ledger = {
        "events": [
            {
                **event,
                "step": step,
                "audit_labels": 2 * step,
                "queried_ids": [
                    plan[f"{side}_ids"][event["pair_index"]]
                    for side in ("outgoing", "incoming")
                ],
            }
            for step, event in enumerate(events, 1)
        ]
    }
    assert evaluate(plan, decision, data, ledger, config) == evaluate(
        plan, decision, data, events, config
    )
    index = events[0]["pair_index"]
    ledger["events"][0]["queried_ids"] = [
        plan["incoming_ids"][index],
        plan["outgoing_ids"][index],
    ]
    with pytest.raises(ValueError, match="frozen pair"):
        evaluate(plan, decision, data, ledger, config)
    events[0]["pair_index"] = float(events[0]["pair_index"])
    with pytest.raises(ValueError, match="Invalid purchase"):
        evaluate(plan, decision, data, events, config)


def test_unseen_outcomes_do_not_change_early_decision():
    """Flip all unqueried labels while preserving the purchased prefix."""
    plan, decision, data, ledger, config = _fixture(33, 1)
    seen = {
        plan[f"{side}_ids"][event["pair_index"]]
        for event in ledger
        for side in ("incoming", "outgoing")
    }
    altered = deepcopy(data)
    for position, sample_id in enumerate(altered["ids"]):
        if sample_id not in seen:
            altered["labels"][position] = 1 - altered["labels"][position]
    access = LabelAccess(
        altered["ids"].tolist(),
        altered["labels"].tolist(),
        plan["outgoing_ids"],
        plan["incoming_ids"],
        112,
    )
    assert audit(plan, access.query_pair, config) == decision
    assert access.events == ledger
    result = evaluate(plan, decision, altered, ledger, config)
    assert result["final_errors"] >= result["baseline_errors"] and decision["approved"]


def test_equal_neighbor_distances_use_released_history_order():
    """Break an exact tie at k by release position, independent of query ordering."""
    inputs = {
        "deployment_probabilities": np.array([[0.5, 0.5], [0.6, 0.4]]),
        "deployment_geometry": np.array([[0.0], [1.0]]),
        "history_geometry": np.array([[-1.0], [1.0], [0.0]]),
        "history_errors": np.array([1, 0, 0]),
    }
    candidate = {"method": "local_error", "k": 2}
    np.testing.assert_array_equal(deployment_scores(inputs, candidate), [0.5, 0.0])
    inputs["deployment_geometry"] = inputs["deployment_geometry"][::-1]
    np.testing.assert_array_equal(deployment_scores(inputs, candidate), [0.0, 0.5])
