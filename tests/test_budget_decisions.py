"""Cross-check budget selection and fixed-batch audit decisions."""

import numpy as np
import pytest

from knowwhen.budget import _local_errors, audit, select
from knowwhen.budget_evidence import evaluate
from knowwhen.budget_protocol import CANDIDATES, COVERAGE, budget_config
from knowwhen.budget_study import LabelAccess


def test_scores_and_choice_match_scalar_neighbor_calculation():
    """Independently enumerate distances and apply the configured blend weight."""
    rng = np.random.default_rng(3)
    history = rng.normal(size=(24, 2))
    errors = rng.integers(0, 2, len(history))
    inputs = {
        "history_errors": errors,
        "history_geometry": history,
    }
    expected = {}
    for name, size in (("validation", 32), ("deployment", 27)):
        query = rng.normal(size=(size, 2))
        maximum = rng.uniform(0.51, 0.99, size)
        probabilities = np.column_stack((maximum, 1 - maximum))
        inputs.update(
            {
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

    def accepted(name, scores):
        return sorted(
            range(len(scores)), key=lambda i: (scores[i], inputs[f"{name}_tie_keys"][i])
        )[: int(COVERAGE * len(scores))]

    validation_errors = np.ones(32, dtype=int)
    validation_errors[accepted("validation", expected["validation"][2])] = 0
    inputs["validation_errors"] = validation_errors
    chosen, counts, change = select(inputs)
    expected_counts = [
        sum(validation_errors[accepted("validation", s)])
        for s in expected["validation"]
    ]
    assert expected_counts.index(min(expected_counts)) == 2
    assert chosen == CANDIDATES[2]
    assert counts == expected_counts
    before = set(accepted("deployment", expected["deployment"][0]))
    after = set(accepted("deployment", expected["deployment"][2]))
    for actual, positions in (
        (change.outgoing, before - after),
        (change.incoming, after - before),
    ):
        ordered = sorted(
            positions,
            key=lambda i: (
                expected["deployment"][2][i],
                inputs["deployment_tie_keys"][i],
            ),
        )
        np.testing.assert_array_equal(actual, ordered)

    inputs["validation_errors"] = np.zeros(32, dtype=int)
    chosen, _, change = select(inputs)
    assert chosen == CANDIDATES[0]
    assert not change.outgoing.size


def _audit_case(size, direction):
    """Construct a fixed 80% acceptance set with size genuine exchanges."""
    config = budget_config()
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
    ],
)
def test_stop_and_independent_replay(size, direction, reason, approved, sampled):
    """Check empty, odd census, first-pass and truncated schedules."""
    plan, decision, data, ledger, config = _audit_case(size, direction)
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
        ("decision", "audit_labels", 0),
        ("check", "pvalue", 1.0),
    ],
)
def test_replay_rejects_damaged_records(where, key, value):
    """Raw observations, statistical records and final decisions must agree."""
    plan, decision, data, ledger, config = _audit_case(33, 1)
    records = {
        "event": ledger[0],
        "check": decision["checks"][0],
        "decision": decision,
        "plan": plan,
    }
    records[where][key] = value
    with pytest.raises(ValueError):
        evaluate(plan, decision, data, ledger, config)


def test_replay_rejects_noninteger_purchase_index():
    """JSON numbers used as pair indices must be integers even at the same value."""
    plan, decision, data, events, config = _audit_case(33, 1)
    events[0]["pair_index"] = float(events[0]["pair_index"])
    with pytest.raises(ValueError, match="Query event"):
        evaluate(plan, decision, data, events, config)


def test_audit_accumulates_mixed_pairs_and_stops_at_the_second_look():
    """Unseen pairs can reverse the realized gain after the second look."""
    plan, _, data, _, config = _audit_case(33, 0)
    order = np.random.default_rng(config["split_seed"] + 3).permutation(33)
    outgoing, incoming = (
        np.array(plan[f"{side}_ids"])[order] for side in ("outgoing", "incoming")
    )
    labels = data["labels"]
    labels[outgoing[:3]] = 1
    labels[incoming[3]] = 1
    labels[outgoing[4]] = labels[incoming[4]] = 1
    labels[outgoing[8:16]] = 1
    for unseen in (0, 1):
        labels[incoming[16:]] = unseen
        access = LabelAccess(
            data["ids"], labels, plan["outgoing_ids"], plan["incoming_ids"], 112
        )
        decision = audit(plan, access.query_pair, config)
        assert [
            (c["positive"], c["negative"], c["approved"]) for c in decision["checks"]
        ] == [(3, 1, False), (11, 1, True)]
        assert [e["pair_index"] for e in access.events] == order[:16].tolist()
        assert decision["stop_reason"] == "early_pass"
        assert decision["audit_labels"] == 32
        result = evaluate(plan, decision, data, access.events, config)
        assert result["baseline_errors"] - result["final_errors"] == 10 - 17 * unseen


def test_equal_neighbor_distances_use_released_history_order():
    """Only the earlier purchase contributes when two neighbors tie at the cutoff."""
    inputs = {
        "deployment_geometry": np.array([[0.0], [1.0]]),
        "history_geometry": np.array([[-1.0], [1.0], [0.0]]),
        "history_errors": np.array([1, 0, 0]),
    }
    np.testing.assert_array_equal(_local_errors(inputs, "deployment", 2), [0.5, 0.0])
    for key in ("history_geometry", "history_errors"):
        inputs[key] = inputs[key][[1, 0, 2]]
    np.testing.assert_array_equal(_local_errors(inputs, "deployment", 2), [0, 0])
