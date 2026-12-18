from dataclasses import replace

import pytest

from sameverdict import Disagreement, Pair, Plan, Rule, Schedule, run, verify
from sameverdict.audit import ID, Label


@pytest.mark.parametrize("margin", [0, 1, 2])
def test_compare_skips_agreements_and_handles_a_third_class(margin: int):
    old = {0: "cat", 1: "dog", 2: "dog", 3: "dog"}
    new = {0: "cat", 1: "bat", 2: "bat", 3: "bat"}
    truth = {1: "bat", 2: "bat", 3: "owl"}
    plan = Plan.compare(old, new, budget=9, margin=margin)
    assert set(plan.units) == {Disagreement(i, "dog", "bat") for i in truth}
    receipt = run(plan, lambda ids: {i: truth[i] for i in ids})
    assert receipt.approved == (2 > margin)
    assert receipt.cost == receipt.labels <= 3
    verify(plan, receipt, truth)


def test_no_charge_when_the_frozen_rule_cannot_approve():
    def unused(ids):
        pytest.fail(f"Unnecessary purchase of {ids}")

    assert not run(Plan.compare({1: 0}, {1: 0}, budget=1), unused).approved
    # The challenger could win every row and still fail this one-draw test.
    plan = Plan.compare({1: 0, 2: 0}, {1: 1, 2: 1}, budget=1)
    result = run(plan, unused)
    assert not result.approved and result.cost == result.rounds == 0


def test_atomic_batches_and_replay():
    plan = Plan(
        Rule.threshold(7, 4),
        (Pair("old", "new"), 1, 2, 3, 4, 5, 6),
        prices=(3, 2, 1, 1, 2, 1, 1),
    )
    truth: dict[ID, Label] = {"old": 0.2, "new": 0.9, 1: 1, 2: -1, 3: -1, 4: 1, 5: 1}
    calls = []

    def buy(ids):
        calls.append(ids)
        return {i: truth[i] for i in ids}

    result = run(plan, buy)
    assert calls == [("old", "new", 1, 2, 3), (4, 5)]
    assert result.approved and (result.rounds, result.labels, result.cost) == (2, 7, 10)
    verify(plan, result, truth)
    with pytest.raises(ValueError, match="purchased IDs"):
        run(plan, lambda ids: truth)
    with pytest.raises(ValueError, match="source"):
        verify(plan, result, {**truth, "old": 0.1})
    with pytest.raises(ValueError, match="scheduled block"):
        verify(replace(plan, static=True), result, truth)
    with pytest.raises(ValueError, match="charge"):
        verify(plan, replace(result, cost=9), truth)
    with pytest.raises(ValueError, match="stopping"):
        verify(plan, replace(result, batches=(*result.batches, ((6, -1),))), truth)


def test_rounds_and_labels_can_favor_different_schedules():
    rule = Rule.sign_test(512, 64)
    schedule = Schedule((1,) * rule.size, extra=12)
    assert schedule.extra_for(rule.minimum, rounds=3) == 12
    assert schedule.checkpoints(rule.minimum) == (38, 51, 64)
    plan = Plan(rule, tuple(range(rule.size)), extra=3)

    def ties(ids):
        return dict.fromkeys(ids, 0)

    adaptive = run(plan, ties)
    fixed = run(replace(plan, static=True), ties)
    assert not adaptive.approved and not fixed.approved
    assert (adaptive.rounds, adaptive.cost) == (5, 63)
    assert (fixed.rounds, fixed.cost) == (9, 61)
