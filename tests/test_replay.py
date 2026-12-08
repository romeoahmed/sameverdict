"""Verify audit evidence independently from policy decisions and purchased labels."""

from dataclasses import replace
from fractions import Fraction
from itertools import product
from math import factorial

import pytest

from knowwhen.audit import inspect_prefix, run
from knowwhen.diff import Diff, Unit
from knowwhen.ledger import Ledger
from knowwhen.prefix import certified_prefixes
from knowwhen.replay import verify, verify_certified_prefixes, verify_prefix


def _design():
    # Two three-class prediction disagreements and three disjoint replacements.
    return Diff(
        singles=(Unit(0, 0, 0, 1), Unit(1, 1, 0, 2)),
        pairs=(Unit(2, 3, 0, 0), Unit(4, 5, 0, 1), Unit(6, 7, 1, 2)),
        binary=False,
    )


@pytest.mark.parametrize("method", ["joint", "scheduled"])
def test_small_census_and_budgeted_histories(method):
    """Check varied populations, inspection budgets, and outcome-dependent choices."""
    diff = _design()
    for labels, budget in product(product(range(3), repeat=2), (2, 5, 7, 8)):
        truth = dict(enumerate((*labels, 1, 0, 1, 0, 0, 1)))
        alpha = Fraction(1, 3)
        ledger = Ledger(budget, lambda ids, y=truth: tuple(y[i] for i in ids))
        result = run(diff, ledger, seed=23, alpha=alpha, method=method)
        verify(
            diff,
            result,
            truth=truth,
            budget=budget,
            seed=23,
            alpha=alpha,
            method=method,
        )


def test_purchase_and_decision_tampering():
    """Reject missing, extra, reordered, forged and bool-as-int observations."""
    diff = _design()
    truth = dict(enumerate((2, 1, 1, 0, 1, 0, 0, 1)))
    budget = 8
    alpha = Fraction(1, 20)
    result = run(
        diff,
        Ledger(budget, lambda ids: tuple(truth[i] for i in ids)),
        seed=3,
        alpha=alpha,
    )
    a, *tail = result.events
    bad = [
        replace(result, events=result.events[1:]),
        replace(result, events=(*result.events, a)),
        replace(result, events=tuple(reversed(result.events))),
        replace(result, approved=not result.approved),
        replace(result, reason="budget"),
    ]
    for changed in (
        replace(a, index=False),
        replace(a, labels=(False,)),
        replace(a, labels=(0,)),
        replace(a, stratum="P"),
    ):
        bad.append(replace(result, events=(changed, *tail)))
    for forged in bad:
        with pytest.raises(ValueError):
            verify(diff, forged, truth=truth, budget=budget, seed=3, alpha=alpha)


def test_replay_can_use_only_released_truth():
    """Verification of purchases does not require an evaluation-label census."""
    diff = _design()
    truth = dict(enumerate((0, 0, 0, 0, 0, 0, 0, 0)))
    purchased = {}

    def query(ids):
        purchased.update((i, truth[i]) for i in ids)
        return tuple(truth[i] for i in ids)

    alpha = Fraction(1, 20)
    result = run(diff, Ledger(3, query), seed=8, alpha=alpha)
    assert len(purchased) < len(truth)
    verify(diff, result, truth=purchased, budget=3, seed=8, alpha=alpha)
    with pytest.raises(ValueError):
        verify(diff, result, truth={}, budget=3, seed=8, alpha=alpha)


@pytest.mark.parametrize("best,budget", [(False, 5), (True, 5), (True, 4)])
def test_replay_fully_observed_prefix(best, budget):
    """Catch a hybrid selection inconsistent with complete prefix sums."""
    diff = _design()
    truth = dict(enumerate((1, 0, 0, 1, 0, 0, 1, 0)))
    # +1 then -1 then +1: best chooses the first maximal gain.
    order = (("S", 0), ("P", 0), ("P", 2))
    result = inspect_prefix(
        diff, Ledger(budget, lambda ids: tuple(truth[i] for i in ids)), order, best=best
    )
    verify_prefix(diff, result, truth=truth, budget=budget, order=order, best=best)
    with pytest.raises(ValueError):
        verify_prefix(
            diff,
            replace(result, gain=result.gain + 1),
            truth=truth,
            budget=budget,
            order=order,
            best=best,
        )


def test_replay_certified_prefix_family():
    """Check a full and a partial projection against the final released purchases."""
    diff = Diff(tuple(Unit(i, i, 0, 1) for i in range(10)), (), binary=True)
    truth = dict.fromkeys(range(10), 1)
    order = tuple(("S", i) for i in range(10))
    lengths = (2, 8, 10)
    level = Fraction(1, 20)
    # The last rank preserves the frozen unit order in this deterministic example.
    seed = factorial(10) - 1
    ledger = Ledger(5, lambda ids: tuple(truth[i] for i in ids))
    result = run(diff, ledger, seed=seed, alpha=level)
    verify(diff, result, truth=truth, budget=5, seed=seed, alpha=level)
    valid = certified_prefixes(diff, result, order, lengths, alpha=level)
    assert valid == (2, 8)
    verify_certified_prefixes(diff, result, order, lengths, valid, alpha=level)
    with pytest.raises(ValueError):
        verify_certified_prefixes(diff, result, order, lengths, (2, 8, 10), alpha=level)
