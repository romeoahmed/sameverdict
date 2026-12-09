"""Verify audit evidence independently from policy decisions and purchased labels."""

from collections import defaultdict
from dataclasses import replace
from fractions import Fraction
from math import factorial

import pytest

from knowwhen.audit import run
from knowwhen.diff import Diff, Unit
from knowwhen.ledger import Ledger
from knowwhen.replay import verify


def _design():
    # Two three-class prediction disagreements and three disjoint replacements.
    return Diff(
        singles=(Unit(0, 0, 0, 1), Unit(1, 1, 0, 2)),
        pairs=(Unit(2, 3, 0, 0), Unit(4, 5, 0, 1), Unit(6, 7, 1, 2)),
        binary=False,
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
    bad.extend(
        replace(result, events=(changed, *tail))
        for changed in (
            replace(a, index=False),
            replace(a, labels=(False,)),
            replace(a, labels=(0,)),
            replace(a, stratum="P"),
        )
    )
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
    # The default terminal design buys all shared disagreements first.
    assert purchased == {0: 0, 1: 0}
    verify(diff, result, truth=purchased, budget=3, seed=8, alpha=alpha)

    class Unreleased(dict):
        def __getitem__(self, key):
            pytest.fail(f"source was asked for unreleased ID {key}")

    with pytest.raises(ValueError, match="transcript"):
        verify(diff, replace(result, events=()), truth=Unreleased(), budget=3, seed=8)
    missing = defaultdict(int)
    with pytest.raises(ValueError, match="Missing source label"):
        verify(diff, result, truth=missing, budget=3, seed=8, alpha=alpha)
    assert not missing


def test_replay_requires_the_first_crossing_even_for_genuine_source_labels():
    """Truncating a profitable path or buying its truthful next pair breaks the plan."""
    diff = Diff((), tuple(Unit(i, 16 + i, 0, 0) for i in range(16)))
    truth = {i: int(i < 16) for i in range(32)}
    seed, level = factorial(16) - 1, Fraction(1, 20)
    result = run(
        diff,
        Ledger(16, lambda ids: tuple(truth[i] for i in ids)),
        seed=seed,
        alpha=level,
        method="directional",
    )
    assert result.approved
    assert len(result.events) == 5
    extra = replace(result.events[-1], index=5)
    for forged in (
        replace(result, events=(*result.events, extra)),
        replace(result, events=result.events[:-1], approved=False, reason="budget"),
    ):
        with pytest.raises(ValueError):
            verify(
                diff,
                forged,
                truth=truth,
                budget=16,
                seed=seed,
                alpha=level,
                method="directional",
            )
