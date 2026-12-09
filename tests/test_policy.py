"""Check the decomposition against full predictions and purchases against source IDs."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

import pytest
from hypothesis import given
from hypothesis import strategies as st

from knowwhen.audit import run
from knowwhen.diff import freeze
from knowwhen.isolated import AuditWorker
from knowwhen.ledger import Ledger


@given(
    st.lists(st.tuples(*(st.integers(0, 3) for _ in range(3))), min_size=2, max_size=40)
)
def test_census_matches_full_policy_losses(rows):
    """Compare with two direct sums, including shared multiclass mistakes."""
    old = {i: row[0] for i, row in enumerate(rows[:-1])}
    new = {i: rows[i][1] for i in reversed(range(1, len(rows)))}
    truth = {i: y for i, (_, _, y) in enumerate(rows)}
    diff = freeze(old, new)
    expected = sum(v != truth[i] for i, v in old.items()) - sum(
        v != truth[i] for i, v in new.items()
    )
    units = diff.singles + diff.pairs
    assert sum(u.gain(tuple(truth[i] for i in u.ids)) for u in units) == expected
    result = run(
        diff,
        Ledger(diff.census_cost, lambda ids: tuple(truth[i] for i in ids)),
        seed=0,
        alpha=Fraction(1, 20),
    )
    assert result.approved == (expected > 0)
    assert result.reason == "census"
    assert result.cost == len({i for u in units for i in u.ids}) == diff.census_cost


@given(
    st.lists(
        st.tuples(st.integers(0, 3), st.integers(-2, 2), st.integers(-2, 2)),
        min_size=3,
        max_size=30,
    )
)
def test_difficulty_matching_preserves_frozen_margins(rows):
    """Tied scores reorder exclusive IDs while retaining each policy's actions."""
    stop = len(rows) - len(rows) // 3
    old = {i: rows[i][0] for i in reversed(range(stop))}
    new = {
        i: (rows[i][0] + i) % 4 for i in reversed(range(len(rows) - stop, len(rows)))
    }
    scores = (
        {i: row[1] for i, row in enumerate(rows)},
        {i: row[2] for i, row in enumerate(rows)},
    )
    plain = freeze(old, new)
    matched = freeze(old, new, match_by=scores)
    assert matched.singles == plain.singles
    assert matched.census_cost == plain.census_cost
    assert [(u.old_id, u.old_prediction) for u in matched.pairs] == [
        (i, old[i])
        for i in sorted(old.keys() - new.keys(), key=lambda i: (scores[0][i], i))
    ]
    assert [(u.new_id, u.new_prediction) for u in matched.pairs] == [
        (i, new[i])
        for i in sorted(new.keys() - old.keys(), key=lambda i: (scores[1][i], i))
    ]


def test_purchase_is_atomic_even_when_retried_or_contended():
    """A failed provider and a competing buyer cannot consume partial units."""
    calls = []

    def fetch(ids):
        calls.append(ids)
        if len(calls) == 1:
            raise LookupError
        return (1, 0)

    ledger = Ledger(2, fetch)
    with pytest.raises(LookupError):
        ledger.buy((1, 2))
    assert ledger.remaining == 2

    def attempt(_):
        try:
            return ledger.buy((1, 2))
        except ValueError:
            return None

    with ThreadPoolExecutor(2) as pool:
        assert set(pool.map(attempt, range(2))) == {(1, 0), None}
    assert len(calls) == 2
    assert ledger.remaining == 0


def test_oracle_is_queried_only_for_a_whole_affordable_unit():
    """Source labels stay in the evaluator's process; each ID has a query trace."""

    class Truth(dict):
        def __getitem__(self, key):
            calls.append(key)
            return super().__getitem__(key)

    calls = []
    diff = freeze({0: 0, 1: 1}, {0: 1, 2: 0}, binary=True)
    truth = Truth({0: 1, 1: 0, 2: 0})
    with AuditWorker(diff, truth) as worker:
        result = worker.run(1, seed=1, alpha=Fraction(1, 20))
        assert calls == [0]
        assert result.cost == 1
        truth[0] = 0
        repeat = worker.run(1, seed=1)
        assert calls == [0, 0]
        assert repeat.events[0].labels == (0,)


def test_freeze_rejects_invalid_contracts_and_owns_its_input():
    """Cancellation cannot hide invalid class codes or overlapping differences."""
    for old, new in [({}, {}), ({0: 0}, {}), ({0: 2}, {0: 2})]:
        with pytest.raises(ValueError):
            freeze(old, new, binary=True)
    with pytest.raises(ValueError, match="difficulty"):
        freeze({0: 0}, {1: 0}, match_by=({0: True}, {1: 0.1}))
    old = {4: 0}
    diff = freeze(old, {4: 1})
    old[4] = 1
    assert diff.singles[0].old_prediction == 0


@pytest.mark.parametrize(("y", "approved"), [(1, True), (0, False)])
def test_terminal_census_can_settle_the_sign_before_the_first_pair(y, approved):
    """A known sign bound does not consume an error allowance or another label."""
    from knowwhen.replay import verify

    diff = freeze({0: 0, 1: 0, 2: 0}, {0: 1, 1: 1, 3: 0}, binary=True)
    truth = {0: y, 1: y}
    alpha = Fraction(1, 20)
    result = run(
        diff,
        Ledger(2, lambda ids: tuple(truth[i] for i in ids)),
        seed=0,
        alpha=alpha,
        method="terminal",
    )
    assert (result.reason, result.approved, result.cost) == ("determined", approved, 2)
    verify(diff, result, budget=2, truth=truth, seed=0, alpha=alpha, method="terminal")
