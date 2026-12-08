"""Check the decomposition against full predictions and purchases against source IDs."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import permutations, product

import pytest
from hypothesis import given
from hypothesis import strategies as st

from knowwhen.audit import inspect_prefix, run
from knowwhen.diff import Diff, Unit, freeze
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
    assert len(calls) == 2 and ledger.remaining == 0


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
        assert calls == [0] and result.cost == 1
        with pytest.raises(ValueError, match="unaffordable"):
            worker.prefix(1, (("P", 0),))
        assert calls == [0]
        # A new trial purchases the same ID again from the parent.
        truth[0] = 0
        prefix = worker.prefix(1, (("S", 0),))
        assert calls == [0, 0] and prefix.length == 0


def test_prefix_selection_deploys_only_completed_balanced_changes():
    """Verify hybrid selection against every computed prefix total including zero."""
    units = tuple(Unit(i, i, 0, 1) for i in range(3))
    diff = Diff(units, ())
    for truth, indices in product(product(range(3), repeat=3), permutations(range(3))):
        order = tuple(("S", i) for i in indices)

        def ledger(b, truth=truth):
            return Ledger(b, lambda ids: tuple(truth[i] for i in ids))

        scores = [0]
        for i in indices:
            scores.append(scores[-1] + (truth[i] != 0) - (truth[i] != 1))
        best = inspect_prefix(diff, ledger(2), order, best=True)
        assert (best.length, best.gain) == (
            scores[:3].index(max(scores[:3])),
            max(scores[:3]),
        )
        assert best.selected_after_observation and len(best.events) == 2
        fixed = inspect_prefix(diff, ledger(3), order)
        assert (fixed.length, fixed.gain) == (
            3 if scores[3] > 0 else 0,
            max(0, scores[3]),
        )
        assert not fixed.selected_after_observation
    with pytest.raises(ValueError, match="unaffordable"):
        inspect_prefix(diff, Ledger(0, lambda _: ()), (("S", 0),))


def test_freeze_rejects_invalid_contracts_and_owns_its_input():
    """Cancellation cannot hide invalid class codes or overlapping differences."""
    for old, new in [({}, {}), ({0: 0}, {}), ({0: 2}, {0: 2})]:
        with pytest.raises(ValueError):
            freeze(old, new, binary=True)
    with pytest.raises(ValueError):
        Diff((Unit(0, 0, 0, 1),), (Unit(0, 1, 0, 1),))
    old = {4: 0}
    diff = freeze(old, {4: 1})
    old[4] = 1
    assert diff.singles[0].old_prediction == 0


@pytest.mark.parametrize("y,approved", [(1, True), (0, False)])
def test_scheduled_census_can_settle_the_sign_before_the_first_pair(y, approved):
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
        method="scheduled",
    )
    assert (result.reason, result.approved, result.cost) == ("determined", approved, 2)
    verify(diff, result, budget=2, truth=truth, seed=0, alpha=alpha, method="scheduled")
