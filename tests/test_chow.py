"""Check the policy estimand, purchase boundary and frozen matching by definition."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import factorial

import pytest
from hypothesis import given
from hypothesis import strategies as st

from knowwhen import (
    AuditWorker,
    Ledger,
    freeze,
    freeze_chow,
    run_chow,
    verify_chow,
    verify_chow_design,
    verify_design,
)


@pytest.mark.parametrize("price", [F(1, 4), F(3, 4)])
def test_chow_census_equals_direct_batch_loss(price):
    """Include all three changed actions, equal accepts and joint rejects."""
    old, new = {0: 0, 1: 2, 2: 0, 3: 1}, {0: 2, 1: 2, 4: 1}
    matrix = [[0, F(1, 2), 1], [F(1, 4), 0, 1], [F(2, 3), F(1, 3), 0]]
    plan = freeze_chow(old, new, reject_cost=price, loss=matrix)
    for labels in product(range(3), repeat=4):
        truth = {0: labels[0], 1: 1, 2: labels[1], 3: labels[2], 4: labels[3], 5: 2}

        def total(policy, labels):
            return sum(
                matrix[y][policy[i]] if i in policy else price
                for i, y in labels.items()
            )

        direct = total(old, truth) - total(new, truth)
        assert sum(u.gain(truth[u.id], plan.loss) for u in plan.units) == direct
        result = run_chow(
            plan,
            Ledger(4, lambda ids, truth=truth: tuple(truth[i] for i in ids)),
            alpha=F(1, 20),
            seed=5,
        )
        assert result.approved == (direct > 0)
        assert set(dict(result.purchases)) == {0, 2, 3, 4}
        assert result.reason == "census"


def test_shifted_two_point_terminal_counts_only_identified_successes():
    """Compare the public runner with subset counts under the least-favorable urn."""
    # Outgoing errors and incoming corrects both become successes. H = 3/2.
    plan = freeze_chow({0: 0, 1: 0, 2: 0}, {3: 1}, reject_cost=F(1, 4))
    truth = (1, 1, 0, 1)
    for rank in range(factorial(4)):
        result = run_chow(
            plan,
            Ledger(2, lambda ids: tuple(truth[i] for i in ids)),
            alpha=F(1, 3),
            seed=rank,
            method="terminal",
        )
        assert result.cost == 2
        # A single success has upper-tail probability 1/2. Two exclude the null.
        assert result.approved == all(i != 2 for i, _ in result.purchases)
        verify_chow(
            plan,
            result,
            truth=dict(result.purchases),
            budget=2,
            alpha=F(1, 3),
            seed=rank,
            method="terminal",
        )
        with pytest.raises(ValueError, match="transcript"):
            verify_chow(
                plan,
                replace(result, purchases=result.purchases[::-1]),
                truth=dict(result.purchases),
                budget=2,
                alpha=F(1, 3),
                seed=rank,
                method="terminal",
            )


def test_unequal_coverage_price_reverses_the_whole_decision():
    """Four new rejections save one error at a cost of four rejection fees."""
    old = dict.fromkeys(range(5), 0)
    truth = (1, 0, 0, 0, 0)
    for price, expected in ((F(1, 8), True), (F(1, 4), False), (F(1, 2), False)):
        plan = freeze_chow(old, {4: 0}, reject_cost=price)
        result = run_chow(
            plan,
            Ledger(4, lambda ids: tuple(truth[i] for i in ids)),
            alpha=F(1, 20),
            seed=0,
        )
        assert result.approved == expected
    plan = freeze_chow({}, {}, reject_cost=F(1, 2))
    assert len(plan) == 0
    with pytest.raises(ValueError, match="predicted class"):
        freeze_chow({0: 2}, {}, loss=((0, 1), (1, 0)), reject_cost=F(1, 2))


def test_matching_preserves_margins_and_shared_order_and_breaks_ties_by_id():
    """Freeze risk ranks on each side and check the actual matched ID pairs."""
    old, new = dict.fromkeys((7, 3, 1, 2), 0), dict.fromkeys((7, 5, 4, 6), 1)
    scores = ({3: 0.9, 1: 0.1, 2: 0.1}, {5: 0.5, 4: 0.8, 6: 0.3})
    matched = freeze(old, new, match_by=scores)
    assert [u.ids for u in matched.pairs] == [(1, 6), (2, 5), (3, 4)]
    assert matched.singles == freeze(old, new).singles
    verify_design(matched, old, new, match_by=scores)
    with pytest.raises(ValueError, match="source policies"):
        verify_design(matched, old, new)


def test_lattice_sharpening_on_every_small_mixed_binary_null():
    """Enumerate all labelings and uniform ranks at unequal coverage."""
    old, new = {0: 0, 1: 0, 2: 0}, {0: 1, 3: 1}
    price, alpha = F(1, 3), F(1, 3)
    plan = freeze_chow(old, new, reject_cost=price, binary=True)
    assert plan.null_total == 2  # The unrounded cap is 7/3.
    assert max(u.width for u in plan.units) == 2
    assert not plan.endpoints_only
    for labels in product((0, 1), repeat=4):
        gain = (
            sum(labels[i] != y for i, y in old.items())
            - sum(labels[i] != y for i, y in new.items())
            - price * (len(old) - len(new))
        )
        if gain > 0:
            continue
        for method in ("terminal", "anytime"):
            errors = 0
            for rank in range(factorial(4)):
                ledger = Ledger(
                    3, lambda ids, labels=labels: tuple(labels[i] for i in ids)
                )
                trial = run_chow(plan, ledger, alpha=alpha, seed=rank, method=method)
                errors += trial.approved
            assert F(errors, factorial(4)) <= alpha


def test_lattice_cap_certifies_before_the_null_is_ruled_out():
    """Three paid rows cross even though a harmful completion is possible."""
    old = dict.fromkeys((0, 1, 2, 3, 4, 6), 0)
    plan = freeze_chow(old, {0: 1, 5: 1, 6: 1}, reject_cost=F(1, 2))
    seed = factorial(7) - 1
    source = {0: 1, 1: 1, 2: 1}
    result = run_chow(
        plan,
        Ledger(3, lambda ids: tuple(source[i] for i in ids)),
        seed=seed,
        alpha=F(1, 10),
        method="anytime",
    )
    assert result.approved
    assert result.purchases == tuple(source.items())
    verify_chow(
        plan,
        result,
        truth=source,
        budget=3,
        seed=seed,
        alpha=F(1, 10),
        method="anytime",
    )


@given(st.data())
def test_census_is_the_direct_loss_difference_at_arbitrary_coverages(data):
    """Compare random frozen losses with direct evaluation, including empty maps."""
    k = data.draw(st.integers(1, 4))
    classes = st.integers(0, k - 1)
    rational = st.fractions(0, 1, max_denominator=12)
    matrix = data.draw(
        st.lists(st.lists(rational, min_size=k, max_size=k), min_size=k, max_size=k)
    )
    price = data.draw(st.fractions(F(1, 20), F(19, 20), max_denominator=20))
    action = st.none() | classes
    rows = data.draw(st.lists(st.tuples(classes, action, action), max_size=12))
    old = {i: a for i, (_, a, _) in enumerate(rows) if a is not None}
    new = {i: b for i, (_, _, b) in enumerate(rows) if b is not None}
    direct = sum(
        (price if a is None else matrix[y][a]) - (price if b is None else matrix[y][b])
        for y, a, b in rows
    )
    diff = freeze_chow(old, new, reject_cost=price, loss=matrix)
    folded = F(0)
    paid = []
    for i, (_, a, b) in enumerate(rows):
        support = {diff.loss.at(a, y) - diff.loss.at(b, y) for y in range(k)}
        if len(support) == 1:
            folded += support.pop()
        else:
            paid.append(i)
    assert paid == [u.id for u in diff.units]
    assert folded + sum(u.gain(rows[u.id][0], diff.loss) for u in diff.units) == direct
    trial = run_chow(
        diff, Ledger(len(diff), lambda ids: tuple(rows[i][0] for i in ids)), seed=0
    )
    assert trial.approved == (direct > 0)
    verify_chow_design(diff, old, new, reject_cost=price, loss=matrix)


@pytest.mark.parametrize("price", [F(1, 4), F(1, 2), F(3, 4)])
def test_constant_only_changes_settle_without_a_label(price):
    """A gain known from both loss columns can be positive, zero or negative."""
    diff = freeze_chow({7: 1}, {}, reject_cost=price, loss=((0, F(1, 2)), (1, F(1, 2))))
    assert diff.units == ()
    assert diff.null_total == price - F(1, 2)
    for method in ("terminal", "anytime"):
        trial = run_chow(
            diff, Ledger(1, lambda _: pytest.fail("purchase")), seed=0, method=method
        )
        assert (trial.cost, trial.approved, trial.reason) == (
            0,
            price < F(1, 2),
            "determined",
        )
        verify_chow(diff, trial, truth={}, budget=1, seed=0, method=method)


def test_one_label_settles_a_switch_with_three_known_gains():
    """Three known gains of 1/8 leave just one uncertain row in the paid census."""
    diff = freeze_chow(
        {7: 0, 8: 1, 9: 1, 10: 1},
        {},
        reject_cost=F(1, 2),
        loss=((0, F(5, 8)), (1, F(5, 8))),
    )
    for label in (0, 1):
        labels = {7: label}
        trial = run_chow(
            diff,
            Ledger(1, lambda ids, labels=labels: tuple(labels[i] for i in ids)),
            seed=0,
        )
        assert (trial.purchases, trial.approved, trial.reason) == (
            ((7, label),),
            bool(label),
            "census",
        )


@pytest.mark.parametrize("method", ["terminal", "anytime"])
@pytest.mark.parametrize("reverse", [False, True])
def test_forced_nonempty_design_spends_nothing_even_at_census(method, reverse):
    """A dominated action can be identified from attainable costs alone."""
    a, b = {0: 0, 1: 1}, {}
    if reverse:
        a, b = b, a
    plan = freeze_chow(a, b, reject_cost=F(3, 4), loss=((0, 0), (1, 0)))
    for budget in (0, 1, 2, 3):
        trial = run_chow(
            plan,
            Ledger(budget, lambda _: pytest.fail("unexpected purchase")),
            seed=0,
            method=method,
        )
        assert (trial.approved, trial.cost, trial.reason) == (reverse, 0, "determined")


def test_worker_stops_at_futility_and_replay_rejects_coerced_fields():
    """Verify the release boundary and typed design independently of the worker."""
    old = dict.fromkeys(range(8), 0)
    diff = freeze_chow(old, {}, reject_cost=F(3, 4))
    calls = []

    class Source(dict):
        def __getitem__(self, key):
            calls.append(key)
            return super().__getitem__(key)

    with AuditWorker(diff, Source(dict.fromkeys(old, 0))) as worker:
        trial = worker.run(5, seed=0, method="anytime")
        assert worker.run(8, seed=0, method="anytime") == trial
    assert (trial.approved, trial.reason, trial.cost) == (False, "determined", 2)
    assert calls == [i for i, _ in trial.purchases] * 2
    verify_chow(
        diff, trial, truth=dict(trial.purchases), budget=5, seed=0, method="anytime"
    )
    with pytest.raises(ValueError, match="transcript"):
        verify_chow(
            diff,
            replace(trial, approved=0),
            truth=dict(trial.purchases),
            budget=5,
            seed=0,
            method="anytime",
        )
    forged = replace(diff, units=(replace(diff.units[0], id=False), *diff.units[1:]))
    with pytest.raises(ValueError, match="source policies"):
        verify_chow_design(forged, old, {}, reject_cost=F(3, 4))


def test_terminal_never_approves_a_loss_ruled_in_by_the_paid_ids():
    """A rare sample can cross the tail bound even when known widths force a tie."""
    from knowwhen.endpoint import bounded_pvalue

    old = {i: int(i >= 2) for i in range(100)}
    price = F(1, 2)
    matrix = ((0, price - F(1, 196)), (1, price))
    plan = freeze_chow(old, {}, reject_cost=price, loss=matrix)
    widths = [u.width for u in plan.units]
    assert set(widths) == {1, F(1, 196)}
    assert bounded_pvalue(widths, [0, 1], null_total=plan.null_total) <= F(1, 20)
    trial = run_chow(plan, Ledger(2, lambda ids: ids), seed=factorial(100) - 1)
    assert (trial.approved, trial.reason, trial.cost) == (False, "determined", 2)


@pytest.mark.parametrize(
    ("errors", "mean_cost"), [(0, 2), (2, F(18, 7)), (6, F(23, 4))]
)
def test_exact_futility_cost_on_harmful_and_neutral_coverage_cuts(errors, mean_cost):
    """Enumerate every order by choosing which of eight offered labels are errors."""
    from itertools import combinations

    old = dict.fromkeys(range(8), 0)
    diff = freeze_chow(old, {}, reject_cost=F(3, 4))
    costs = []
    for positive in combinations(old, errors):
        trial = run_chow(
            diff,
            Ledger(
                7, lambda ids, positive=positive: tuple(int(i in positive) for i in ids)
            ),
            seed=factorial(8) - 1,
            method="anytime",
        )
        assert not trial.approved
        costs.append(trial.cost)
    assert F(sum(costs), len(costs)) == mean_cost


def test_threshold_only_switch_uses_the_frozen_binary_likelihood():
    """Nested accepts give a three-hit approval before benefit is logically forced."""
    diff = freeze_chow(dict.fromkeys(range(8), 0), {}, reject_cost=F(3, 8))
    result = run_chow(diff, Ledger(4, lambda ids: (1,)), seed=0, method="anytime")
    assert (result.reason, result.cost) == ("certified", 3)
    assert result.approved
