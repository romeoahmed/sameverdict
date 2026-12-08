"""Check the policy estimand, purchase boundary and frozen matching by definition."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import factorial

import pytest

from knowwhen import Ledger, freeze, freeze_chow, run_chow, verify_chow, verify_design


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
    assert plan.width == 2
    assert not plan.endpoints_only
    for labels in product((0, 1), repeat=4):
        gain = (
            sum(labels[i] != y for i, y in old.items())
            - sum(labels[i] != y for i, y in new.items())
            - price * (len(old) - len(new))
        )
        if gain > 0:
            continue
        for method in ("terminal", "mixture", "kelly", "ons"):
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
        alpha=F(1, 20),
        method="mixture",
    )
    assert result.approved
    assert result.purchases == tuple(source.items())
    verify_chow(
        plan,
        result,
        truth=source,
        budget=3,
        seed=seed,
        alpha=F(1, 20),
        method="mixture",
    )
