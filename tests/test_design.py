"""Acquisition, conditional joint testing and replay under mixed label costs."""

import json
from dataclasses import replace
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial

import pytest

from knowwhen import Allocation, Method, rank_hex, read_rank, run
from knowwhen.diff import Diff, Unit, freeze
from knowwhen.ledger import Ledger
from knowwhen.replay import verify, verify_design
from knowwhen.sampling import memberships, orders
from knowwhen.tails import fixed_pass, shifted_pvalue


def test_uniform_pooled_rank_and_json_encoding():
    """Check all permutations and lossless storage beyond Python's decimal limit."""
    grouped = set()
    for seed in range(factorial(5)):
        indices, residual = orders(3, 2, seed)
        strata = memberships(3, 2, residual)
        streams = tuple(iter(a) for a in indices)
        grouped.add(tuple((h, next(streams[h])) for h in strata))
    assert len(grouped) == factorial(5)
    rank = factorial(2000) - 1
    assert read_rank(json.loads(json.dumps(rank_hex(rank)))) == rank
    with pytest.raises(ValueError):
        read_rank("01")


def test_fixed_test_controls_every_small_stratified_null():
    """Integrate the two-layer rejection region over independent uniform subsets."""
    alpha = Fraction(1, 4)
    alphabet = (-1, 0, 1)
    s, r = 4, 3
    for a, b in product(
        combinations_with_replacement(alphabet, s),
        combinations_with_replacement(alphabet, r),
    ):
        if sum(a) + sum(b) > 0:
            continue
        for i, j in ((1, 2), (3, 2), (4, 1), (2, 3)):
            count = sum(
                fixed_pass(s, r, x, y, alpha)
                for x, y in product(combinations(a, i), combinations(b, j))
            )
            assert count <= alpha * comb(s, i) * comb(r, j)


def test_fixed_threshold_matches_every_null_rectangle():
    """Check the optimized inversion against direct intersection over null splits."""
    s, r, level = 4, 3, Fraction(1, 4)
    cut = level / 4

    def tail(size, data, gain):
        return shifted_pvalue(
            data.count(1),
            data.count(-1),
            sampled=len(data),
            population=size,
            null_gain=gain,
        )

    for i, j in product(range(s), range(r)):
        for x, y in product(
            combinations_with_replacement((-1, 0, 1), i),
            combinations_with_replacement((-1, 0, 1), j),
        ):
            tails = (
                (tail(s, x, d), tail(r, y, -d))
                for d in range(-min(s, r), min(s, r) + 1)
            )
            expected = all(
                min(a, b) <= cut or (max(a, b) - cut) ** 2 <= level - 2 * cut + cut**2
                for a, b in tails
            )
            assert fixed_pass(s, r, x, y, level) == expected


@pytest.mark.parametrize("method", list(Method))
def test_both_budget_regimes_replay_purchases_and_stops(method):
    """Replay the pooled fallback and both cost strata against trusted unit labels."""
    diff = Diff(
        tuple(Unit(i, i, 0, 1) for i in range(5)),
        tuple(Unit(5 + i, 10 + i, 0, 1) for i in range(5)),
    )
    truth = {i: (i % 3) for i in range(15)}
    allocations = tuple(Allocation) if method in {"directional", "rate"} else (None,)
    for budget, allocation in product((0, 1, 4, 5, 10, 15), allocations):
        args = {
            "seed": 19313,
            "alpha": Fraction(1, 5),
            "method": method,
            "allocation": allocation,
        }
        result = run(
            diff, Ledger(budget, lambda ids: tuple(truth[i] for i in ids)), **args
        )
        verify(diff, result, truth=truth, budget=budget, **args)
        assert result.cost <= budget
        assert (result.reason == "census") == (budget >= diff.census_cost)


def test_verify_frozen_pairing_and_predictions():
    """Swapping incoming endpoints changes a frozen matched design."""
    old = {0: 0, 1: 1, 2: 1}
    new = {0: 1, 3: 0, 4: 1}
    diff = freeze(old, new)
    verify_design(diff, old, new)
    with pytest.raises(ValueError):
        verify_design(diff, old, {0: 1, 4: 1, 3: 0})


@pytest.mark.parametrize(
    ("a", "k", "fixed", "pooled"),
    [(8, 0, Fraction(1, 15), Fraction(5, 143)), (6, 2, Fraction(0), Fraction(21, 572))],
)
def test_two_fixed_designs_reverse_their_power_order(a, k, fixed, pooled):
    """Compute exact terminal probabilities without reusing either acquisition loop."""
    s, r, budget = 12, 2, 10
    level = Fraction(1, 20)
    powers = [Fraction(0), Fraction(0)]
    for m, n in product(range(budget + 1), range(r + 1)):
        cost = m + 2 * n
        if cost not in (budget - 1, budget):
            continue
        # Given m singles and n pairs, hitting B (instead of stopping at B-1)
        # requires the final item to cost two. Every ordering can hit B-1.
        completion = Fraction(n, m + n) if cost == budget else 1
        for i, j in product(range(m + 1), range(n + 1)):
            ways = comb(a, i) * comb(s - a, m - i) * comb(k, j) * comb(r - k, n - j)
            if not ways:
                continue
            x = [1] * i + [-1] * (m - i)
            y = [1] * j + [-1] * (n - j)
            if (m, n) == (8, 1) and fixed_pass(s, r, x, y, level):
                powers[0] += Fraction(ways, comb(s, m) * comb(r, n))
            if (
                shifted_pvalue(i + j, m + n - i - j, sampled=m + n, population=s + r)
                <= level
            ):
                powers[1] += completion * Fraction(ways, comb(s + r, m + n))
    assert powers == [fixed, pooled]


def test_pooled_sign_design_rejects_directed_acquisition_even_with_a_census():
    """An explicit stratum choice cannot accompany a uniform pooled certificate."""
    diff = freeze({0: 0}, {0: 1}, binary=True)
    ledger = Ledger(1, lambda _: pytest.fail("validated design after buying a label"))
    for method in ("terminal", "pooled-sign"):
        with pytest.raises(ValueError, match="allocation"):
            run(
                diff,
                ledger,
                seed=0,
                alpha=Fraction(1, 20),
                method=method,
                allocation="variance",
            )


def test_design_replay_rejects_equal_looking_nonnumeric_types():
    """A forged Boolean compares equal to the integer ID in a dataclass."""
    old, new = {0: 0, 1: 0}, {0: 1, 2: 0}
    diff = freeze(old, new)
    bad = replace(diff, singles=(replace(diff.singles[0], old_id=False),))
    assert bad == diff
    with pytest.raises(ValueError, match="frozen difference"):
        verify_design(bad, old, new)


@pytest.mark.parametrize("rank", [True, -1, 2, 1000000])
@pytest.mark.parametrize("budget", [0, 3])
def test_invalid_paired_ranks_fail_before_any_purchase(rank, budget):
    """Check the mixed-radix overflow even on the fixed-order census path."""
    diff = freeze({0: 0, 1: 0}, {0: 1, 2: 0})
    with pytest.raises(ValueError, match=r"[Rr]ank"):
        run(
            diff,
            Ledger(budget, lambda _: pytest.fail("unexpected purchase")),
            seed=rank,
        )
