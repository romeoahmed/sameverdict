"""Retain the eight-box comparator as a historical experiment."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product

import pytest

from experiments.bounded_study import bounded_pass
from experiments.stake_study import first_decision, laplace


def test_bounded_census_and_impossibility():
    """Resolve exact and logically forced gains at rational-valued losses."""
    assert bounded_pass(2, 1, [F(1, 7), F(1, 8)], [F(-1, 6)], F(1, 100))
    assert not bounded_pass(1, 1, [F(1, 7)], [F(-1, 7)], F(1, 100))
    assert bounded_pass(3, 1, [F(9, 10)] * 3, [], F(1, 100), boxes=16)
    with pytest.raises(ValueError, match="bounded"):
        bounded_pass(1, 0, [F(8, 7)], [], F(1, 10))


@pytest.mark.parametrize(
    "rule", ["old", "scale", "wide", "ons-half", "ons-small", "laplace"]
)
def test_comparison_rules_on_all_small_null_urns(rule):
    """Enumerate terminations over each fixed null, including every budget prefix."""
    binary = rule == "laplace"
    width = 1 if binary else 2
    alphabet = (F(0), F(1)) if binary else (F(0), F(5, 4), F(2))
    cap = 3 * width
    levels = (F(1, 20), F(1, 5), F(1, 2))
    largest = dict.fromkeys(levels, F(0))
    for rows in combinations_with_replacement(alphabet, 6):
        if sum(rows) > cap:
            continue
        words = set(permutations(rows))
        for alpha in levels:
            hits = sum(
                first_decision(
                    (width,) * 6,
                    cap,
                    ((v, width) for v in word),
                    rule,
                    alpha=alpha,
                    binary_lr=laplace(6, 3) if binary else None,
                )[0]
                for word in words
            )
            largest[alpha] = max(largest[alpha], F(hits, len(words)))
    assert all(size <= level for level, size in largest.items())


@pytest.mark.parametrize("adaptive", [False, True])
def test_historical_boxes_under_adaptive_sampling(adaptive):
    """Average both strata's independent random orders under a response-driven order."""
    alpha = F(2, 5)
    for a, b in product(
        combinations_with_replacement((F(-1), F(0), F(1)), 2), repeat=2
    ):
        if sum(a) + sum(b) > 0:
            continue
        hits = 0
        for single, pair in product(permutations(a), permutations(b)):
            next_pair = single[0] > 0
            looks = [
                (single[:1], ()),
                (single[:1], pair[:1]) if next_pair else (single, ()),
                (single, pair[:1]),
            ]
            hits += any(
                bounded_pass(2, 2, u, v, alpha, adaptive=adaptive) for u, v in looks
            )
        assert F(hits, 4) <= alpha
