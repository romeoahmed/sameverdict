"""Small oracles using the full null and every completion of each prefix."""

from collections import defaultdict
from fractions import Fraction
from itertools import accumulate, combinations, pairwise, product

import pytest

from sameverdict import Rule, Schedule


def null_tails(outside: int, h: int, margin: int) -> list[Fraction]:
    tails = [Fraction()] * (h + 1)
    for total in range(h, h + outside + 1):
        draws = list(combinations(range(total), h))
        for wins in range(min(total, (total + margin) // 2) + 1):
            counts = [sum(i < wins for i in draw) for draw in draws]
            for a, p in enumerate(tails):
                tail = Fraction(sum(x >= a for x in counts), len(draws))
                tails[a] = max(p, tail)
    return tails


@pytest.mark.parametrize("margin", [0, 1, 4])
def test_cutoffs_match_every_null_urn_including_equality(margin: int):
    for outside in range(10):
        m = 9 - outside
        tails = [null_tails(outside, h, margin) for h in range(m + 1)]
        levels = {p for row in tails for p in row if 0 < p < 1}
        for alpha in levels | {Fraction(1, 20), Fraction(2, 3)}:
            rule = Rule.sign_test(m + outside, m, alpha, margin=margin)
            assert rule.cutoffs == tuple(sum(p > alpha for p in row) for row in tails)


def test_lead_matches_signed_votes():
    for required in range(-4, 6):
        rule = Rule.lead(4, required)
        for votes in product((-1, 0, 1), repeat=4):
            assert (votes.count(1) >= rule.cutoffs[4 - votes.count(0)]) == (
                sum(votes) >= required
            )


def test_worst_null_can_be_an_interior_urn():
    # Seven wins in eight draws. The largest null urn gives 108/2185 < 5%,
    # but a compatible urn with 8 wins and 4 losses gives 1/15.
    assert Rule.sign_test(26, 8, margin=4).cutoffs[8] == 8
    assert Rule.sign_test(26, 8, Fraction(1, 15), margin=4).cutoffs[8] == 7


def test_first_decision_and_largest_legal_dispatch():
    prices = (1, 4, 2, 1, 3)
    m = len(prices)
    for rule in (Rule.threshold(m, 2), Rule.sign_test(8, m, Fraction(1, 5))):
        verdicts = defaultdict(set)
        for word in product((-1, 0, 1), repeat=m):
            approved = word.count(1) >= rule.cutoffs[m - word.count(0)]
            for t in range(m + 1):
                verdicts[word[:t]].add(approved)

        # Shortest extensions are computed from full-word agreement alone.
        earliest = {}
        for prefix in sorted(verdicts, key=len, reverse=True):
            t = len(prefix)
            a, b = rule.gaps(prefix.count(1), prefix.count(0), prefix.count(-1))
            possible = verdicts[prefix]
            assert (a <= 0) == (possible == {True})
            assert (b <= 0) == (possible == {False})
            if len(possible) == 1:
                earliest[prefix] = t
                continue
            first = min(earliest[(*prefix, x)] for x in (-1, 0, 1))
            earliest[prefix] = first
            assert t + min(a, b) == first
            for e, cap in ((0, m), (2, m), (4, 2)):
                end = max(
                    j
                    for j in range(t + 1, min(t + cap, m) + 1)
                    if sum(prices[:j]) <= sum(prices[:first]) + e
                )
                assert Schedule(prices, e, cap).end(t, min(a, b)) == end
        assert rule.minimum == earliest[()]


def test_deadline_price_against_every_checkpoint_set():
    prices = (1, 3, 1, 1, 5)
    cost = tuple(accumulate(prices, initial=0))
    m = len(prices)
    schedule = Schedule(prices)
    assert schedule.extra_for(0, rounds=0) == 0
    assert schedule.checkpoints(0) == ()
    for invalid in (-1, m + 1):
        with pytest.raises(ValueError, match="certificate"):
            schedule.extra_for(invalid, rounds=m)
        with pytest.raises(ValueError, match="certificate"):
            schedule.checkpoints(invalid)

    for capacity, minimum, rounds in product((2, m), range(1, m + 1), range(1, m + 1)):
        schedule = Schedule(prices, capacity=capacity)
        # Any shorter feasible schedule can be split into exactly this many
        # rounds. A split can only move the first decisive response earlier.
        excess = []
        for cuts in combinations(range(1, m), rounds - 1):
            ends = (*cuts, m)
            if any(j - i > capacity for i, j in pairwise((0, *ends))):
                continue
            excess.append(
                max(
                    cost[next(j for j in ends if j >= t)] - cost[t]
                    for t in range(minimum, m + 1)
                )
            )
        if excess:
            assert schedule.extra_for(minimum, rounds=rounds) == min(excess)
        else:
            with pytest.raises(ValueError, match="Capacity"):
                schedule.extra_for(minimum, rounds=rounds)
