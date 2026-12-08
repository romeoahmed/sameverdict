"""Terminal-only pooled spending with prices one and two."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, permutations, product

from knowwhen.tails import shifted_pvalue

_tail = cache(shifted_pvalue)


def test_nonrandomized_pooled_terminal_size_for_all_small_nulls():
    """Integrate exact type I error at every attainable rejection threshold."""
    values = (-1, 0, 1)
    for s, r in product(range(1, 4), repeat=2):
        if s + r > 5:
            continue
        for singles, pairs in product(
            combinations_with_replacement(values, s),
            combinations_with_replacement(values, r),
        ):
            if sum(singles) + sum(pairs) > 0:
                continue
            units = tuple((1, x) for x in singles) + tuple((2, x) for x in pairs)
            orders = set(permutations(units))
            for budget in range(s + 2 * r + 2):
                histogram = Counter()
                for order in orders:
                    balance = budget
                    draws = []
                    for cost, gain in order:
                        if balance < 2:
                            break
                        balance -= cost
                        draws.append(gain)
                    p = _tail(
                        draws.count(1),
                        draws.count(-1),
                        sampled=len(draws),
                        population=s + r,
                    )
                    histogram[p] += 1
                rejected = 0
                for alpha, paths in sorted(histogram.items()):
                    rejected += paths
                    assert Fraction(rejected, len(orders)) <= alpha
