"""Check finite-horizon power against independent permutation integration."""

from fractions import Fraction
from itertools import permutations, product

from knowwhen.certificates import stratified_pass

from .allocation_oracle import power


def test_equal_fraction_rule_integrates_every_order():
    """Four of each stratum, with one loss in the more expensive stratum."""
    signs = ((1, 1, 1, 1), (-1, 1, 1, 1))
    orders = list(product(*(set(permutations(group)) for group in signs)))
    for budget in (7, 10):
        wins = 0
        for left, right in orders:
            # At equal size the deterministic proportional rule alternates S,P,
            # using a last unpaired single when only one label is left.
            i = j = spent = 0
            while spent < budget:
                if i < 4 and (i <= j or budget - spent == 1):
                    i += 1
                    spent += 1
                elif j < 4 and budget - spent >= 2:
                    j += 1
                    spent += 2
                else:
                    break
                if stratified_pass(
                    4, 4, left[:i], right[:j], Fraction(1, 20), method="directional"
                ):
                    wins += 1
                    break
        law = ((0, 0, 4), (1, 0, 3))
        assert power(law, budget, "proportional") == Fraction(wins, len(orders))
        assert Fraction(wins, len(orders)) <= power(law, budget, "oracle")
