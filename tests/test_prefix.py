"""Enumerate joint permutation ranks to check familywise prefix decisions."""

from fractions import Fraction
from itertools import product
from math import factorial

from knowwhen.audit import run
from knowwhen.diff import freeze
from knowwhen.ledger import Ledger
from knowwhen.prefix import certified_prefixes


def test_simultaneous_partial_prefix_control_over_a_shared_purchase_stream():
    """Count any false prefix adoption, including null prefixes of useful updates."""
    diff = freeze({0: 0, 1: 0, 2: 0, 3: 0}, {0: 1, 1: 1, 4: 0, 5: 0}, binary=True)
    order = (("S", 0), ("P", 0), ("S", 1), ("P", 1))
    lengths = (2, 3, 4)
    alpha = Fraction(1, 3)
    ranks = factorial(2) ** 2
    for truth in product(range(2), repeat=6):
        source = lambda ids, y=truth: tuple(y[i] for i in ids)
        gains = [
            truth[0] - (1 - truth[0]),
            truth[2] - truth[4],
            2 * truth[1] - 1,
            truth[3] - truth[5],
        ]
        bad = {k for k in lengths if sum(gains[:k]) <= 0}
        false_adoptions = 0
        for rank in range(ranks):
            result = run(diff, Ledger(5, source), seed=rank, alpha=alpha)
            eligible = certified_prefixes(diff, result, order, lengths, alpha=alpha)
            false_adoptions += bool(bad.intersection(eligible))
        assert Fraction(false_adoptions, ranks) <= alpha
