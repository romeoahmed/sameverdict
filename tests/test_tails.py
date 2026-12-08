"""Check the shifted conditional test against exhaustive finite populations."""

from fractions import Fraction
from itertools import combinations
from math import comb

import pytest

from knowwhen.tails import affordable_looks, shifted_pvalue


def test_sharp_profile_matches_all_conditional_null_compositions():
    """Enumerate labeled subset draws and all success totals, including odd ones."""
    for n in range(8):
        for m in range(n + 1):
            for h in range(m + 1):
                by_gain = {}
                for t in range(h, n - m + h + 1):
                    subsets = list(combinations(range(t), h))
                    for k in range(t + 1):
                        counts = [
                            sum(index < k for index in sample) for sample in subsets
                        ]
                        by_gain.setdefault(2 * k - t, []).append(counts)
                for d in range(-n - 1, n + 2):
                    for a in range(h + 1):
                        expected = max(
                            (
                                Fraction(sum(x >= a for x in draws), len(draws))
                                for gain, compositions in by_gain.items()
                                if gain <= d
                                for draws in compositions
                            ),
                            default=Fraction(0),
                        )
                        assert (
                            shifted_pvalue(
                                a, h - a, sampled=m, population=n, null_gain=d
                            )
                            == expected
                        )


def test_interior_shifted_maximum():
    """The largest compatible total gives a strictly anti-conservative tail."""
    assert shifted_pvalue(6, 0, sampled=6, population=10, null_gain=4) == Fraction(
        1, 28
    )
    assert Fraction(comb(7, 6), comb(10, 6)) == Fraction(1, 30)


def test_terminal_look_spends_only_affordable_units():
    """Every frozen schedule includes the last complete affordable unit."""
    assert affordable_looks(188, 112) == (8, 16, 32, 56)
    assert affordable_looks(20, 39) == (8, 16, 19)
    assert affordable_looks(2, 1) == ()
    assert affordable_looks(8, 18) == (8,)
    with pytest.raises(ValueError):
        affordable_looks(5, 2, unit_cost=0)
