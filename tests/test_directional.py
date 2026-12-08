"""Exact composite-null reference checks, including equality at the boundary."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb

import pytest

from knowwhen.certificates import directional_pass, joint_pass
from knowwhen.reference import reference_pass


def _ordered_e(s, r, first, second, binary) -> F | None:
    def likelihoods(n, obs, two):
        for urn in combinations_with_replacement((-1, 1) if two else (-1, 0, 1), n):
            left = list(urn)
            p = F(1)
            for x in obs:
                if x not in left:
                    break
                if x:
                    p *= F(left.count(x), len(left) - left.count(0))
                left.remove(x)
            else:
                yield sum(urn), p

    def predictor(obs):
        # Integrate the ordered-path polynomial term by term on [1/2, 1].
        a, b = obs.count(1), obs.count(-1)
        return sum(
            (-1) ** j * comb(b, j) * (2 - F(1, 2 ** (a + j))) / (a + j + 1)
            for j in range(b + 1)
        )

    maximum = max(
        (
            p * q
            for (g, p), (h, q) in product(
                likelihoods(s, first, binary), likelihoods(r, second, False)
            )
            if g + h <= 0
        ),
        default=0,
    )
    return predictor(first) * predictor(second) / maximum if maximum else None


@pytest.mark.parametrize("binary", [False, True])
def test_conditional_sign_process_against_all_urns(binary):
    """Compare ordered-path bets, optimized production and two replay algorithms."""
    for s, r in product(range(4), repeat=2):
        for m, n in product(range(s + 1), range(r + 1)):
            for x, y in product(
                combinations_with_replacement((-1, 1) if binary else (-1, 0, 1), m),
                combinations_with_replacement((-1, 0, 1), n),
            ):
                e = _ordered_e(s, r, x, y, binary)
                levels = [F(1, 2)]
                if e is not None and e > 1:
                    levels += [1 / e, 1 / (e + F(1, 111))]
                for level in levels:
                    decision = directional_pass(s, r, x, y, level, binary=binary)
                    assert decision == (e is None or level * e >= 1)
                    for full in (False, True):
                        assert (
                            reference_pass(
                                s,
                                r,
                                x,
                                y,
                                level,
                                binary=binary,
                                directional=True,
                                exhaustive=full,
                            )
                            == decision
                        )
                assert reference_pass(s, r, x, y, F(1, 2), binary=binary) == joint_pass(
                    s, r, x, y, F(1, 2), binary=binary
                )
