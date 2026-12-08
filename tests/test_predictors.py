"""Ordered-path oracles for pooled signs and stratified mixtures."""

from fractions import Fraction as F
from functools import partial
from itertools import combinations_with_replacement, permutations, product
from math import comb

import pytest

from knowwhen.certificates import pooled_pass, stratified_pass


def _prior(a: int, b: int) -> F:
    # Integrate p^a(1-p)^b on the positive half by polynomial expansion.
    return sum(
        (
            (-1 if j % 2 else 1) * comb(b, j) * (2 - F(1, 2 ** (a + j))) / (a + j + 1)
            for j in range(b + 1)
        ),
        F(0),
    )


def _capitals(
    population: tuple[int, ...], observed: tuple[int, ...], binary: bool
) -> tuple[F, F, F] | None:
    left = list(population)
    sign_null = full_null = dirichlet = F(1)
    for i, value in enumerate(observed):
        if value not in left:
            return None
        dirichlet *= F(1 + observed[:i].count(value), (2 if binary else 3) + i)
        matches = left.count(value)
        full_null *= F(matches, len(left))
        if value:
            sign_null *= F(matches, len(left) - left.count(0))
        left.remove(value)
    a, b = observed.count(1), observed.count(-1)
    half = _prior(a, b)
    uniform = F(1, (a + b + 1) * comb(a + b, a))
    guarded = (3 * half + uniform) / 4
    indicator = 1 if binary else F(1, (len(observed) + 1) * comb(len(observed), a + b))
    return half / sign_null, guarded * indicator / full_null, dirichlet / full_null


@pytest.mark.parametrize("binary", [False, True])
def test_infimal_capitals_and_mixture_at_attainable_thresholds(binary):
    """Exhaust every compatible labeled urn and price-supported pooled margin."""
    for s, r in product(range(4), repeat=2):
        signs = (-1, 1) if binary else (-1, 0, 1)
        values = (-1, 0, 1)
        nulls = [
            (u, v)
            for u, v in product(
                combinations_with_replacement(signs, s),
                combinations_with_replacement(values, r),
            )
            if sum(u) + sum(v) <= 0
        ]
        for i, j in product(range(s + 1), range(r + 1)):
            for x, y in product(
                combinations_with_replacement(signs, i),
                combinations_with_replacement(values, j),
            ):
                symmetric: list[F] = []
                neutral: list[F] = []
                rate: list[F] = []
                pooled: list[F] = []
                for u, v in nulls:
                    first = _capitals(u, x, binary)
                    second = _capitals(v, y, False)
                    if first is None or second is None:
                        continue
                    symmetric.append(first[2] * second[2])
                    neutral.append(first[0] * second[0])
                    rate.append(first[1] * second[1])
                    combined = _capitals(u + v, x + y, False)
                    assert combined is not None
                    pooled.append(combined[0])
                expected = (
                    (
                        min(symmetric),
                        min(neutral),
                        min(pooled),
                        min(rate),
                        (min(neutral) + min(rate)) / 2,
                    )
                    if rate
                    else (None,) * 5
                )
                for test, e in zip(
                    (
                        partial(stratified_pass, method="joint"),
                        partial(stratified_pass, method="directional"),
                        pooled_pass,
                        partial(stratified_pass, method="rate"),
                        partial(stratified_pass, method="robust"),
                    ),
                    expected,
                    strict=True,
                ):
                    levels = (
                        (1 / e, 1 / (e + F(1, 97)))
                        if e is not None and e > 1
                        else (F(1, 2),)
                    )
                    for level in levels:
                        assert test(s, r, x, y, level, binary=binary) == (
                            e is None or level * e >= 1
                        )


def test_pooled_binary_support_uses_observed_exchange_discordance():
    """At 5% the parity of the smallest allowed discordant total can matter."""
    alpha = F(1, 20)
    # Three binary singles and a positive exchange imply T=11, excluding T=10.
    assert pooled_pass(10, 1, (1, 1, 1), (1,), alpha, binary=True)
    assert not pooled_pass(10, 1, (1, 1, 1), (1,), alpha)


def test_anytime_under_price_dependent_stopping():
    """Enumerate optional crossings of all three kernels on opposing nulls."""
    for single_gain in (-1, 1):
        units = ((1, single_gain),) * 3 + ((2, -single_gain),) * 3
        orders = set(permutations(units))
        for budget in range(2, 10):
            for level in (F(1, 4), F(1, 2)):
                for test in (
                    pooled_pass,
                    partial(stratified_pass, method="rate"),
                    partial(stratified_pass, method="robust"),
                ):
                    crosses = 0
                    for order in orders:
                        remaining = budget
                        single, paired = [], []
                        for price, value in order:
                            if remaining < 2:
                                break
                            remaining -= price
                            (single if price == 1 else paired).append(value)
                            if test(3, 3, single, paired, level, binary=True):
                                crosses += 1
                                break
                    assert F(crosses, len(orders)) <= level
