"""Exact crossing probabilities and attainable power at a fixed horizon."""

from fractions import Fraction as F
from functools import cache, partial
from itertools import product
from math import comb

from knowwhen.certificates import stratified_pass
from knowwhen.tails import shifted_pvalue


def _power(counts, horizon, certificate):
    size = sum(counts)

    @cache
    def visit(a, b, z):
        m = a + b + z
        if certificate is None:
            passes = m == horizon and shifted_pvalue(
                a, b, population=size, sampled=m
            ) <= F(1, 20)
        else:
            gains = (1,) * a + (-1,) * b + (0,) * z
            passes = certificate(0, size, (), gains, F(1, 20))
        if passes or m == horizon:
            return F(passes), F(m)
        successors = [
            (n - k, visit(*next_state))
            for n, k, next_state in zip(
                counts,
                (a, b, z),
                ((a + 1, b, z), (a, b + 1, z), (a, b, z + 1)),
                strict=True,
            )
            if n > k
        ]
        return tuple(
            sum(F(weight, size - m) * metrics[j] for weight, metrics in successors)
            for j in range(2)
        )

    return visit(0, 0, 0)


def test_exact_power_and_expected_cost():
    """Weight every reachable sign history by its remaining urn probabilities."""
    for counts, cap, expected in (
        ((8, 8, 0), 8, (F(1, 1430), F(41, 2574), F(1, 198))),
        ((10, 6, 0), 8, (F(3, 286), F(53, 572), F(17, 286))),
        ((6, 1, 9), 10, (F(1277, 11440), F(3, 22), F(213, 572))),
    ):
        assert (
            tuple(
                _power(counts, cap, test)[0]
                for test in (
                    partial(stratified_pass, method="joint"),
                    partial(stratified_pass, method="directional"),
                    None,
                )
            )
            == expected
        )
    assert tuple(
        _power((16, 0, 0), 8, test)[1]
        for test in (
            partial(stratified_pass, method="joint"),
            partial(stratified_pass, method="directional"),
            None,
        )
    ) == (7, 5, 8)


def test_early_only_paths_make_up_the_moderate_power_gap():
    """Identify every extra rejection on the same eight purchases."""
    for word in product((-1, 1), repeat=8):
        crosses = any(
            stratified_pass(0, 16, (), word[:look], F(1, 20), method="directional")
            for look in range(1, 9)
        )
        terminal = shifted_pvalue(
            word.count(1), word.count(-1), population=16, sampled=8
        ) <= F(1, 20)
        assert terminal == (word.count(1) >= 7)
        assert crosses == (word[:5] == (1,) * 5 or terminal)


def test_frontier_with_required_early_decisions():
    """Use the remaining type-I allowance on histories with highest terminal LR."""

    def power_ceiling(k):
        def partition(positive):
            masses = [
                F(comb(positive, a) * comb(16 - positive, 8 - a), comb(16, 8))
                for a in range(9)
            ]
            early = [p * F(comb(a, k), comb(8, k)) for a, p in enumerate(masses)]
            return sum(early), [p - q for p, q in zip(masses, early, strict=True)]

        early0, remaining0 = partition(8)
        power, remaining1 = partition(10)
        level = F(1, 20) - early0
        if level < 0:
            return None
        for p, q in reversed(list(zip(remaining0, remaining1, strict=True))):
            if p:
                reject = min(F(1), level / p)
                level -= reject * p
                power += reject * q
        return power

    assert [power_ceiling(k) for k in (8, 7, 5, 4, 3)] == [
        F(699, 2912),
        F(699, 2912),
        F(7353, 32032),
        F(5757, 32032),
        None,
    ]


def test_direction_and_zero_bets_separately():
    """Independently factor the old numerator and change one predictive law."""

    def variant(keep_zero_model):
        def passed(_s, n, _singles, pairs, alpha):
            a, b, z = pairs.count(1), pairs.count(-1), pairs.count(0)
            h = a + b
            m = h + z
            if keep_zero_model:
                # Positive half for the sign, original beta(2,1) for discordance.
                q = F(sum(comb(h + 1, j) for j in range(a + 1)), 2**h * comb(m + 2, 2))
            else:
                # Original uniform sign prior with a neutral bet on discordance.
                q = F(1, h + 1)
            for t in range(h, n - z + 1):
                for k in range(a, min(t // 2, t - b) + 1):
                    ways = comb(k, a) * comb(t - k, b)
                    likelihood = (
                        F(ways * comb(n - t, z), comb(n, m))
                        if keep_zero_model
                        else F(ways, comb(t, h))
                    )
                    if likelihood > alpha * q:
                        return False
            return True

        return passed

    assert [_power((10, 6, 0), 8, variant(keep))[0] for keep in (True, False)] == [
        F(15, 572),
        F(3, 44),
    ]
