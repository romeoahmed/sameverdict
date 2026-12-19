"""Independent enumeration of panels, populations and monotone cutoff tables."""

from fractions import Fraction
from itertools import accumulate, combinations, product

from benchmarks.power import approval, boundary, design, enlarge, power_bound
from sameverdict import Rule


def test_power_certificate_against_all_monotone_tests():
    n, m, k, gain = 6, 3, 2, 4
    alpha = Fraction(1, 5)
    draws = list(combinations(range(n), m))
    pops = [(w, n - w - l, l) for w in range(n + 1) for l in range(n - w + 1)]

    def direct(rule: Rule, w: int, z: int) -> Fraction:
        return Fraction(
            sum(
                sum(i < w for i in s)
                >= rule.cutoffs[m - sum(w <= i < w + z for i in s)]
                for s in draws
            ),
            len(draws),
        )

    best = Fraction()
    for steps in product((0, 1), repeat=m + 1):
        rule = Rule(tuple(accumulate(steps)))
        scores = {(w, z, l): direct(rule, w, z) for w, z, l in pops}
        assert all(approval(rule, h) == p for h, p in scores.items())
        size = max(p for (w, _, l), p in scores.items() if w - l <= k)
        power = min(p for (w, _, l), p in scores.items() if w - l >= gain)
        assert size == max(scores[h] for h in boundary(n, k))
        assert power == min(scores[h] for h in boundary(n, gain))
        if size <= alpha:
            best = max(best, power)

    expanded = enlarge(n, m, margin=k, alpha=alpha)
    assert max(approval(expanded, h) for h in boundary(n, k)) <= alpha
    assert min(approval(expanded, h) for h in boundary(n, gain)) == best
    assert best == power_bound(n, m, gain, k, alpha) == Fraction(1, 5)
    assert design(n, gain, best, margin=k, alpha=alpha).size > m
