"""Check pooled rational bets against full randomization and simple-null likelihoods."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod

import pytest

from knowwhen.bounded import BoundedAudit


@pytest.mark.parametrize("method", ["kelly", "ons", "mixture"])
def test_anytime_size_on_every_rational_null(method):
    """Enumerate the distinct gain words, equiprobable for each fixed histogram."""
    levels = (F(1, 20), F(1, 5), F(1, 2))
    largest = dict.fromkeys(levels, F(0))
    for population in combinations_with_replacement((F(-1), F(1, 4), F(1)), 6):
        if sum(population) > 0:
            continue
        words = set(permutations(population))
        for alpha in levels:
            errors = 0
            for word in words:
                audit = BoundedAudit(len(word), alpha, method=method)
                errors += any(audit.observe(value) for value in word)
            largest[alpha] = max(largest[alpha], F(errors, len(words)))
    assert tuple(largest.values()) == (
        0,
        F(1, 20),
        F(4, 15) if method == "ons" else F(13, 60),
    )


def test_mixture_on_binary_paths_at_the_exact_threshold():
    """Reconstruct ordered likelihood ratios from their two outcome probabilities."""
    size = 12
    successes = 5
    for word in product((0, 1), repeat=4):
        wealths = []
        for j in range(1, 5):
            total = 0
            ratios = []
            for k, value in enumerate(word):
                p = F(successes - total, size - k)
                q = p + F(j, 4) * (1 - p)
                ratios.append(q / p if value else (1 - q) / (1 - p))
                total += value
            wealths.append(prod(ratios, start=F(1)))
        capital = sum(wealths, F()) / 4
        if capital <= 1:
            continue
        for level, expected in ((F(1) / capital, True), (F(1) / (capital + 1), False)):
            audit = BoundedAudit(size, level, lower=F(0), upper=F(1), null_total=F(5))
            decisions = [audit.observe(value) for value in word]
            assert decisions[-1] == expected


def test_support_and_class_domain_are_decided_exactly():
    """An attainable tie is retained; a strictly positive lower total certifies."""
    audit = BoundedAudit(3, F(1, 10**100), lower=F(0), upper=F(2), null_total=F(1))
    assert not audit.observe(F(1))
    assert not audit.observe(0)
    assert audit.observe(F(1, 1000))
    with pytest.raises(ValueError, match="exhausted"):
        audit.observe(0)
    tie = BoundedAudit(2, F(1, 20), lower=F(0), upper=F(2), null_total=F(1))
    with pytest.raises(ValueError, match="rational"):
        tie.observe(0.5)  # ty: ignore[invalid-argument-type]
    with pytest.raises(ValueError, match="interval"):
        tie.observe(3)
    assert not tie.observe(0)
    assert not tie.observe(1)


def test_binary_null_and_alternative_at_five_percent():
    """Quantify nonuniform power and the size used by each law at eight looks."""
    for k, expected in (
        (5, (F(1, 252), F(1, 42), F(1, 252))),
        (7, (F(13, 24), F(17, 30), F(13, 24))),
    ):
        rates = []
        for method in ("mixture", "kelly", "ons"):
            hits = 0
            for positive in combinations(range(10), k):
                audit = BoundedAudit(
                    10, F(1, 20), lower=F(0), upper=F(1), null_total=F(5), method=method
                )
                hits += any(audit.observe(int(i in positive)) for i in range(8))
            rates.append(F(hits, comb(10, k)))
        assert tuple(rates) == expected
