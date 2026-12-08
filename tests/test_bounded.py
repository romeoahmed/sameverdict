"""Exact randomization and conditional expectations for the prospective anytime test."""

from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import comb

import pytest
from hypothesis import given
from hypothesis import strategies as st

from knowwhen.bounded import BoundedAudit


@st.composite
def urns(draw):
    """Generate a rational population with row-specific widths."""
    q = st.fractions(min_value=0, max_value=1, max_denominator=7)
    pairs = draw(st.lists(st.tuples(q, q), min_size=1, max_size=7))
    return [(w * x, w) for x, w in pairs]


@given(urns(), st.fractions(min_value=0, max_value=1, max_denominator=8), st.booleans())
def test_every_next_id_has_nonnegative_wealth_and_valid_average(rows, slack, binary):
    """Under each actual null, average all ID extensions of every visited prefix."""
    if binary:
        rows = [(F(int(2 * y > w), 3), F(int(w > 0), 3)) for y, w in rows if w]
    cap = sum(y for y, _ in rows) + slack
    audit = BoundedAudit([w for _, w in rows], cap, F(1, 7), binary=binary)
    for t, current in enumerate(rows):
        if audit.decision is not None:
            break
        extensions = []
        for pair in rows[t:]:
            child = deepcopy(audit)
            child.observe(*pair)
            extensions.append(child.capital)
        assert min(extensions) >= 0
        assert sum(extensions) <= len(extensions) * audit.capital
        audit.observe(*current)


@given(urns(), st.fractions(min_value=0, max_value=1, max_denominator=8))
def test_futility_preserves_every_profitable_paths_first_approval(rows, slack):
    """Compare an unguarded wealth calculation with the first feasible decision."""
    gain = sum(y for y, _ in rows)
    cap = gain - slack
    level = F(1, 3)
    audit = BoundedAudit([w for _, w in rows], cap, level)
    stakes = tuple(F(i, 16) for i in (1, 2, 4, 8, 12))
    wealth = [F(1)] * len(stakes)
    seen = F(0)
    for t, (y, w) in enumerate(rows):
        if audit.decision is not None:
            if audit.decision is False:
                assert gain <= cap
            break
        upper = max(u for _, u in rows[t:])
        b = min(upper, (cap - seen) / (len(rows) - t))
        if b:
            wealth = [
                a * (1 - f + f * y / b) for a, f in zip(wealth, stakes, strict=True)
            ]
        seen += y
        decision = audit.observe(y, w)
        if gain > cap:
            assert decision is not False
            assert (decision is True) == (
                seen > cap or sum(wealth) * level >= len(wealth)
            )


def test_futility_can_only_remove_false_approvals():
    """A raw continuation can cross on a true null after support locks the decision."""
    audit = BoundedAudit([1, 1] + [0] * 149, F(1), F(1, 20))
    assert audit.observe(0, 1) is False
    stakes = tuple(F(i, 16) for i in (1, 2, 4, 8, 12))
    unguarded = sum((1 - f) * (1 + 149 * f) for f in stakes) / len(stakes)
    assert unguarded > 20


def test_binary_wealth_equals_mixture_over_every_alternative_count():
    """Compare the fast order-statistic sum with the defining urn likelihoods."""
    n, k = 9, 4
    w = F(2, 3)
    for hits in range(n + 1):
        for misses in range(n + 1 - hits):
            audit = BoundedAudit([w] * n, k * w, F(1, 10**6), binary=True)
            for v in [w] * hits + [0] * misses:
                if audit.decision is not None:
                    break
                audit.observe(v, w)
            else:
                boundary = comb(k, hits) * comb(n - k, misses)
                expected = (
                    F(0)
                    if not boundary
                    else F(
                        sum(
                            comb(j, hits) * comb(n - j, misses)
                            for j in range(k + 1, n + 1)
                        ),
                        (n - k) * boundary,
                    )
                )
                assert audit.capital == expected


def test_all_rational_null_histograms_through_census():
    """Enumerate all equiprobable gain words for every null histogram of size six."""
    levels = (F(1, 20), F(1, 5), F(1, 2))
    largest = dict.fromkeys(levels, F(0))
    for rows in combinations_with_replacement((F(0), F(5, 4), F(2)), 6):
        if sum(rows) > 6:
            continue
        words = set(permutations(rows))
        for alpha in levels:
            hits = 0
            for word in words:
                audit = BoundedAudit([2] * len(rows), F(6), alpha)
                for value in word:
                    decision = audit.observe(value, 2)
                    if decision is not None:
                        hits += decision
                        break
            largest[alpha] = max(largest[alpha], F(hits, len(words)))
    assert tuple(largest.values()) == (0, 0, F(1, 5))


def test_binary_exact_rates_on_every_order():
    """Integrate each finite-urn path through eight purchases at level 1/20."""
    for k in range(11):
        hits = 0
        for plus in combinations(range(10), k):
            audit = BoundedAudit([1] * 10, F(5), F(1, 20), binary=True)
            for i in range(8):
                d = audit.observe(int(i in plus), 1)
                if d is not None:
                    hits += d
                    break
        rate = F(hits, comb(10, k))
        if k <= 5:
            assert rate <= F(1, 20)
        if k in (5, 7):
            assert rate == {5: F(1, 252), 7: F(13, 24)}[k]


def test_frozen_support_checks_width_domain_and_final_purchase():
    """An observed width retires exactly once and all arithmetic stays rational."""
    with pytest.raises(ValueError, match="positive width"):
        BoundedAudit([0, 1], F(0), F(1, 20), binary=True)
    audit = BoundedAudit([F(1, 2), 1], F(1, 2), F(1, 20))
    with pytest.raises(ValueError, match="rational"):
        audit.observe(0.5, 1)  # ty: ignore[invalid-argument-type]
    assert audit.observe(0, F(1, 2)) is None
    with pytest.raises(ValueError, match="remaining support"):
        audit.observe(0, F(1, 2))
    assert audit.observe(1, 1) is True
    with pytest.raises(ValueError, match="stopped"):
        audit.observe(0, 1)
