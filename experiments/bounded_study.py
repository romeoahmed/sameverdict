"""Compare rational stake rules on matched, synthetic single-label purchases."""

from fractions import Fraction as F
from functools import cache
from random import Random
from typing import NamedTuple

from knowwhen.bounded import Bet, BoundedAudit, bounded_pass
from knowwhen.endpoint import bounded_pvalue, stratified_pvalue

LEVEL = F(1, 20)
RANKS = 256


class Block(NamedTuple):
    """A repeated labeled outcome and its label-free loss bounds."""

    origin: str
    count: int
    gain: F
    low: F
    high: F


def population(price, *, asymmetric=False):
    """Return changed-ID blocks for two frozen binary policies."""
    if asymmetric:
        d = F(1, 3)
        # Old class 0, new class 1. False negatives cost 1, false positives d.
        return (
            Block("S", 6, F(1), -d, F(1)),
            Block("S", 2, -d, -d, F(1)),
            Block("O", 5, 1 - price, -price, 1 - price),
            Block("O", 4, -price, -price, 1 - price),
            Block("I", 2, price - d, price - d, price),
            Block("I", 4, price, price - d, price),
        )
    return (
        Block("O", 11, 1 - price, -price, 1 - price),
        Block("O", 3, -price, -price, 1 - price),
        Block("I", 2, price - 1, price - 1, price),
        Block("I", 8, price, price - 1, price),
    )


def legacy(order, size_o, size, *, pooled, adaptive):
    """Apply the archived certificate on the very same sequence of raw gains."""
    one, two = [], []
    s = 0 if pooled else size_o
    for unit in order:
        (one if unit.origin == "O" and not pooled else two).append(unit.gain)
        yield bounded_pass(s, size - s, one, two, LEVEL, adaptive=adaptive)


def study(blocks, counts, trials=RANKS):
    """Use the same uniformly shuffled IDs for every test at each repetition."""
    units = [block for block in blocks for _ in range(block.count)]
    n = len(units)
    size_o = sum(u.origin == "O" for u in units)
    upper, lower = max(u.high for u in units), min(u.low for u in units)
    cap = -sum(u.low for u in units)
    width = max(u.high - u.low for u in units)
    groups = tuple(counts)
    sizes = [sum(u.origin == h for u in units) for h in groups]
    supports = [
        tuple(sorted({v for u in units if u.origin == h for v in (u.low, u.high)}))
        for h in groups
    ]
    budget = sum(counts.values())
    binary = all(u.high - u.low == width for u in units)

    @cache
    def exact(samples):
        return stratified_pvalue(sizes, supports, samples) <= LEVEL

    rng = Random(31027)
    totals = {}
    for _ in range(trials):
        permutation = rng.sample(units, k=n)
        order = permutation[:budget]

        def record(name, outcomes):
            cost = next((m for m, yes in enumerate(outcomes, 1) if yes), 0)
            wins, spent = totals.get(name, (0, 0))
            totals[name] = wins + bool(cost), spent + (cost or budget)

        methods: tuple[Bet, ...] = ("mixture", "kelly", "ons")
        for method in methods:
            audit = BoundedAudit(
                n, LEVEL, method=method, lower=F(0), upper=width, null_total=cap
            )
            record(method, (audit.observe(u.gain - u.low) for u in order))
        raw = BoundedAudit(n, LEVEL, lower=lower, upper=upper)
        record("mixture-raw", (raw.observe(u.gain) for u in order))

        endpoint = bounded_pvalue(
            n,
            [u.gain - u.low for u in order],
            lower=F(0),
            upper=width,
            null_total=cap,
            binary=binary,
        )
        samples = tuple(
            tuple(sorted([u.gain for u in permutation if u.origin == h][: counts[h]]))
            for h in groups
        )
        for test, approved in (
            ("endpoint", endpoint <= LEVEL),
            ("stratified", exact(samples)),
        ):
            wins, labels = totals.get(test, (0, 0))
            totals[test] = wins + approved, labels + budget

        for name, pooled, adaptive in (
            ("old-pooled", True, False),
            ("old-boxes", False, False),
            ("old-adaptive", False, True),
        ):
            record(name, legacy(order, size_o, n, pooled=pooled, adaptive=adaptive))
    return totals


if __name__ == "__main__":
    for name, price, asymmetric in (
        ("exchange", F(1, 4), False),
        ("exchange", F(3, 4), False),
        ("asymmetric", F(1, 3), True),
    ):
        counts = {"S": 4, "O": 5, "I": 3} if asymmetric else {"O": 7, "I": 5}
        rows = study(population(price, asymmetric=asymmetric), counts)
        print(name, price)
        for method, (wins, labels) in rows.items():
            print(f"  {method:12} {wins:3}/{RANKS}  mean labels {labels / RANKS:.3f}")
