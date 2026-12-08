"""Reproduce bounded-loss audit comparisons on synthetic finite populations."""

import argparse
from collections import Counter
from collections.abc import Sequence
from fractions import Fraction
from itertools import product
from math import ceil, factorial, floor
from random import Random
from time import perf_counter

from knowwhen.bounded import BoundedAudit
from knowwhen.endpoint import bounded_pvalue
from knowwhen.sampling import permutation

type Row = tuple[Fraction, Fraction]

OLD = (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1))
SCALE = (
    Fraction(1, 16),
    Fraction(1, 8),
    Fraction(1, 4),
    Fraction(1, 2),
    Fraction(3, 4),
)
WIDE = (Fraction(1, 64), Fraction(1, 32), *SCALE, Fraction(7, 8))
GRIDS = {"old": OLD, "scale": SCALE, "wide": WIDE}
LEVEL = Fraction(1, 20)
BUDGETS = (12, 32, 64, 128)
RANKS = 256


def first_decision(
    widths: Sequence[Fraction],
    cap: Fraction,
    path: Sequence[Row],
    rule: str,
    *,
    futility: bool = True,
) -> tuple[bool, int]:
    """Use the core audit for the primary arms and replay the study controls."""
    room = sum(widths, Fraction())
    if not 0 <= cap < room:
        return cap < 0, 0
    if rule == "laplace" or (rule == "scale" and futility):
        audit = BoundedAudit(widths, cap, LEVEL, binary=rule == "laplace")
        for cost, (value, width) in enumerate(path, 1):
            decision = audit.observe(value, width)
            if decision is not None:
                return decision, cost
        return False, len(path)

    n = len(widths)
    counts = Counter(widths)
    total = Fraction(0)
    stakes = GRIDS.get(rule, ())
    accounts = [Fraction(1)] * (len(stakes) or 1)
    stake = Fraction(1, 2) if rule == "ons-half" else Fraction(1, 16)
    curvature = Fraction(1)
    for t, (value, width) in enumerate(path, 1):
        upper = max(counts)
        bound = min(upper, (cap - total) / Fraction(n - t + 1))
        total += value
        room -= width
        counts[width] -= 1
        if not counts[width]:
            del counts[width]
        if total > cap or (futility and total + room <= cap):
            return total > cap, t
        if bound == 0:
            continue
        x = value / bound - 1
        if stakes:
            for j, f in enumerate(stakes):
                accounts[j] *= 1 + f * x
        elif rule in ("ons-half", "ons-small"):
            factor = 1 + stake * x
            accounts[0] *= factor
            gradient = x / factor
            curvature += Fraction(ceil(256 * gradient**2), 256)
            stake = min(
                Fraction(3, 4),
                max(
                    Fraction(0),
                    Fraction(floor(256 * (stake + gradient / curvature)), 256),
                ),
            )
        else:
            raise ValueError(f"Unknown comparison {rule!r}.")
        wealth = sum(accounts) / len(accounts)
        if wealth * LEVEL >= 1:
            return True, t
    return False, len(path)


def population(support: str, signal: str) -> list[Row]:
    """Construct 240 rows at three positive mean shifts above the midpoint null."""
    level = ("weak", "middle", "strong").index(signal)
    if support == "binary":
        hits = (130, 144, 192)[level]
        return [(Fraction(i < hits), Fraction(1)) for i in range(240)]
    hits = (35, 40, 56)[level]
    return [
        (w if i < hits else w / 2 if i < hits + 16 else Fraction(0), w)
        for w in (Fraction(1, 3), Fraction(2, 3), Fraction(1))
        for i in range(80)
    ]


def study(support: str, signal: str) -> None:
    """Report matched approvals and paid labels at every horizon from one trace."""
    rows = population(support, signal)
    widths = [w for _, w in rows]
    cap = sum(widths, Fraction()) / 2
    methods = [*GRIDS, "ons-half", "ons-small"]
    if support == "binary":
        methods.append("laplace")
    rng = Random(918313)
    outcomes = Counter()
    costs = Counter()
    for _ in range(RANKS):
        path = rng.sample(rows, max(BUDGETS))
        for name in methods:
            approve, cost = first_decision(widths, cap, path, name)
            for budget in BUDGETS:
                outcomes[name, budget] += approve and cost <= budget
                costs[name, budget] += min(cost, budget)
    for budget in BUDGETS:
        print(
            support,
            signal,
            budget,
            *(
                f"{name}={outcomes[name, budget]}/{costs[name, budget] / RANKS:.2f}"
                for name in methods
            ),
            flush=True,
        )


def futility_study() -> None:
    """Pair the same broad-state null paths with and without the exact futility stop."""
    for hits in (36, 7):
        rows = [
            (w * (i < hits), w)
            for w in (Fraction(1), Fraction(1, 3))
            for i in range(72)
        ]
        widths = [w for _, w in rows]
        totals = Counter()
        rng = Random(918313)
        for _ in range(RANKS):
            path = rng.sample(rows, 128)
            for stop in (False, True):
                approve, cost = first_decision(
                    widths, Fraction(48), path, "scale", futility=stop
                )
                totals[stop, "hits"] += approve
                totals[stop, "cost"] += cost
        print(
            "futility",
            hits,
            *(
                f"{label}={totals[stop, 'hits']}/{totals[stop, 'cost'] / RANKS:.2f}"
                for stop, label in ((False, "continue"), (True, "stop"))
            ),
        )


def bets() -> None:
    """Compare stake rules at four budgets and measure the cost of futility."""
    for support, signal in product(
        ("binary", "asymmetric"), ("weak", "middle", "strong")
    ):
        study(support, signal)
    futility_study()


def endpoint() -> None:
    """Include rank decoding and cold curve construction in each reported time."""
    widths = (Fraction(4, 3),) * 104 + (Fraction(1),) * 168 + (Fraction(1, 3),) * 240
    values = [w if i % 5 else w / 2 for i, w in enumerate(widths)]
    cap, budget = Fraction(1963, 6), 128
    n = len(widths)
    rng = Random(31027)
    limit = factorial(n)
    ranks = [rng.randrange(limit) for _ in range(512)]
    for name, bounds in (("row widths", widths), ("common width", (max(widths),) * n)):
        start = perf_counter()
        approvals = 0
        for rank in ranks:
            sample = [values[i] for i in permutation(n, rank)[:budget]]
            approvals += bounded_pvalue(bounds, sample, null_total=cap) <= LEVEL
        elapsed = perf_counter() - start
        print(f"{name}: {approvals}/{len(ranks)} approvals in {elapsed:.3f} s")


def main() -> None:
    """Run one synthetic comparison from the repository root."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=("bets", "endpoint"))
    if parser.parse_args().study == "bets":
        bets()
    else:
        endpoint()


if __name__ == "__main__":
    main()
