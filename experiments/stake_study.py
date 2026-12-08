"""Compare prospective betting laws on identical synthetic finite-population orders."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, floor
from random import Random

OLD = (F(1, 4), F(1, 2), F(3, 4), F(1))
SCALE = (F(1, 16), F(1, 8), F(1, 4), F(1, 2), F(3, 4))
WIDE = (F(1, 64), F(1, 32), *SCALE, F(7, 8))
GRIDS = {"old": OLD, "scale": SCALE, "wide": WIDE}
LEVEL = F(1, 20)
BUDGETS = (12, 32, 64, 128)
RANKS = 256


def laplace(size, cap):
    """Mix uniform alternative success counts K > cap against the boundary urn."""

    @cache
    def ratio(draws, hits):
        misses = draws - hits
        denominator = (size - cap) * comb(cap, hits) * comb(size - cap, misses)
        numerator = sum(
            comb(k, hits) * comb(size - k, misses)
            for k in range(max(hits, cap + 1), size + 1 - misses)
        )
        return F(numerator, denominator)

    return ratio


def first_decision(
    widths, cap, path, rule, *, alpha=LEVEL, binary_lr=None, futility=True
):
    """Return the first decision and cost; the entire stream has one frozen law."""
    n = len(widths)
    counts = Counter(widths)
    room, total = sum(widths), F(0)
    stakes = GRIDS.get(rule, ())
    accounts = [F(1)] * (len(stakes) or 1)
    stake = F(1, 2) if rule == "ons-half" else F(1, 16)
    curvature = F(1)
    t = 0
    if not 0 <= cap < room:
        return cap < 0, 0
    for t, (value, width) in enumerate(path, 1):
        upper = max(counts)
        bound = min(upper, (cap - total) / F(n - t + 1))
        past = total
        total += value
        room -= width
        counts[width] -= 1
        if not counts[width]:
            del counts[width]
        if total > cap or (futility and total + room <= cap):
            return total > cap, t
        if rule == "laplace":
            if binary_lr is None:
                raise ValueError("Laplace requires a binary null count.")
            wealth = binary_lr(t, int(total))
        elif bound == 0:
            continue
        else:
            x = value / bound - 1
            if stakes:
                for j, f in enumerate(stakes):
                    accounts[j] *= 1 + f * x
            elif rule == "kelly":
                mean = (past + cap / F(n) + upper) / (t + 1)
                stake = max(0, min(1, (mean - bound) / (upper - bound)))
                accounts[0] *= 1 + stake * x
            elif rule in ("ons-half", "ons-small"):
                factor = 1 + stake * x
                accounts[0] *= factor
                gradient = x / factor
                curvature += F(ceil(256 * gradient**2), 256)
                stake = min(
                    F(3, 4),
                    max(F(0), F(floor(256 * (stake + gradient / curvature)), 256)),
                )
            else:
                raise ValueError(f"Unknown comparison {rule!r}.")
            wealth = sum(accounts) / len(accounts)
        if wealth * alpha >= 1:
            return True, t
    return False, t


def population(support, signal):
    """Construct 240 rows at three positive mean shifts above the midpoint null."""
    level = ("weak", "middle", "strong").index(signal)
    if support == "binary":
        hits = (130, 144, 192)[level]
        return [(F(i < hits), F(1)) for i in range(240)]
    hits = (35, 40, 56)[level]
    return [
        (w if i < hits else w / 2 if i < hits + 16 else F(0), w)
        for w in (F(1, 3), F(2, 3), F(1))
        for i in range(80)
    ]


def study(support, signal):
    """Report matched approvals and paid labels at every horizon from one trace."""
    rows = population(support, signal)
    widths = [w for _, w in rows]
    cap = sum(widths) / 2
    binary_lr = laplace(len(rows), int(cap)) if support == "binary" else None
    methods = [*GRIDS, "ons-half", "ons-small"]
    if binary_lr:
        methods.append("laplace")
    rng = Random(918313)
    outcomes = Counter()
    costs = Counter()
    for _ in range(RANKS):
        path = rng.sample(rows, max(BUDGETS))
        for name in methods:
            approve, cost = first_decision(widths, cap, path, name, binary_lr=binary_lr)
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


def futility_study():
    """Pair the same broad-state null paths with and without the exact futility stop."""
    for hits in (36, 7):
        rows = [(w * (i < hits), w) for w in (F(1), F(1, 3)) for i in range(72)]
        widths = [w for _, w in rows]
        totals = Counter()
        rng = Random(918313)
        for _ in range(RANKS):
            path = rng.sample(rows, 128)
            for stop in (False, True):
                approve, cost = first_decision(
                    widths, F(48), path, "scale", futility=stop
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


if __name__ == "__main__":
    for support, signal in product(
        ("binary", "asymmetric"), ("weak", "middle", "strong")
    ):
        study(support, signal)
    futility_study()
