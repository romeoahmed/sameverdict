"""Enumerate label-budget power under alternative frozen exchange matchings."""

from collections import Counter
from collections.abc import Callable, Sequence
from fractions import Fraction
from itertools import combinations, product
from math import comb, floor, perm, prod

from knowwhen.bounded import BoundedAudit
from knowwhen.certificates import pooled_pass
from knowwhen.endpoint import bounded_pvalue, stratified_pvalue
from knowwhen.tails import shifted_pvalue

LEVEL = Fraction(1, 20)


type Sample = tuple[int, ...]


def order_power(
    population: Sample, horizon: int, approves: Callable[[Sample], bool]
) -> Fraction:
    """Count ordered draws of distinct IDs, grouping equal-gain prefixes."""
    counts = Counter(population)

    def branches(path: Sample) -> int:
        if len(path) == horizon:
            return int(approves(path))
        rejects = 0
        for value, left in counts.items():
            if left:
                counts[value] -= 1
                rejects += left * branches((*path, value))
                counts[value] += 1
        return rejects

    return Fraction(branches(()), perm(len(population), horizon))


def subset_power(
    populations: Sequence[Sample],
    draws: Sequence[int],
    passes: Callable[[tuple[Sample, ...]], bool],
) -> Fraction:
    """Weight each fixed independent stratum sample by its subset multiplicity."""
    groups = [
        Counter(tuple(sorted(sample)) for sample in combinations(population, m))
        for population, m in zip(populations, draws, strict=True)
    ]
    rejects = sum(
        prod(n for _, n in draw)
        for draw in product(*(group.items() for group in groups))
        if passes(tuple(sample for sample, _ in draw))
    )
    denominator = prod(comb(len(p), m) for p, m in zip(populations, draws, strict=True))
    return Fraction(rejects, denominator)


def matching_comparison(r: int, outgoing: int, incoming: int) -> None:
    """Hold both error margins fixed and vary only the number wrong on both ends."""
    budget = 2 * r - 2
    for both in range(max(0, outgoing + incoming - r), min(outgoing, incoming) + 1):
        positives, negatives = outgoing - both, incoming - both
        gains = (
            (1,) * positives + (-1,) * negatives + (0,) * (r - positives - negatives)
        )

        def endpoint(rows):
            (row,) = rows
            return (
                shifted_pvalue(
                    row.count(1), row.count(-1), sampled=len(row), population=r
                )
                <= LEVEL
            )

        def directional(path):
            return any(
                pooled_pass(0, r, (), path[:m], LEVEL) for m in range(1, len(path) + 1)
            )

        covariance = (both - Fraction(outgoing * incoming, r)) / (r - 1)
        print(
            "paired",
            r,
            both,
            covariance,
            subset_power((gains,), (budget // 2,), endpoint),
            order_power(gains, budget // 2, directional),
        )

    # Shifting the common center by 1/2 makes both sides zero/one with null total r.
    groups = (
        (1,) * outgoing + (0,) * (r - outgoing),
        (1,) * (r - incoming) + (0,) * incoming,
    )
    pooled = groups[0] + groups[1]

    def terminal(rows):
        return (
            bounded_pvalue((1,) * (2 * r), rows[0], null_total=r, binary=True) <= LEVEL
        )

    def laplace(path: Sample) -> bool:
        audit = BoundedAudit((1,) * (2 * r), Fraction(r), LEVEL, binary=True)
        for value in path:
            decision = audit.observe(value, 1)
            if decision is not None:
                return decision
        return False

    print(
        "unpaired pooled",
        r,
        subset_power((pooled,), (budget,), terminal),
        order_power(pooled, budget, laplace),
    )
    for m in (r - 2, r - 1, r):
        counts = (m, budget - m)
        power = subset_power(
            groups,
            counts,
            lambda rows: (
                stratified_pvalue((r, r), ((0, 1), (0, 1)), rows, null_total=r) <= LEVEL
            ),
        )
        print("unpaired fixed", r, counts, power)


def unequal_coverage() -> None:
    """Compare three-stratum Chow designs with five outgoing and two incoming IDs."""
    groups = ((2, 2, 0), (1, 1, 1, 0, 0), (1, 0))
    sizes = tuple(map(len, groups))
    supports = ((0, 1, 2), (0, 1), (0, 1))
    reject_cost = Fraction(1, 4)
    cap = sizes[0] + reject_cost * sizes[1] + (1 - reject_cost) * sizes[2]
    pooled = sum(groups, ())
    for draws in ((2, 3, 2), (3, 3, 1), (2, 4, 2), (3, 4, 1)):
        fixed = subset_power(
            groups,
            draws,
            lambda rows: (
                stratified_pvalue(sizes, supports, rows, null_total=cap) <= LEVEL
            ),
        )
        conservative = subset_power(
            (pooled,),
            (sum(draws),),
            lambda rows: (
                bounded_pvalue(
                    (2,) * sizes[0] + (1,) * (sizes[1] + sizes[2]),
                    rows[0],
                    null_total=floor(cap),
                )
                <= LEVEL
            ),
        )
        print("Chow endpoint", draws, fixed, conservative)


if __name__ == "__main__":
    for case in ((8, 4, 2), (6, 3, 2)):
        matching_comparison(*case)
    unequal_coverage()
