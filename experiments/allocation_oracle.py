"""Exact finite-budget power for a specified alternative and a frozen certificate."""

from fractions import Fraction
from functools import cache

from knowwhen.allocation import COSTS, Allocation, select
from knowwhen.certificates import stratified_pass

SIGNS = (-1, 0, 1)


def power(
    population: tuple[tuple[int, ...], tuple[int, ...]], budget: int, rule: str
) -> Fraction:
    """Integrate all histories; the oracle chooses the most powerful next stratum."""
    sizes = sum(population[0]), sum(population[1])

    @cache
    def value(counts: tuple[tuple[int, ...], ...]) -> Fraction:
        observed = tuple(
            [z for z, n in zip(SIGNS, hist, strict=True) for _ in range(n)]
            for hist in counts
        )
        if stratified_pass(
            sizes[0],
            sizes[1],
            observed[0],
            observed[1],
            Fraction(1, 20),
            method="directional",
        ):
            return Fraction(1)
        m = tuple(map(sum, counts))
        balance = budget - m[0] - 2 * m[1]
        affordable = [h for h in (0, 1) if balance >= COSTS[h] and m[h] < sizes[h]]
        if not affordable:
            return Fraction(0)
        choices = (
            affordable
            if rule == "oracle"
            else [
                select(Allocation(rule), sizes, (observed[0], observed[1]), affordable)
            ]
        )
        continuation = []
        for h in choices:
            expected = Fraction()
            for j, total in enumerate(population[h]):
                left = total - counts[h][j]
                if left:
                    updated = [*counts]
                    updated[h] = tuple(v + (k == j) for k, v in enumerate(counts[h]))
                    expected += left * value(tuple(updated))
            continuation.append(expected / (sizes[h] - m[h]))
        return max(continuation)

    return value(((0, 0, 0), (0, 0, 0)))


if __name__ == "__main__":
    for population in (
        ((1, 0, 7), (3, 0, 5)),
        ((3, 0, 5), (1, 0, 7)),
        ((0, 2, 6), (1, 6, 1)),
        ((1, 6, 1), (0, 2, 6)),
    ):
        for budget in (10, 14):
            print(
                population,
                budget,
                *(
                    power(population, budget, rule)
                    for rule in (
                        "single",
                        "proportional",
                        "variance",
                        "information",
                        "oracle",
                    )
                ),
            )
