"""Time one frozen heterogeneous endpoint across 512 synthetic purchase ranks."""

from fractions import Fraction as F
from math import factorial
from random import Random
from time import perf_counter

from knowwhen.endpoint import bounded_pvalue
from knowwhen.sampling import permutation


def main() -> None:
    """Include rank decoding and cold curve construction in each reported time."""
    widths = (F(4, 3),) * 104 + (F(1),) * 168 + (F(1, 3),) * 240
    values = [w if i % 5 else w / 2 for i, w in enumerate(widths)]
    cap, budget = F(1963, 6), 128
    n = len(widths)
    rng = Random(31027)
    ranks = [rng.randrange(factorial(n)) for _ in range(512)]
    for name, bounds in (("row widths", widths), ("common width", (max(widths),) * n)):
        start = perf_counter()
        approvals = 0
        for rank in ranks:
            sample = [values[i] for i in permutation(n, rank)[:budget]]
            approvals += bounded_pvalue(bounds, sample, null_total=cap) <= F(1, 20)
        elapsed = perf_counter() - start
        print(f"{name}: {approvals}/{len(ranks)} approvals in {elapsed:.3f} s")


if __name__ == "__main__":
    main()
