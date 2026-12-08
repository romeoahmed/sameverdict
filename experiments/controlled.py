"""Run the frozen controlled study on synthetic finite populations."""

import argparse
import csv
from collections import defaultdict
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import accumulate
from math import factorial
from pathlib import Path
from random import Random

from knowwhen.audit import run
from knowwhen.certificates import is_stratified, pooled_pass, stratified_pass
from knowwhen.diff import Diff, freeze
from knowwhen.ledger import STRATA, Ledger
from knowwhen.prefix import Order, certified_prefixes, inspect_prefix
from knowwhen.replay import verify, verify_certified_prefixes, verify_prefix
from knowwhen.sampling import rank_hex
from knowwhen.tails import shifted_pvalue

type Composition = tuple[tuple[int, int], tuple[int, int]]
type Counts = dict[tuple[str, str, str], list[int]]
type Row = tuple[str | int, ...]

SIZE = 24
ALPHA = Fraction(1, 20)
BUDGETS = (16, 36, 55, 72)
LENGTHS = (12, 24, 48)
ORDER: Order = tuple((h, i) for i in range(SIZE) for h in STRATA)
# Each pair gives the counts of positive and negative observations.
POPULATIONS = {
    "opposing_shared": ((24, 0), (0, 24)),
    "opposing_exchange": ((0, 24), (24, 0)),
    "sparse_shared": ((8, 0), (2, 1)),
    "sparse_exchange": ((2, 1), (8, 0)),
    "strong": ((21, 2), (21, 2)),
    "moderate": ((15, 9), (15, 9)),
}
CELLS = (
    "population",
    "budget",
    "action",
    "method",
    "allocation",
    "trials",
    "adopted",
    "false_deployments",
    "labels",
    "corrections",
    "exact_null_error",
)


def fixture(composition: Composition) -> tuple[Diff, dict[int, int], list[int]]:
    """Realize signed populations with multiclass labels and two accepted-ID maps."""
    old, new, truth = {}, {}, {}
    for h, (plus, minus) in zip(("S", "P"), composition, strict=True):
        indices = sorted(
            range(SIZE),
            key=lambda i: sha256(f"controlled-v2/{h}/{i}".encode()).digest(),
        )
        for j, i in enumerate(indices):
            z = int(j < plus) - int(plus <= j < plus + minus)
            if h == "S":
                old[i], new[i] = 0, 1
                truth[i] = {-1: 0, 0: 2, 1: 1}[z]
            else:
                old[SIZE + i] = new[2 * SIZE + i] = 0
                truth[SIZE + i], truth[2 * SIZE + i] = int(z == 1), int(z == -1)
    diff = freeze(dict(sorted(old.items())), dict(sorted(new.items())))
    groups = {"S": diff.singles, "P": diff.pairs}
    prefix_gains = [0]
    for h, i in ORDER:
        u = groups[h][i]
        delta = (truth[u.old_id] != u.old_prediction) - (
            truth[u.new_id] != u.new_prediction
        )
        prefix_gains.append(prefix_gains[-1] + delta)
    policy_delta = sum(truth[i] != p for i, p in old.items()) - sum(
        truth[i] != p for i, p in new.items()
    )
    if prefix_gains[-1] != policy_delta or policy_delta != sum(
        plus - minus for plus, minus in composition
    ):
        raise ValueError("Synthetic fixture does not realize the specified contrast.")
    return diff, truth, prefix_gains


def designs(budget: int) -> list[tuple[str, str]]:
    """Cross the specified tests and allocators, retaining each unique cell once."""
    stream = "pooled" if budget < SIZE else "single"
    return list(
        dict.fromkeys(
            [
                *(
                    (method, "design")
                    for method in ("doubling", "scheduled", "terminal", "fixed")
                ),
                ("joint", stream),
                ("directional", stream),
                *(
                    ("directional", a)
                    for a in ("single", "proportional", "variance", "information")
                ),
            ]
        )
    )


def opposing_error(
    budget: int, method: str, allocation: str, shared_gain: int
) -> Fraction:
    """Integrate over pooled membership paths on either deterministic opposing null."""
    if budget != 16 or (
        allocation != "pooled"
        and method
        not in {
            "terminal",
            "scheduled",
            "doubling",
        }
    ):
        raise ValueError(
            "This recursion describes the prespecified pooled 16-label design."
        )
    stratified = is_stratified(method)

    @cache
    def visit(s: int, p: int) -> Fraction:
        zs = [shared_gain] * s
        zp = [-shared_gain] * p
        if (
            stratified and stratified_pass(SIZE, SIZE, zs, zp, ALPHA, method=method)
        ) or (method == "pooled-sign" and pooled_pass(SIZE, SIZE, zs, zp, ALPHA)):
            return Fraction(1)
        if budget - s - 2 * p < 2:
            if stratified or method == "pooled-sign":
                return Fraction(0)
            total = zs + zp
            tail = shifted_pvalue(
                total.count(1), total.count(-1), sampled=s + p, population=2 * SIZE
            )
            return Fraction(tail <= ALPHA)
        remaining = 2 * SIZE - s - p
        return ((SIZE - s) * visit(s + 1, p) + (SIZE - p) * visit(s, p + 1)) / remaining

    return visit(0, 0)


def run_budget(
    write: Callable[[Row], object],
    ranks: Sequence[int],
    diff: Diff,
    truth: dict[int, int],
    budget: int,
    prefix_gains: list[int],
) -> Counts:
    """Compare each frozen design on the same list of ranks."""

    def ledger() -> Ledger:
        return Ledger(budget, lambda ids: tuple(truth[i] for i in ids))

    stats = defaultdict(lambda: [0] * 5)

    def record(action, method, allocation, rank, length, cost):
        key = action, method, allocation
        values = stats[key]
        values[0] += 1
        values[1] += bool(length)
        values[2] += bool(length and prefix_gains[length] <= 0)
        values[3] += cost
        values[4] += prefix_gains[length]
        write((budget, *key, rank_hex(rank), length, cost, prefix_gains[length]))

    affordable = sum(
        c <= budget for c in accumulate(1 if h == "S" else 2 for h, _ in ORDER)
    )
    prefix_results = []
    for best in (False, True):
        order = ORDER if best else ORDER[:affordable]
        prefix = inspect_prefix(diff, ledger(), order, best=best)
        verify_prefix(diff, prefix, truth=truth, budget=budget, order=order, best=best)
        if prefix.gain != prefix_gains[prefix.length]:
            raise ValueError("Prefix gain differs from policy evaluation.")
        prefix_results.append(prefix)

    for rep, rank in enumerate(ranks):
        for method, allocation in designs(budget):
            design = {
                "seed": rank,
                "alpha": ALPHA,
                "method": method,
                "allocation": None if allocation == "design" else allocation,
            }
            result = run(diff, ledger(), **design)
            if rep == 0:
                verify(
                    diff,
                    result,
                    truth=truth,
                    budget=budget,
                    **design,
                )
            record(
                "whole",
                method,
                allocation,
                rank,
                len(ORDER) if result.approved else 0,
                result.cost,
            )
            if method == "directional" and allocation == "proportional":
                lengths = certified_prefixes(diff, result, ORDER, LENGTHS, alpha=ALPHA)
                if rep == 0:
                    verify_certified_prefixes(
                        diff, result, ORDER, LENGTHS, lengths, alpha=ALPHA
                    )
                record(
                    "prefix",
                    "family",
                    "proportional",
                    rank,
                    max(lengths, default=0),
                    result.cost,
                )
        for method, prefix in zip(("fixed", "best"), prefix_results, strict=True):
            record(
                "prefix",
                method,
                "ordered",
                rank,
                prefix.length,
                sum(len(event.labels) for event in prefix.events),
            )
        record("whole", "maintain", "none", rank, 0, 0)
        record("whole", "direct", "none", rank, len(ORDER), 0)
    return stats


def summarize(name: str, budget: int, stats: Counts) -> Iterator[Row]:
    """Supplement observed counts with exact null probabilities."""
    composition = POPULATIONS[name]
    gain = sum(plus - minus for plus, minus in composition)
    for (action, method, allocation), values in stats.items():
        exact = ""
        if not gain and action == "whole":
            if budget < SIZE and (
                allocation == "pooled"
                or method in {"terminal", "scheduled", "doubling"}
            ):
                size = opposing_error(
                    budget, method, allocation, 1 if composition[0][0] else -1
                )
            else:
                # Every available draw from the chosen stratum has the same
                # sign. Counts, all allocations and stopping are deterministic.
                if values[2] not in (0, values[0]):
                    raise ValueError(
                        "A deterministic null decision varied across ranks."
                    )
                size = Fraction(values[2], values[0])
            exact = str(size)
            if method != "direct" and size > ALPHA:
                raise ValueError("Certified design exceeded its nominal size.")
        yield (name, budget, action, method, allocation, *values, exact)


def controlled_ranks() -> list[int]:
    """Return the common acquisition ranks from the frozen simulation."""
    rng = Random(20261208)
    return [rng.randrange(factorial(2 * SIZE)) for _ in range(128)]


def run_population(task: tuple[str, Path]) -> list[Row]:
    """Simulate purchases against each registered label budget."""
    name, out = task
    composition = POPULATIONS[name]
    diff, truth, prefix_gains = fixture(composition)
    ranks = controlled_ranks()
    cells = []
    with (out / f"{name}.csv").open("x", newline="") as file:
        raw = csv.writer(file)
        raw.writerow(
            (
                "budget",
                "action",
                "method",
                "allocation",
                "rank_hex",
                "length",
                "labels",
                "corrections",
            )
        )
        for budget in BUDGETS:
            stats = run_budget(raw.writerow, ranks, diff, truth, budget, prefix_gains)
            cells.extend(summarize(name, budget, stats))
    return cells


def main() -> None:
    """Write raw rank outcomes and all aggregate cells to a fresh directory."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    with (
        ProcessPoolExecutor(max_workers=args.workers) as pool,
        (args.out / "cells.csv").open("x", newline="") as file,
    ):
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(CELLS)
        for cells in pool.map(
            run_population, [(name, args.out) for name in POPULATIONS]
        ):
            writer.writerows(cells)
            file.flush()
            print(f"Completed {cells[0][0]} ({len(cells)} cells).", flush=True)


if __name__ == "__main__":
    main()
