"""Cross tests and acquisition rules on previously revealed stage-two outcomes."""

import argparse
import csv
from collections import Counter
from collections.abc import Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import NamedTuple

from knowwhen import Diff, Ledger, run
from knowwhen.sampling import read_rank

from . import controlled
from .covertype import (
    BUDGETS,
    accepted_errors,
    field_inputs,
    policy_changes,
    screening_role,
    write_rows,
)

# Only stratified nulls permit variance-directed acquisition.
DESIGNS = (
    ("pooled", None),
    ("pooled-sign", None),
    *(
        (method, allocation)
        for method in ("directional", "joint", "rate", "robust")
        for allocation in ("pooled", "variance")
    ),
)


type Case = tuple[str, str, str, Sequence[int], Diff, dict[int, int], list[int], int]


class Decision(NamedTuple):
    """One matched rank in the post-outcome comparison."""

    study: str
    batch: str
    update: str
    budget: int
    regime: str
    gain: int
    rep: int
    method: str
    allocation: str
    adopted: int
    labels: int
    corrections: int

    def cell(self) -> tuple[str, str, str, str, str, str]:
        """Group field decisions by gain sign and budget regime."""
        if self.study == "controlled":
            population, budget = self.batch, str(self.budget)
        else:
            population, budget = "positive" if self.gain > 0 else "nonpositive", "all"
        return self.study, population, budget, self.regime, self.method, self.allocation


def cases(archive: Path, plan: Path, ranks: Path) -> Iterator[Case]:
    """Reuse all six controlled populations and all primary geographic cells."""
    for population, composition in controlled.POPULATIONS.items():
        diff, truth, gains = controlled.fixture(composition)
        yield (
            "controlled",
            population,
            "",
            controlled.BUDGETS,
            diff,
            truth,
            controlled.controlled_ranks(),
            gains[-1],
        )
    plans, sealed, truth = field_inputs(archive, plan, ranks)
    for batch, update, old, new, diff in policy_changes(plans):
        budgets = [
            b
            for b in BUDGETS
            if screening_role(len(diff.singles), len(diff.pairs), b) == "primary"
        ]
        if budgets:
            gain = accepted_errors(old, truth) - accepted_errors(new, truth)
            seeds = [read_rank(rank) for rank in sealed[f"{batch}/{update}"]]
            yield "covertype", batch, update, budgets, diff, truth, seeds, gain


def compare(task: Case) -> list[Decision]:
    """Apply every design to identical ranks and fresh label balances."""
    study, batch, update, budgets, diff, truth, ranks, gain = task
    rows = []
    for budget in budgets:
        regime = "s>B" if len(diff.singles) > budget else "s<=B"
        if diff.census_cost <= budget:
            regime = "census"
        for rep, rank in enumerate(ranks, 1):
            for method, allocation in DESIGNS:
                ledger = Ledger(budget, lambda ids: tuple(truth[i] for i in ids))
                result = run(
                    diff,
                    ledger,
                    seed=rank,
                    alpha=controlled.ALPHA,
                    method=method,
                    allocation=allocation,
                )
                rows.append(
                    Decision(
                        study,
                        batch,
                        update,
                        budget,
                        regime,
                        gain,
                        rep,
                        method,
                        allocation or "pooled",
                        int(result.approved),
                        result.cost,
                        gain if result.approved else 0,
                    )
                )
    return rows


def main() -> None:
    """Write individual decisions locally and aggregate all tested cells."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--ranks", type=Path, required=True)
    parser.add_argument("--archive", type=Path, default=Path("data/covtype.data.gz"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    tasks = list(cases(args.archive, args.plan, args.ranks))
    args.out.mkdir(parents=True, exist_ok=False)
    totals = {}
    with (
        ProcessPoolExecutor(max_workers=args.workers) as pool,
        (args.out / "ranks.csv").open("x", newline="") as output,
    ):
        raw = csv.writer(output, lineterminator="\n")
        raw.writerow(Decision._fields)
        for rows in pool.map(compare, tasks):
            raw.writerows(rows)
            for row in rows:
                counts = totals.setdefault(row.cell(), Counter())
                counts.update(
                    trials=1,
                    adopted=row.adopted,
                    labels=row.labels,
                    corrections=row.corrections,
                )
            print(f"Completed {rows[0].batch} {rows[0].update}", flush=True)
    groups = ("study", "population", "budget", "regime", "method", "allocation")
    summary = [
        dict(zip(groups, key, strict=True), **counts)
        for key, counts in sorted(totals.items())
    ]
    write_rows(args.out / "cells.csv", summary)


if __name__ == "__main__":
    main()
