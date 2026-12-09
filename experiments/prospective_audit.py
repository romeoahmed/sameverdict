"""Run isolated v0.3 audits and replay their local purchase transcripts."""

import argparse
import gzip
import json
import os
from collections.abc import Callable, Iterator, Mapping
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from pathlib import Path
from typing import Any

from knowwhen import (
    AuditWorker,
    ChowDiff,
    ChowResult,
    Diff,
    Event,
    Result,
    derive_rank,
    freeze,
    freeze_chow,
    verify,
    verify_chow,
    verify_chow_design,
    verify_design,
)
from knowwhen.sampling import memberships, orders, permutation

from .prospective import ASYMMETRIC, BUDGETS
from .prospective_inputs import compact, digest

METHODS = {
    "id": ("pooled-sign", "directional", "pooled", "terminal", "rate"),
    "random": ("pooled-sign", "pooled"),
    "difficulty": ("pooled-sign", "pooled"),
    "individual": ("terminal", "anytime"),
}
RANKS = 512
type Record = dict[str, Any]


def design_for(batch: Record, design: Record, matching: str) -> ChowDiff | Diff:
    """Reconstruct and verify the signed units and their sampling order."""
    old, new = design["old"], design["new"]
    plan = batch["plan"]
    predictions = plan["predictions"]
    a, b = (
        {i: predictions[name[:2]]["class"][i] for i in plan["accepted"][name]}
        for name in (old, new)
    )
    binary = batch["dataset"] == "acs2018"
    if matching == "individual":
        reject = Fraction(1, 2 if old.endswith("80") else 4)
        loss = ASYMMETRIC if design["loss"] == "income" else None
        chow = freeze_chow(a, b, reject_cost=reject, loss=loss, binary=binary)
        verify_chow_design(chow, a, b, reject_cost=reject, loss=loss, binary=binary)
        support = [
            [u.id, str(u.width), [str(v - u.support[0]) for v in u.support]]
            for u in chow.units
        ]
        if (support, str(chow.null_total), chow.endpoints_only) != (
            design["units"],
            design["cap"],
            design["two_point"],
        ):
            raise ValueError("Individual audit differs from the signed support.")
        return chow
    scores = None
    if matching == "random":
        pairs = batch["matching"][f"{old}-{new}"]
        # Keys are pair positions from the signed bijection. Shared IDs retain
        # their frozen order under either direction.
        scores = (
            {i: k for k, (i, j) in enumerate(pairs)},
            {j: k for k, (i, j) in enumerate(pairs)},
        )
    else:
        pairs = design[matching]
        if matching == "difficulty":
            scores = (
                {i: 1 - p for i, p in enumerate(predictions[old[:2]]["score"])},
                {i: 1 - p for i, p in enumerate(predictions[new[:2]]["score"])},
            )
    paired = freeze(a, b, binary=binary, match_by=scores)
    verify_design(paired, a, b, binary=binary, match_by=scores)
    if [[u.old_id, u.new_id] for u in paired.pairs] != pairs:
        raise ValueError(f"{matching} audit differs from the signed pair order.")
    return paired


def _pack(result: Result | ChowResult) -> list:
    purchases = (
        [[e.stratum, e.index, *e.labels] for e in result.events]
        if isinstance(result, Result)
        else result.purchases
    )
    return [result.approved, result.reason, purchases]


def _unpack(diff: Diff | ChowDiff, record: list) -> Result | ChowResult:
    approved, reason, purchases = record
    if isinstance(diff, ChowDiff):
        return ChowResult(tuple((i, label) for i, label in purchases), approved, reason)
    return Result(
        tuple(Event(h, i, tuple(labels)) for h, i, *labels in purchases),
        approved,
        reason,
    )


def check_trial(
    diff: Diff | ChowDiff,
    result: Result | ChowResult,
    truth: Mapping[int, int],
    budget: int,
    seed: int,
    method: str,
) -> None:
    """Verify each ordered purchase and the decision at the first eligible stop."""
    if isinstance(diff, Diff) and isinstance(result, Result):
        verify(
            diff,
            result,
            truth=truth,
            budget=budget,
            seed=seed,
            method=method,
            allocation="pooled" if method in {"directional", "rate"} else None,
        )
    elif isinstance(diff, ChowDiff) and isinstance(result, ChowResult):
        verify_chow(diff, result, truth=truth, budget=budget, seed=seed, method=method)
    else:
        raise TypeError("Wrong transcript type for frozen design.")


def check_offers(
    diff: Diff | ChowDiff,
    result: Result | ChowResult,
    budget: int,
    seed: int,
    method: str,
) -> None:
    """Compare a saved prefix directly with the registered decoder and design."""
    if isinstance(diff, ChowDiff) and isinstance(result, ChowResult):
        observed = [i for i, _ in result.purchases]
        offered = [diff.units[k].id for k in permutation(len(diff), seed)]
    elif isinstance(diff, Diff) and isinstance(result, Result):
        s, r = len(diff.singles), len(diff.pairs)
        # Offset paired indices by s to express both strata in one index space.
        observed = [e.index if e.stratum == "S" else s + e.index for e in result.events]
        if diff.census_cost <= budget:
            offered = list(range(s + r))
        else:
            (singles, pairs), residual = orders(s, r, seed)
            paired = [s + k for k in pairs]
            if method == "terminal" and s <= budget:
                offered = singles + paired
            else:
                streams = iter(singles), iter(paired)
                offered = [next(streams[h]) for h in memberships(s, r, residual)]
    else:
        raise TypeError("Wrong transcript type for the draw decoder.")
    if observed != offered[: len(observed)]:
        raise ValueError("Purchases differ from the offered draw prefix.")


@dataclass(frozen=True)
class Shard:
    """One immutable design, matching and budget, across all registered ranks."""

    path: Path
    index: int
    matching: str
    budget: int
    name: str


def shards(root: Path) -> Iterator[Shard]:
    """Enumerate the registered grid in a deterministic order."""
    for path in sorted((root / "batches").glob("*.json")):
        batch = json.loads(path.read_bytes())
        for index, design in enumerate(batch["designs"]):
            matchings = METHODS if design["old"].endswith("80") else ("individual",)
            for matching in matchings:
                for budget in BUDGETS:
                    name = "-".join(
                        (
                            path.stem,
                            design["old"],
                            design["new"],
                            design["loss"],
                            matching,
                            str(budget),
                        )
                    )
                    yield Shard(path, index, matching, budget, name)


def run_shard(
    shard: Shard, output: Path, *, replay: bool, repetitions: int = RANKS
) -> int:
    """Perform paid trials or independently replay their serialized return values."""
    root = shard.path.parent.parent
    raw = root / "transcripts" / (shard.name + ".jsonl.gz")
    values = output / (shard.name + ".jsonl")
    scratch = raw.with_suffix(".partial")
    batch = json.loads(shard.path.read_bytes())
    spec = batch["designs"][shard.index]
    diff = design_for(batch, spec, shard.matching)
    truth = dict(enumerate(batch["truth"]))
    n = len(diff)
    domain = ["draw", batch["dataset"], batch["target"], batch["block"], n]
    limit = factorial(n)
    seeds = [
        derive_rank(batch["master"], compact([*domain, j]), limit)
        for j in range(repetitions)
    ]
    header = {
        "batch_sha256": digest(shard.path),
        "shard": shard.name,
        "ranks": repetitions,
    }
    load = replay or raw.exists()
    rows = []
    with ExitStack() as stack:
        if load:
            stream = stack.enter_context(gzip.open(raw, "rt", encoding="utf8"))
            if json.loads(stream.readline()) != header:
                raise ValueError("Transcript does not belong to the frozen batch.")
            buy: Callable[[int, str], Result | ChowResult] | None = None
        else:
            stream = stack.enter_context(
                gzip.open(scratch, "wt", encoding="utf8", compresslevel=1)
            )
            stream.write(compact(header) + "\n")
            if isinstance(diff, Diff):
                paired = stack.enter_context(AuditWorker(diff, truth))

                def buy_paired(seed: int, method: str) -> Result:
                    allocation = "pooled" if method in {"directional", "rate"} else None
                    return paired.run(
                        shard.budget, seed=seed, method=method, allocation=allocation
                    )

                buy = buy_paired
            else:
                individual = stack.enter_context(AuditWorker(diff, truth))

                def buy_individual(seed: int, method: str) -> ChowResult:
                    return individual.run(shard.budget, seed=seed, method=method)

                buy = buy_individual
        for method in METHODS[shard.matching]:
            full_name = f"{shard.matching}/{method}"
            row = {k: batch[k] for k in ("dataset", "target", "block")}
            row.update({k: spec[k] for k in ("old", "new", "loss")})
            approvals, costs, reasons = [], [], []
            for j, seed in enumerate(seeds):
                if buy is None:
                    coordinate, repetition, packed = json.loads(stream.readline())
                    if (coordinate, repetition) != (method, j):
                        raise ValueError("Out-of-order purchase transcript.")
                    result = _unpack(diff, packed)
                else:
                    result = buy(seed, method)
                    stream.write(compact([method, j, _pack(result)]) + "\n")
                check_trial(diff, result, truth, shard.budget, seed, method)
                if load:
                    check_offers(diff, result, shard.budget, seed, method)
                approvals.append(int(result.approved))
                costs.append(result.cost)
                reasons.append(result.reason)
            rows.append(
                compact(
                    row
                    | {
                        "budget": shard.budget,
                        "method": full_name,
                        "approved": approvals,
                        "cost": costs,
                        "reason": reasons,
                    }
                )
            )
        if load and stream.read(1):
            raise ValueError("Unexpected trailing purchase transcripts.")
    if not load:
        scratch.replace(raw)
    pending = values.with_suffix(".partial")
    pending.write_text("\n".join(rows) + "\n", encoding="utf8")
    pending.replace(values)
    return repetitions * len(rows)


def _job(args: tuple[Shard, Path, bool]) -> int:
    shard, out, replay = args
    return run_shard(shard, out, replay=replay)


def main() -> None:
    """Execute in isolated audit workers or replay into a separate output directory."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for action in ("run", "replay"):
        sub = commands.add_parser(action)
        sub.add_argument("root", type=Path)
        if action == "replay":
            sub.add_argument("output", type=Path)
        sub.add_argument("--jobs", type=int, default=os.process_cpu_count() or 1)
    args = parser.parse_args()
    replay = args.command == "replay"
    root = args.root
    output = args.output if replay else root / "verified"
    if replay and output.resolve() == (root / "verified").resolve():
        parser.error("Replay requires a separate output directory.")
    output.mkdir(parents=True, exist_ok=not replay)
    if not replay:
        (root / "transcripts").mkdir(exist_ok=True)
    jobs = list(shards(root))
    if not jobs:
        parser.error("No prepared batches.")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        results = pool.map(_job, ((s, output, replay) for s in jobs), chunksize=1)
        total = sum(results)
    print(f"{len(jobs)} shards complete; {total} trials verified in this invocation.")


if __name__ == "__main__":
    main()
