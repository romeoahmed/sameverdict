"""Run isolated v0.3 audits and replay their local purchase transcripts."""

import gzip
import json
from collections.abc import Iterable, Iterator, Mapping
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
from functools import partial
from math import factorial
from pathlib import Path
from typing import TextIO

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
)

from .artifacts import RANKS, Record, compact, digest, read
from .screen import ASYMMETRIC, BUDGETS

METHODS = {
    "id": ("pooled-sign", "directional", "pooled", "terminal", "rate"),
    "random": ("pooled-sign", "pooled"),
    "difficulty": ("pooled-sign", "pooled"),
    "individual": ("terminal", "anytime"),
}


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


@dataclass(frozen=True, slots=True)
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
        batch = read(path)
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


def record_trials(
    stream: TextIO,
    diff: Diff | ChowDiff,
    truth: Mapping[int, int],
    shard: Shard,
    seeds: list[int],
) -> None:
    """Send each registered draw to the isolated worker and save its purchases."""

    def record(method: str, trials: Iterable[Result | ChowResult]) -> None:
        stream.writelines(
            compact([method, j, _pack(result)]) + "\n"
            for j, result in enumerate(trials)
        )

    if isinstance(diff, Diff):
        with AuditWorker(diff, truth) as worker:
            for method in METHODS[shard.matching]:
                allocation = "pooled" if method in {"directional", "rate"} else None
                record(
                    method,
                    (
                        worker.run(
                            shard.budget,
                            seed=seed,
                            method=method,
                            allocation=allocation,
                        )
                        for seed in seeds
                    ),
                )
    else:
        with AuditWorker(diff, truth) as worker:
            for method in METHODS[shard.matching]:
                record(
                    method,
                    (
                        worker.run(shard.budget, seed=seed, method=method)
                        for seed in seeds
                    ),
                )


def run_shard(
    shard: Shard, *, replay_to: Path | None = None, repetitions: int = RANKS
) -> int:
    """Record a shard's isolated purchases or replay them against the frozen batch."""
    raw = shard.path.parent.parent / "transcripts" / (shard.name + ".jsonl.gz")
    if replay_to is None and raw.exists():
        return 0  # Completed transcripts are checked by the replay stage.
    batch = read(shard.path)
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
    methods = METHODS[shard.matching]
    if replay_to is None:
        pending = raw.with_suffix(".partial")
        with gzip.open(pending, "wt", encoding="utf8", compresslevel=1) as stream:
            stream.write(compact(header) + "\n")
            record_trials(stream, diff, truth, shard, seeds)
        pending.replace(raw)
    else:
        rows = []
        with gzip.open(raw, "rt", encoding="utf8") as stream:
            if json.loads(stream.readline()) != header:
                raise ValueError("Transcript does not belong to the frozen batch.")
            for method in methods:
                approved, costs, reasons = [], [], []
                for j, seed in enumerate(seeds):
                    coordinate, repetition, packed = json.loads(stream.readline())
                    if (coordinate, repetition) != (method, j):
                        raise ValueError("Out-of-order purchase transcript.")
                    result = _unpack(diff, packed)
                    check_trial(diff, result, truth, shard.budget, seed, method)
                    approved.append(int(result.approved))
                    costs.append(result.cost)
                    reasons.append(result.reason)
                rows.append(
                    compact(
                        {k: batch[k] for k in ("dataset", "target", "block")}
                        | {k: spec[k] for k in ("old", "new", "loss")}
                        | {
                            "budget": shard.budget,
                            "method": f"{shard.matching}/{method}",
                            "approved": approved,
                            "cost": costs,
                            "reason": reasons,
                        }
                    )
                )
            if stream.read(1):
                raise ValueError("Unexpected trailing purchase transcripts.")
        (replay_to / (shard.name + ".jsonl")).write_text(
            "\n".join(rows) + "\n", encoding="utf8"
        )
    return repetitions * len(methods)


def audit(root: Path, jobs: int, *, replay_to: Path | None = None) -> None:
    """Record paid trials, or independently replay them into a fresh directory."""
    grid = list(shards(root))
    if not grid:
        raise ValueError(f"No prepared batches in {root}.")
    if replay_to is None:
        (root / "transcripts").mkdir(exist_ok=True)
    else:
        replay_to.mkdir(parents=True)
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        total = sum(pool.map(partial(run_shard, replay_to=replay_to), grid))
    action = "verified" if replay_to is not None else "recorded"
    print(f"{len(grid)} shards complete; {total} trials {action}.")
