"""Summarize verified prospective audits using the signed candidate and rank grid."""

import argparse
import csv
import json
from collections import defaultdict
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil, floor, log, sqrt
from pathlib import Path
from typing import NamedTuple

from .prospective import BUDGETS

RANKS = 512
SCALE = 1_000_000
INDIVIDUAL = ("individual/anytime", "individual/terminal")
MATCHES = ("difficulty", "random", "id")
EQUAL = (
    *INDIVIDUAL,
    *(f"{match}/{test}" for match in MATCHES for test in ("pooled-sign", "pooled")),
    "id/terminal",
    "id/directional",
    "id/rate",
)
CONTROLS = ("retain", "switch")


class Candidate(NamedTuple):
    """Unique directional policy and loss on a geographic or temporal batch."""

    dataset: str
    target: str
    block: int
    old: str
    new: str
    loss: str

    @classmethod
    def parse(cls, row: Mapping) -> Candidate:
        """Normalize JSON and CSV representations of the signed key."""
        return cls(
            row["dataset"],
            str(row["target"]),
            int(row["block"]),
            row["old"],
            row["new"],
            row["loss"],
        )

    @property
    def equal(self) -> bool:
        """Identify the equal-coverage arm of the registered grid."""
        return self.old.endswith("80")


class Trial(NamedTuple):
    """Rank-aligned approvals and label costs."""

    approved: bytes
    cost: bytes
    determined: bytes = b""


class Pair(NamedTuple):
    """The two methods and budget of one paired candidate-budget cell."""

    a: Trial
    b: Trial
    budget: int


def _rows(path: Path) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf8") as file:
        return list(csv.DictReader(file))


def _index(path: Path) -> dict[Candidate, dict[str, str]]:
    rows = _rows(path)
    result = {Candidate.parse(row): row for row in rows}
    if not result or len(result) != len(rows):
        raise ValueError(f"Empty or duplicate candidate inventory: {path}.")
    return result


def _write(path: Path, rows: Iterable[dict]) -> None:
    tail = iter(rows)
    first = next(tail)
    with path.open("w", newline="", encoding="utf8") as file:
        writer = csv.DictWriter(file, first.keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerow(first)
        writer.writerows(tail)


@cache
def _lower(hits: int, total: int) -> int:
    """Floor the exact lower binomial endpoint to six decimal places."""
    if hits == 0:
        return 0
    denominator = SCALE**total

    def below(p: int) -> bool:
        q = SCALE - p
        # Sum the shorter tail. The exact integer coefficients include the
        # common denominator SCALE**total; no probability is rounded.
        if hits <= total - hits + 1:
            term = q**total
            tail = term
            for j in range(1, hits):
                term = term * (total - j + 1) * p // (j * q)
                tail += term
            return 40 * tail >= 39 * denominator
        term = p**total
        tail = term
        for j in range(total, hits, -1):
            term = term * j * q // ((total - j + 1) * p)
            tail += term
        return 40 * tail <= denominator

    lo, hi = 0, SCALE
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if below(mid):
            lo = mid
        else:
            hi = mid
    return lo


def clopper_pearson(hits: int, total: int) -> tuple[float, float]:
    """Invert two exact binomial tails of probability 1/40, rounding outwards."""
    if not 0 <= hits <= total or total <= 0:
        raise ValueError("Invalid approval count.")
    return _lower(hits, total) / SCALE, 1 - _lower(total - hits, total) / SCALE


def _decimal(value: float | Fraction) -> str:
    return f"{float(value):.6f}"


def _hoeffding(mean: Fraction, bound: int, n: int) -> tuple[float, float]:
    radius = 2 * bound * sqrt(log(40) / (2 * n))
    lower = max(-bound, float(mean) - radius)
    upper = min(bound, float(mean) + radius)
    return floor(lower * SCALE) / SCALE, ceil(upper * SCALE) / SCALE


def paired(cells: Sequence[Pair]) -> dict:
    """Average cells within each common repetition before computing its contrast."""
    n = len(cells[0].a.cost)
    choices, costs = [0] * n, [0] * n
    only_a = only_b = 0
    for a, b, _ in cells:
        for j, (aa, bb, ac, bc) in enumerate(
            zip(a.approved, b.approved, a.cost, b.cost, strict=True)
        ):
            choices[j] += aa - bb
            costs[j] += ac - bc
            only_a += aa > bb
            only_b += bb > aa
    # Each rank contributes one contrast, averaged over exactly len(cells) cells.
    approval = Fraction(sum(choices), n * len(cells))
    cost = Fraction(sum(costs), n * len(cells))
    alo, ahi = _hoeffding(approval, 1, n)
    clo, chi = _hoeffding(cost, max(cell.budget for cell in cells), n)
    return {
        "cells": len(cells),
        "only_a": only_a,
        "only_b": only_b,
        "delta_approval": _decimal(approval),
        "approval_lo": _decimal(alo),
        "approval_hi": _decimal(ahi),
        "delta_cost": _decimal(cost),
        "cost_lo": _decimal(clo),
        "cost_hi": _decimal(chi),
    }


def _load(directory: Path, screen: dict[Candidate, dict]) -> dict:
    trials = {}
    for path in sorted(directory.glob("*.jsonl")):
        with path.open(encoding="utf8") as file:
            for line in file:
                row = json.loads(line)
                k = Candidate.parse(row)
                budget, method = row["budget"], row["method"]
                key = k, budget, method
                if k not in screen or budget not in BUDGETS or key in trials:
                    raise ValueError(f"Unexpected or duplicate verified cell: {key}.")
                if method not in (EQUAL if k.equal else INDIVIDUAL):
                    raise ValueError(f"Unregistered method in {key}.")
                reasons = row["reason"]
                if len(reasons) != RANKS or not set(reasons) <= {
                    "determined",
                    "census",
                    "certified",
                    "budget",
                }:
                    raise ValueError(f"Invalid stop reasons for {key}.")
                t = Trial(
                    bytes(row["approved"]),
                    bytes(row["cost"]),
                    bytes(reason == "determined" for reason in reasons),
                )
                if (
                    len(t.approved) != RANKS
                    or len(t.cost) != RANKS
                    or max(t.approved) > 1
                    or max(t.cost) > budget
                ):
                    raise ValueError(f"Invalid rank series for {key}.")
                trials[key] = t
    expected = sum(len(EQUAL if k.equal else INDIVIDUAL) * len(BUDGETS) for k in screen)
    if len(trials) != expected:
        raise ValueError(f"Expected {expected} verified cells, received {len(trials)}.")
    return trials


def _sign(gain: Fraction) -> str:
    if gain > 0:
        return "positive"
    return "negative" if gain < 0 else "tie"


class EarlyStops(NamedTuple):
    """Exact stops that bought fewer labels than the same-rank individual endpoint."""

    exact_early_retains: int
    exact_early_switches: int
    labels_saved_exact_retain: int
    labels_saved_exact_switch: int

    @classmethod
    def compare(cls, anytime: Trial, terminal: Trial) -> EarlyStops:
        """Classify cheaper determined stops by the resulting deployment decision."""
        count, saved = [0, 0], [0, 0]
        for approved, determined, a, b in zip(
            anytime.approved,
            anytime.determined,
            anytime.cost,
            terminal.cost,
            strict=True,
        ):
            if determined and a < b:
                count[approved] += 1
                saved[approved] += b - a
        return cls(*count, *saved)


@dataclass(frozen=True, slots=True)
class Metrics:
    """Unrounded cell moments; gain uses total loss divided by whole batch size."""

    gain: Fraction
    approved: int
    labels: int
    early: EarlyStops | None

    def row(self) -> dict:
        """Report exact rank counts and mean losses and costs."""
        approval = Fraction(self.approved, RANKS)
        return {
            "approved": self.approved,
            "approval": _decimal(approval),
            "mean_labels": _decimal(Fraction(self.labels, RANKS)),
            "realized_gain": _decimal(self.gain * approval),
            "missed_gain": _decimal(max(self.gain, 0) * (1 - approval)),
            "false_approvals": self.approved if self.gain <= 0 else 0,
            **(
                self.early._asdict()
                if self.early is not None
                else dict.fromkeys(EarlyStops._fields, "")
            ),
        }


def _groups(key: Candidate, gain: Fraction) -> Iterator[tuple[str, str]]:
    for target in ("all", key.target):
        for sign in ("all", _sign(gain)):
            yield target, sign


def _pool(cells: Sequence[Metrics]) -> dict:
    ranks = RANKS * len(cells)
    approved = sum(v.approved for v in cells)
    return {
        "cells": len(cells),
        "approved": approved,
        "approval": _decimal(Fraction(approved, ranks)),
        "mean_gain": _decimal(sum(v.gain for v in cells) / len(cells)),
        "mean_labels": _decimal(Fraction(sum(v.labels for v in cells), ranks)),
        "realized_gain": _decimal(sum(v.approved * v.gain for v in cells) / ranks),
        "missed_gain": _decimal(
            sum((RANKS - v.approved) * max(v.gain, 0) for v in cells) / ranks
        ),
        "false_approvals": sum(v.approved for v in cells if v.gain <= 0),
        **{
            field: sum(v.early[i] for v in cells if v.early is not None)
            if cells[0].early is not None
            else ""
            for i, field in enumerate(EarlyStops._fields)
        },
    }


def _contrasts(equal: bool) -> Iterator[tuple[str, str, str]]:
    if equal:
        for comparator in ("id/directional", "id/pooled"):
            yield "Q1", "id/pooled-sign", comparator
        for test, chow in (("pooled-sign", "anytime"), ("pooled", "terminal")):
            names = [*(f"{match}/{test}" for match in MATCHES), f"individual/{chow}"]
            for a, b in combinations(names, 2):
                yield "Q2", a, b
    else:
        yield "Q3", *INDIVIDUAL


def summarize(verified: Path, baseline: Path, output: Path, screen_path: Path) -> None:
    """Write the complete registered grid and paired contrasts in canonical order."""
    screen, baselines = _index(screen_path), _index(baseline)
    if screen.keys() != baselines.keys():
        raise ValueError("Baseline and signed screen inventories differ.")
    if any(int(row["diag8"]) for row in screen.values()):
        raise ValueError("This signed screen has zero eligible diagnostic cases.")
    data = _load(verified, screen)
    zero = bytes(RANKS)
    controls = {"retain": Trial(zero, zero), "switch": Trial(bytes([1]) * RANKS, zero)}
    cells, risk, contrasts = [], [], []
    pooled = defaultdict(list)
    pairs = defaultdict(list)
    side = defaultdict(dict)
    for k in sorted(screen):
        row, base = screen[k], baselines[k]
        for field in ("q_old", "q_new", "n"):
            if int(base[field]) != int(row[field]):
                raise ValueError(f"Baseline and screen disagree on {field} for {k}.")
        n = int(row["n"])
        gain = Fraction(base["gain"]) / n
        if gain * n != Fraction(base["old_loss"]) - Fraction(base["new_loss"]):
            raise ValueError(f"Baseline losses disagree with signed gain for {k}.")
        margins = {}
        for role in ("old", "new"):
            q = int(row[f"q_{role}"])
            margins[f"{role}_coverage"] = str(Fraction(q, n))
            margins[f"{role}_error_rate"] = str(
                Fraction(int(base[f"{role}_errors"]), q)
            )
            margins[f"{role}_mean_loss"] = str(Fraction(base[f"{role}_loss"]) / n)
        support = "two-point" if int(row["two_point"]) else "heterogeneous"
        risk.append(base | margins | {"mean_gain": str(gain)})
        for budget in BUDGETS:
            status = row[f"B{budget}"]
            for method in (*(EQUAL if k.equal else INDIVIDUAL), *CONTROLS):
                trial = (
                    controls[method] if method in controls else data[k, budget, method]
                )
                early = (
                    EarlyStops.compare(trial, data[k, budget, "individual/terminal"])
                    if method == "individual/anytime"
                    else None
                )
                v = Metrics(gain, sum(trial.approved), sum(trial.cost), early)
                lo, hi = clopper_pearson(v.approved, RANKS)
                cells.append(
                    k._asdict()
                    | {
                        "budget": budget,
                        "method": method,
                        "status": status,
                        "support": support,
                        "sign": _sign(gain),
                        "mean_gain": str(gain),
                        **margins,
                    }
                    | v.row()
                    | {"cp_lo": _decimal(lo), "cp_hi": _decimal(hi)}
                )
                for target, sign in _groups(k, gain):
                    group = (
                        k.dataset,
                        target,
                        "equal" if k.equal else "unequal",
                        status,
                        sign,
                        method,
                    )
                    pooled[group].append(v)
                if not k.equal and method in INDIVIDUAL:
                    direction = (
                        "expand"
                        if int(row["q_new"]) > int(row["q_old"])
                        else "contract"
                    )
                    group = (
                        k.dataset,
                        k.target,
                        k.block,
                        k.loss,
                        budget,
                        direction,
                        method,
                    )
                    kind = "cross" if "LR" in (k.old + k.new) else "threshold"
                    side[group][kind] = {
                        f"{kind}_status": status,
                        f"{kind}_support": support,
                        f"{kind}_mean_gain": str(gain),
                        f"{kind}_approved": v.approved,
                        f"{kind}_mean_labels": _decimal(Fraction(v.labels, RANKS)),
                    }
            for question, a, b in _contrasts(k.equal):
                p = Pair(data[k, budget, a], data[k, budget, b], budget)
                common = {
                    "question": question,
                    "dataset": k.dataset,
                    "target": k.target,
                    "status": status,
                    "sign": _sign(gain),
                    "a": a,
                    "b": b,
                }
                contrasts.append(
                    common
                    | {
                        "block": k.block,
                        "old": k.old,
                        "new": k.new,
                        "loss": k.loss,
                        "budget": budget,
                    }
                    | paired([p])
                )
                for target, sign in _groups(k, gain):
                    pairs[question, k.dataset, target, status, sign, a, b].append(p)

    for (question, dataset, target, status, sign, a, b), members in sorted(
        pairs.items()
    ):
        contrasts.append(
            {
                "question": question,
                "dataset": dataset,
                "target": target,
                "status": status,
                "sign": sign,
                "a": a,
                "b": b,
                "block": "",
                "old": "",
                "new": "",
                "loss": "",
                "budget": "",
            }
            | paired(members)
        )
    output.mkdir(parents=True, exist_ok=True)
    _write(output / "v03-baseline.csv", risk)
    _write(output / "v03-cells.csv", cells)
    fields = ("dataset", "target", "family", "status", "sign", "method")
    _write(
        output / "v03-groups.csv",
        (
            dict(zip(fields, group, strict=True)) | _pool(members)
            for group, members in sorted(pooled.items())
        ),
    )
    _write(output / "v03-pairs.csv", contrasts)
    fields = ("dataset", "target", "block", "loss", "budget", "direction", "method")
    _write(
        output / "v03-coverage.csv",
        (
            dict(zip(fields, group, strict=True)) | arms["cross"] | arms["threshold"]
            for group, arms in sorted(side.items())
        ),
    )


def main() -> None:
    """Summarize either the original verified ranks or an independent full replay."""
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("verified", type=Path)
    p.add_argument("baseline", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--screen", type=Path, default=Path("docs/results/v03-screen.csv"))
    args = p.parse_args()
    summarize(args.verified, args.baseline, args.output, args.screen)


if __name__ == "__main__":
    main()
