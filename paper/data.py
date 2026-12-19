"""Refresh manuscript coordinates from the benchmark and study exports."""

import csv
import json
from bisect import bisect_left
from collections.abc import Iterable
from fractions import Fraction
from pathlib import Path

from benchmarks import ALPHA, DISAGREEMENTS, PANEL_SIZE
from benchmarks.deadlines import fastest, reservations, slowest
from benchmarks.power import approval, boundary
from sameverdict import Rule, Schedule

PAPER = Path(__file__).resolve().parent
RUNS = PAPER.parent / "runs"


def write(name: str, columns: str, rows: Iterable[Iterable[object]]) -> None:
    with (PAPER / "figures" / f"{name}.csv").open("w", newline="") as f:
        data = csv.writer(f, lineterminator="\n")
        data.writerow(columns.split())
        for row in rows:
            data.writerow(
                f"{x:.8f}".rstrip("0").rstrip(".")
                if isinstance(x, (Fraction, float))
                else x
                for x in row
            )


def theory() -> None:
    with (RUNS / "benchmark.csv").open(newline="") as f:
        votes = []
        for row in csv.DictReader(f):
            if row["study"] == "majority" and row["extra"] == "0":
                m = int(row["wins"]) + int(row["losses"])
                means = (
                    Fraction(row["static_rounds"]),
                    Fraction(row["adaptive_rounds"]),
                )
                votes.append((m, (m + 1) // 2, *means))
    write("majority", "votes worst fixed adaptive", votes)

    small = Rule.sign_test(DISAGREEMENTS, PANEL_SIZE, ALPHA)
    large = Rule.sign_test(DISAGREEMENTS, 232, ALPHA)
    write(
        "power",
        "ties small large",
        (
            (h[1], 100 * approval(small, h), 100 * approval(large, h))
            for h in boundary(DISAGREEMENTS, gain=64)
        ),
    )
    m, d, q = small.size, small.minimum, small.cutoffs[-1]
    write(
        "capacity",
        "last both all",
        zip(
            reservations(m, d, 30),
            reservations(m, d, 6, 30),
            reservations(m, d, *range(1, 31)),
            strict=True,
        ),
    )
    endpoints = (0, *fastest(Schedule((1,) * m), d))
    stops = []
    for s in range(q, m + 1):
        first = bisect_left(endpoints, s)
        last = slowest(q, m + 1 - q, m + 1 - s)
        stops.append((s, s - d + 1, first, last, last - first))
    write("stops", "stop fixed first last spread", stops)


def study(results: dict) -> None:
    settings = {
        (s["group"], s["budget"]): s
        for s in results["settings"]
        if s["direction"] == "original"
    }
    budget = results["budget"]
    curves = settings["arena", budget]["curves"]
    eventual = curves["adaptive_approval"][-1]
    arena = []
    for r in range(41):
        fixed, adaptive = curves["fixed"][r], curves["adaptive"][r]
        early, late = curves["adaptive_approval"][r], curves["fixed_approval"][r]
        # The lower band is the approval contribution to the CDF gap.
        split = fixed + (early - late)
        arena.append(
            (
                r,
                100 * fixed,
                100 * adaptive,
                100 * split,
                100 * late / eventual,
                100 * early / eventual,
            )
        )
    write("arena", "round fixed adaptive split fixed_share adaptive_share", arena)

    labels = {
        "binary": "Binary",
        "multiclass": "Multiclass",
        "large_forest": "Logistic to RF",
        "large_boosting": "RF to boosting",
        "wmt22": "WMT22",
        "wmt23": "WMT23",
        "arena": "Arena",
    }
    groups = []
    for name, label in labels.items():
        s = settings[name, budget]
        saving = [
            100 * s["curves"][k + "_saving"][10]
            for k in ("slowest", "adaptive", "fastest")
        ]
        groups.append((label, s["fixed_rounds"], s["adaptive_rounds"], *saving))
    write("groups", "group fixed adaptive lower replay upper", groups)

    groups_by_size = ("binary", "multiclass", "wmt22", "wmt23")
    write(
        "sizes",
        "budget " + " ".join(groups_by_size),
        (
            (b, *(settings[group, b]["rounds_saved"] for group in groups_by_size))
            for b in sorted(size for group, size in settings if group == "binary")
        ),
    )


if __name__ == "__main__":
    results = json.loads((RUNS / "results.json").read_bytes())
    theory()
    study(results)
