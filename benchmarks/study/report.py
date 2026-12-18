"""Recompute the exact tables from track aggregates without access to labels."""

import csv
import json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from statistics import mean

from benchmarks import PANEL_SIZE
from benchmarks.study import SETTINGS, comparisons
from benchmarks.study.sources import LANGUAGES, TRACKS


def rows(track: str, source: str, case: dict) -> list[dict]:
    w, z, b = case["population"]
    n, total = w + z + b, case["total"]
    if (
        n != case["eligible"]
        or n > total
        or total <= 0
        or min(w, z, b) < 0
        or (track == "binary" and z)
    ):
        raise ValueError(f"Incompatible population counts for {track} / {source}.")
    paired = track in LANGUAGES
    if paired and not n:
        print(
            f"{track} / {source} has no joint ratings for {case['incumbent']} and {case['challenger']}"
        )
        return []
    context = {
        "track": track,
        "source": source,
        "incumbent": case["incumbent"],
        "challenger": case["challenger"],
        "total": total,
        "eligible": n,
        "census": n <= PANEL_SIZE,
        "wins": w,
        "ties": z,
        "losses": b,
        "gain": Fraction(w - b, n if paired else total),
        "eligible_fraction": Fraction(n, total),
    }
    table = []
    for score, draw, original in zip(
        comparisons((w, z, b), 2 if paired else 1),
        case["draw_rounds"],
        case["source_rounds"],
        strict=True,
    ):
        p = score["approval"]
        table.append(
            {
                **context,
                **score,
                "draw_rounds": draw,
                "source_rounds": original,
                "false_approval": p if w <= b else "",
                "false_retention": 1 - p if w > b else "",
            }
        )
    return table


def summarize(track: str, table: list[dict]) -> list[dict]:
    """Weight sources equally, then comparisons equally within each source."""
    summary = []
    for cap, extra in SETTINGS:
        capacity = cap or "unlimited"
        subset = [
            r for r in table if (r["capacity"], r["extra_units"]) == (capacity, extra)
        ]
        groups = defaultdict(list)
        for row in subset:
            groups[row["source"]].append(row)
        fields = (
            "rounds_saved",
            "labels_saved",
            "rescued",
            "capacity_loss",
            "allowance_loss",
        )
        summary.append(
            {
                "track": track,
                "capacity": capacity,
                "extra_units": extra,
                "sources": len(groups),
                "planned": len(TRACKS[track]),
                "cases": len(subset),
                "census_cases": sum(r["census"] for r in subset),
                "no_round_saving": sum(r["rounds_saved"] == 0 for r in subset),
                **{
                    k: mean(mean(r[k] for r in group) for group in groups.values())
                    if groups
                    else ""
                    for k in fields
                },
            }
        )
    return summary


def write_csv(path: Path, table: list[dict]) -> None:
    with path.open("w", newline="") as f:
        if not table:
            return
        writer = csv.DictWriter(f, fieldnames=table[0])
        writer.writeheader()
        for row in table:
            writer.writerow(
                {
                    k: format(v, ".9f") if isinstance(v, Fraction) else v
                    for k, v in row.items()
                }
            )


def report(revision: str) -> None:
    cases, summary = [], []
    for track, roster in TRACKS.items():
        path = Path(f"runs/{track}.json")
        if not path.exists():
            print(f"Missing handoff {path}")
            continue
        data = json.loads(path.read_bytes())
        if data["track"] != track or data["revision"] != revision:
            raise ValueError(f"Check the track and design revision in {path}.")
        sources = data["sources"]
        keys = tuple(map(str, roster))
        if set(sources) != set(keys):
            raise ValueError(f"Incomplete source inventory in {path}.")
        table = []
        for key in keys:
            source = sources[key]
            if "unavailable" in source:
                print(f"{track} / {key} unavailable ({source['unavailable']})")
                continue
            if track not in LANGUAGES and len(source["cases"]) != 1:
                raise ValueError(f"Expected one comparison for task {key}.")
            for case in source["cases"]:
                table.extend(rows(track, key, case))
        result = summarize(track, table)
        count = result[0]["sources"]
        note = " (partial)" if count < len(roster) else ""
        print(f"{track} covers {count}/{len(roster)} sources{note}")
        cases.extend(table)
        summary.extend(result)
    if not summary:
        raise ValueError("Place the track handoffs in runs/ first.")
    write_csv(Path("runs/cases.csv"), cases)
    write_csv(Path("runs/summary.csv"), summary)
