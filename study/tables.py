"""Only population counts cross the boundary between collection and analysis."""

import csv
import hashlib
from collections.abc import Iterable, Iterator
from fractions import Fraction
from math import nextafter
from pathlib import Path
from urllib.request import urlretrieve

from study import GROUPS, RUNS, Comparison

POPULATIONS = RUNS / "populations"


def download(path: Path, url: str, *, checksum: tuple[str, str] | None = None) -> Path:
    """Check both reused inputs and new downloads before publishing the cache."""
    source = path
    if not path.exists():
        print(f"Downloading {path}", flush=True)
        path.parent.mkdir(parents=True, exist_ok=True)
        source = path.with_suffix(path.suffix + ".part")
        urlretrieve(url, source)
    if checksum:
        algorithm, expected = checksum
        with source.open("rb") as stream:
            actual = hashlib.file_digest(
                stream, lambda: hashlib.new(algorithm, usedforsecurity=False)
            )
        if actual.hexdigest() != expected:
            raise ValueError(f"{algorithm} checksum mismatch for {source}.")
    if source != path:
        source.replace(path)
    return path


def save(source: str, comparisons: Iterable[Comparison]) -> None:
    """Finish collection before replacing any previously completed table."""
    rows = list(comparisons)
    POPULATIONS.mkdir(parents=True, exist_ok=True)
    path = POPULATIONS / f"{source}.csv"
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(Comparison._fields)
        writer.writerows(rows)
    print(f"{path} · {len(rows)} comparisons")


def populations() -> Iterator[Comparison]:
    seen = set()
    groups = set()
    for source in ("openml", "wmt", "arena"):
        path = POPULATIONS / f"{source}.csv"
        with path.open(newline="") as stream:
            for row in csv.DictReader(stream):
                case = Comparison(
                    row["group"],
                    row["source"],
                    row["incumbent"],
                    row["challenger"],
                    int(row["total"]),
                    int(row["wins"]),
                    int(row["ties"]),
                    int(row["losses"]),
                )
                key = case.group, case.source, case.incumbent, case.challenger
                if (
                    key in seen
                    or min(case.wins, case.ties, case.losses) < 0
                    or case.eligible > case.total
                    or case.total <= 0
                ):
                    raise ValueError(
                        f"Duplicate or inconsistent comparison in {path}: {key}"
                    )
                seen.add(key)
                if GROUPS[case.group].unit == "score" and not case.eligible:
                    print(f"Excluded {key} · no jointly scored segments")
                    continue
                groups.add(case.group)
                yield case
    if missing := GROUPS.keys() - groups:
        raise ValueError(f"No usable comparisons for {sorted(missing)}.")


def decimal(value: Fraction) -> float:
    """Keep strictly interior probabilities distinct from zero and one."""
    rounded = float(value)
    if rounded in (0.0, 1.0) and 0 < value < 1:
        return nextafter(rounded, 0.5)
    return rounded


def write(name: str, rows: list[dict]) -> None:
    """Keep rational arithmetic until the final export."""
    path = RUNS / f"{name}.csv"
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0])
        writer.writeheader()
        for row in rows:
            writer.writerow(
                {
                    k: decimal(v) if isinstance(v, Fraction) else v
                    for k, v in row.items()
                }
            )
    print(f"{path} · {len(rows)} rows")
