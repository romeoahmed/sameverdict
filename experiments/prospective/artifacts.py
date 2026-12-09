"""Canonical representations shared by screening, replay and publication."""

import csv
import json
from collections.abc import Iterable, Sequence
from hashlib import file_digest
from pathlib import Path
from typing import Any

type Record = dict[str, Any]
RANKS = 512


def read(path: Path) -> Any:
    """Decode one stored JSON artifact."""
    return json.loads(path.read_bytes())


def compact(value: object) -> str:
    """Serialize a JSON value canonically, including SHAKE domains and hash keys."""
    return json.dumps(value, separators=(",", ":"), sort_keys=True, allow_nan=False)


def save(path: Path, value: object) -> None:
    """Write one canonical UTF-8 JSON record with its terminating LF."""
    path.write_text(compact(value) + "\n", encoding="utf8", newline="\n")


def digest(path: Path) -> str:
    """Hash a local artifact without interpreting its contents."""
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def read_rows(path: Path) -> list[dict[str, str]]:
    """Read a summary table in its stored order."""
    with path.open(newline="", encoding="utf8") as file:
        return list(csv.DictReader(file))


def write_rows(
    path: Path, rows: Iterable[dict], *, columns: Sequence[str] | None = None
) -> None:
    """Write an LF-terminated CSV, preserving the schema even for an empty screen."""
    iterator = iter(rows)
    first = next(iterator, None)
    if columns is None and first is None:
        raise ValueError(f"No rows or column names for {path}.")
    names = columns if columns is not None else tuple(first or ())
    with path.open("w", newline="", encoding="utf8") as file:
        writer = csv.DictWriter(file, names, lineterminator="\n")
        writer.writeheader()
        if first is not None:
            writer.writerow(first)
        writer.writerows(iterator)
