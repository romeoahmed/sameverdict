"""Canonical representations shared by screening, replay and publication."""

import csv
import json
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from hashlib import file_digest
from pathlib import Path
from typing import Any

type Record = dict[str, Any]
RANKS = 512
PUBLISHED = Path("docs/results")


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


def write_rows(path: Path, rows: Iterable[dict]) -> None:
    """Write a nonempty study table with its first row's column order."""
    iterator = iter(rows)
    first = next(iterator)
    with path.open("w", newline="", encoding="utf8") as file:
        writer = csv.DictWriter(file, first.keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerow(first)
        writer.writerows(iterator)


@dataclass(frozen=True, slots=True, order=True)
class Candidate:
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
