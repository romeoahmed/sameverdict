"""Reduce the pinned Arena release to one count per frequent model pair."""

import csv
from collections import Counter, defaultdict
from collections.abc import Iterator
from pathlib import Path

from study import DATA, Comparison
from study.tables import download, save

ARENA = "https://huggingface.co/datasets/lmarena-ai/arena-human-preference-55k"
REVISION = "18c298340948c0e7f7727399fd459cca6ce0ca6f"
MIN_BATTLES = 128
ARENA_SHA256 = "0692154aaf20fc6649090c3f49b6b5dd1e693a765ecb5f0856ae0da5946f5be2"


def battles(path: Path) -> Iterator[Comparison]:
    """A name defines the side independently of the randomly displayed position."""
    votes = defaultdict[tuple[str, str], Counter[int]](Counter)
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            a, b = row["model_a"], row["model_b"]
            if a == b:
                continue
            # Both model flags are zero on a tie in this release.
            sign = int(row["winner_model_b"]) - int(row["winner_model_a"])
            if a > b:
                a, b, sign = b, a, -sign
            votes[a, b][sign] += 1

    for (a, b), counts in sorted(votes.items()):
        n = counts.total()
        if n >= MIN_BATTLES:
            yield Comparison(
                "arena", "arena", a, b, n, counts[1], counts[0], counts[-1]
            )


if __name__ == "__main__":
    archive = download(
        DATA / "arena.csv",
        f"{ARENA}/resolve/{REVISION}/train.csv",
        checksum=("sha256", ARENA_SHA256),
    )
    save("arena", battles(archive))
