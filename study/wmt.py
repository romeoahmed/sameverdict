"""Pair adjacent WMT systems and compare MQM on matching segment positions."""

import tarfile
from collections import Counter, defaultdict
from collections.abc import Iterator
from math import isfinite
from pathlib import Path

from study import DATA, Comparison
from study.tables import download, save

ARCHIVE = "https://data.statmt.org/wmt26/mt-metrics-eval-v2.tgz"
LANGUAGES = {"wmt22": ("en-de", "en-ru", "zh-en"), "wmt23": ("en-de", "he-en", "zh-en")}
# MTME meta_info.py, in addition to the human systems in references/.
OUTLIERS = {
    ("wmt22", "en-de"): {"M2M100_1.2B-B4"},
    ("wmt23", "en-de"): {"synthetic_ref"},
    ("wmt23", "zh-en"): {"synthetic_ref"},
}


def pairs(
    group: str, language: str, scores: bytes, references: set[str], segments: int
) -> Iterator[Comparison]:
    """Index each system before removing missing observations."""
    values = defaultdict[str, list[float | None]](list)
    for line in scores.decode().splitlines():
        name, value = line.split()
        score = None if value == "None" else float(value)
        if score is not None and not isfinite(score):
            raise ValueError(f"Invalid MQM score for {name}.")
        values[name].append(score)
    if not references or any(len(v) != segments for v in values.values()):
        raise ValueError(
            f"Check references and segment alignment for {group}/{language}."
        )

    systems = sorted(
        values.keys() - references - OUTLIERS.get((group, language), set())
    )
    for old, new in zip(systems[::2], systems[1::2]):
        votes = Counter(
            (b > a) - (b < a)
            for a, b in zip(values[old], values[new], strict=True)
            if a is not None and b is not None
        )
        yield Comparison(
            group, language, old, new, segments, votes[1], votes[0], votes[-1]
        )


def comparisons(path: Path) -> Iterator[Comparison]:
    """Read both years in one streaming pass. Only reference names are needed."""
    files: dict[str, bytes] = {}
    with tarfile.open(path, "r|gz") as archive:
        for member in archive:
            name = member.name.removeprefix("mt-metrics-eval-v2/")
            year, _, part = name.partition("/")
            if year not in LANGUAGES or not member.isfile():
                continue
            if part.startswith("references/"):
                files[name] = b""
            elif part.endswith((".docs", ".mqm.seg.score")):
                stream = archive.extractfile(member)
                assert stream is not None
                with stream:
                    files[name] = stream.read()

    for year, languages in LANGUAGES.items():
        for language in languages:
            refs = {
                Path(name).stem.split(".")[-1]
                for name in files
                if name.startswith(f"{year}/references/{language}.")
            }
            yield from pairs(
                year,
                language,
                files[f"{year}/human-scores/{language}.mqm.seg.score"],
                refs,
                len(files[f"{year}/documents/{language}.docs"].splitlines()),
            )


if __name__ == "__main__":
    save("wmt", comparisons(download(DATA / "mtme.tgz", ARCHIVE)))
