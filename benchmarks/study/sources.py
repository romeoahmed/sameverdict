"""Frozen source lists and a common interface for retrospective comparisons."""

import tarfile
from collections import defaultdict
from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from urllib.request import urlretrieve

from sameverdict import Disagreement, Pair

# OpenML task ID → dataset ID. The task supplies the target and split.
TASKS = {
    "binary": {43: 44, 3917: 1067, 9952: 1489, 9957: 1494, 10093: 1462, 146820: 40983},
    "multiclass": {6: 6, 28: 28, 2074: 182, 9960: 1497, 9985: 1475, 14969: 4538},
}
LANGUAGES = {"wmt22": ("en-de", "en-ru", "zh-en"), "wmt23": ("en-de", "he-en", "zh-en")}
TRACKS = {**TASKS, **LANGUAGES}

# MTME meta_info.py, in addition to the human systems in references/.
OUTLIERS = {
    ("wmt22", "en-de"): {"M2M100_1.2B-B4"},
    ("wmt23", "en-de"): {"synthetic_ref"},
    ("wmt23", "zh-en"): {"synthetic_ref"},
}


@dataclass(frozen=True)
class Case:
    """An ordered frame of eligible units and a deferred reader of their outcomes."""

    incumbent: str
    challenger: str
    total: int
    units: tuple[Disagreement[str] | Pair[str], ...]
    read: Callable[[], dict[str, str | float]]


def download(path: Path, url: str) -> Path:
    """Reuse complete inputs on retry."""
    if not path.exists():
        print(f"Downloading {path}", flush=True)
        path.parent.mkdir(parents=True, exist_ok=True)
        pending = path.with_suffix(path.suffix + ".part")
        urlretrieve(url, pending)
        pending.replace(path)
    return path


def wmt_files(track: str) -> dict[str, bytes]:
    """Stream the official archive once. Only reference names are needed."""
    path = download(
        Path("data/mtme.tgz"), "https://data.statmt.org/wmt26/mt-metrics-eval-v2.tgz"
    )
    prefix = f"mt-metrics-eval-v2/{track}/"
    files = {}
    with tarfile.open(path, "r|gz") as archive:
        for entry in archive:
            if not entry.isfile() or not entry.name.startswith(prefix):
                continue
            name = entry.name.removeprefix(prefix)
            if name.startswith("references/"):
                files[name] = b""
            elif name.endswith((".docs", ".mqm.seg.score")):
                stream = archive.extractfile(entry)
                assert stream is not None  # A regular file.
                with stream:
                    files[name] = stream.read()
    return files


def _pair(a: str, b: str, scores: dict[str, list[str]]) -> Case:
    units = tuple(
        Pair(f"{i}/a", f"{i}/b")
        for i, pair in enumerate(zip(scores[a], scores[b], strict=True))
        if "None" not in pair
    )

    def read() -> dict[str, str | float]:
        return {
            f"{i}/{side}": float(value)
            for side, system in (("a", a), ("b", b))
            for i, value in enumerate(scores[system])
            if value != "None"
        }

    return Case(a, b, len(scores[a]), units, read)


def translation(
    files: dict[str, bytes], track: str, language: str
) -> tuple[dict, list[Case]]:
    """Index each system before removing any missing scores."""
    raw = files[f"human-scores/{language}.mqm.seg.score"]
    segments = len(files[f"documents/{language}.docs"].splitlines())
    scores = defaultdict[str, list[str]](list)
    for line in raw.decode().splitlines():
        system, value = line.split()
        scores[system].append(value)
    if any(len(s) != segments for s in scores.values()):
        raise ValueError(f"MQM scores for {language} must align with source segments.")
    refs = {
        Path(name).stem.split(".")[-1]
        for name in files
        if name.startswith(f"references/{language}.")
    }
    if not refs:
        raise ValueError(f"Missing reference inventory for {language}.")
    excluded = refs | OUTLIERS.get((track, language), set())
    systems = sorted(scores.keys() - excluded)
    pairs = [_pair(a, b, scores) for a, b in zip(systems[::2], systems[1::2])]
    return {
        "scores_sha256": sha256(raw).hexdigest(),
        "segments": segments,
        "excluded": sorted(scores.keys() & excluded),
        "unpaired": systems[2 * len(pairs) :],
    }, pairs
