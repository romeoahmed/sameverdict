"""Run one prespecified study track or recompute results from the four handoffs."""

import argparse
import json
import subprocess
from pathlib import Path

from benchmarks.study.cc18 import classification
from benchmarks.study.replay import replay
from benchmarks.study.report import report
from benchmarks.study.sources import LANGUAGES, TASKS, TRACKS, translation, wmt_files


def collect(track: str, revision: str) -> None:
    path = Path(f"data/{track}.unavailable.json")
    missing = json.loads(path.read_bytes()) if path.exists() else {}
    if set(missing) - set(map(str, TRACKS[track])) or not all(missing.values()):
        raise ValueError(f"Use registered source keys and give reasons in {path}.")

    # Prepare the entire track before comparing any held-out outcomes.
    sources = {key: {"unavailable": reason} for key, reason in missing.items()}
    files = (
        wmt_files(track)
        if track in LANGUAGES and len(missing) < len(TRACKS[track])
        else {}
    )
    frames = {}
    for source in TRACKS[track]:
        key = str(source)
        if key in missing:
            continue
        print(f"Preparing {track} / {key}", flush=True)
        if isinstance(source, int):
            sources[key], frames[key] = classification(
                Path("data/cc18") / key, source, TASKS[track][source]
            )
        else:
            sources[key], frames[key] = translation(files, track, key)

    receipts = {}
    for key, cases in frames.items():
        sources[key]["cases"] = []
        receipts[key] = []
        for case in cases:
            result, records = replay(case, 2 if track in LANGUAGES else 1)
            sources[key]["cases"].append(result)
            receipts[key].append(records)

    folder = Path("runs")
    folder.mkdir(exist_ok=True)
    Path(f"data/{track}-receipts.json").write_text(json.dumps(receipts))
    handoff = folder / f"{track}.json"
    payload = {"revision": revision, "track": track, "sources": sources}
    handoff.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"Verified {sum(map(len, frames.values()))} cases from {len(frames)}/{len(TRACKS[track])} sources."
    )
    print(f"Share only {handoff}.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=(*TRACKS, "report"))
    args = parser.parse_args()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if args.task == "report":
        report(revision)
    else:
        collect(args.task, revision)


if __name__ == "__main__":
    main()
