"""Reproduce the prospective study from its published design and raw archives."""

import argparse
import os
from pathlib import Path

from .audit import audit
from .inputs import acquire
from .results import summarize
from .reveal import prepare
from .screen import screen


def main() -> None:
    """Dispatch one stage of acquisition, screening, audit or replay."""
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for name, paths, help_text in (
        ("acquire", ("data",), "Download the study archives."),
        ("screen", ("data", "screen"), "Fit models and screen features."),
        ("reveal", ("data", "screen", "work"), "Check designs and decode outcomes."),
        ("audit", ("work",), "Record isolated purchases."),
        ("replay", ("work", "output"), "Verify saved purchases and decisions."),
        ("results", ("verified", "baseline", "output"), "Write the study tables."),
    ):
        cmd = actions.add_parser(name, help=help_text, description=help_text)
        for path in paths:
            cmd.add_argument(path, type=Path)
        if name in {"audit", "replay"}:
            cmd.add_argument("--jobs", type=int, default=os.process_cpu_count() or 1)
    args = parser.parse_args()
    match args.action:
        case "acquire":
            acquire(args.data)
        case "screen":
            screen(args.data, args.screen)
        case "reveal":
            prepare(args.data, args.screen, args.work)
        case "audit":
            audit(args.work, args.jobs)
        case "replay":
            audit(args.work, args.jobs, replay_to=args.output)
        case "results":
            summarize(args.verified, args.baseline, args.output)


if __name__ == "__main__":
    main()
