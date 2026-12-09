"""Acquire archives, screen features and record the prospective design seal."""

import argparse
from pathlib import Path

from .artifacts import digest, read
from .inputs import STATES, acquire, acs_file
from .screen import screen
from .seal import seal


def main() -> None:
    """Acquire, screen twice in fresh directories, then seal the matching and draws."""
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for name in ("acquire", "screen", "seal"):
        cmd = actions.add_parser(name)
        cmd.add_argument("data", type=Path)
        if name != "acquire":
            cmd.add_argument("output", type=Path)
        if name == "seal":
            cmd.add_argument("repeat", type=Path)
            cmd.add_argument("results", type=Path)
    args = parser.parse_args()
    if args.action == "acquire":
        acquire(args.data)
        return
    receipt = read(args.data / "sources.json")
    expected = {acs_file(s) for s in STATES} | {"gas.zip"}
    if set(receipt) != expected or any(
        digest(args.data / n) != receipt[n]["sha256"] for n in expected
    ):
        raise ValueError("Incomplete or mismatched acquisition receipt.")
    if args.action == "screen":
        screen(args.data, args.output)
    else:
        seal(args.output, args.repeat, args.results, receipt)


if __name__ == "__main__":
    main()
