"""Conventional command-line entry points for experiments and reports."""

import argparse
from pathlib import Path

from knowwhen.data import DATASETS, EXTRA_DATASETS, load_dataset
from knowwhen.evidence import audit_run
from knowwhen.experiment import run_trial, write_manifest
from knowwhen.protocol import MODELS
from knowwhen.report import build_report


def main():
    """Run explicit experiment batches or rebuild a report from saved predictions."""
    parser = argparse.ArgumentParser(
        description="KnowWhen: local residual selective classification"
    )
    commands = parser.add_subparsers(dest="command", required=True)
    run = commands.add_parser("run", help="Fit classifiers and evaluate selectors")
    run.add_argument(
        "--datasets",
        nargs="+",
        choices=DATASETS + EXTRA_DATASETS,
        default=list(DATASETS),
    )
    run.add_argument(
        "--extended",
        action="store_true",
        help="Add exploratory locality controls and variance shrinkage",
    )
    run.add_argument("--models", nargs="+", choices=MODELS, default=list(MODELS))
    run.add_argument("--seeds", nargs="+", type=int, default=list(range(10)))
    run.add_argument("--output", type=Path, default=Path("runs/main"))
    report = commands.add_parser("report", help="Summarize saved trial evidence")
    report.add_argument("source", type=Path)
    report.add_argument("--output", type=Path, default=Path("docs/results"))
    audit = commands.add_parser(
        "audit", help="Replay saved metrics and verify complete evidence"
    )
    audit.add_argument("source", type=Path)
    args = parser.parse_args()
    if args.command == "report":
        build_report(args.source, args.output)
        return
    if args.command == "audit":
        _, results, _ = audit_run(args.source)
        print(f"Verified {len(results)} complete trials and all saved metrics.")
        return
    if len(args.datasets) != len(set(args.datasets)) or len(args.models) != len(
        set(args.models)
    ):
        parser.error("Datasets and models must not contain duplicates.")
    if len(args.seeds) != len(set(args.seeds)) or any(
        seed < 0 or seed >= 2**32 - 2 for seed in args.seeds
    ):
        parser.error("Seeds must be unique integers between 0 and 2**32 - 3.")
    if (args.output / "manifest.json").exists():
        parser.error(f"A run already exists at {args.output}; choose a fresh --output.")
    write_manifest(
        args.output,
        datasets=args.datasets,
        models=args.models,
        seeds=args.seeds,
        extended=args.extended,
    )
    for name in args.datasets:
        dataset = load_dataset(name)
        for model in args.models:
            for seed in args.seeds:
                result = run_trial(
                    dataset,
                    model=model,
                    seed=seed,
                    output=args.output,
                    extended=args.extended,
                )
                baseline = result["selectors"]["maximum_probability"]["test"]["aurc"]
                corrected = result["selectors"]["residual"]["test"]["aurc"]
                print(
                    f"{name}/{model}/{seed}: AURC {baseline:.5f} -> {corrected:.5f} "
                    f"({result['elapsed_seconds']:.1f}s)",
                    flush=True,
                )
