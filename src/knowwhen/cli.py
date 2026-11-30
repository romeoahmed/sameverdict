"""Fit selective-classification studies, audit saved trials, and rebuild reports."""

import argparse
from functools import partial
from pathlib import Path

from knowwhen import budget_protocol
from knowwhen.protocol import (
    DATASETS,
    EXTRA_DATASETS,
    MODELS,
    REPAIR_DATASETS,
    REPAIR_MODELS,
)


def main():
    """Run explicit experiment batches or rebuild a report from saved predictions."""
    parser = argparse.ArgumentParser(
        description="KnowWhen: local residual selective classification"
    )
    commands = parser.add_subparsers(dest="command", required=True)
    budget = commands.add_parser(
        "budget", help="Compare selection and retraining on the same label budget"
    )
    budget.add_argument("--dataset", choices=budget_protocol.DATASETS, default="digits")
    budget.add_argument(
        "--total", type=int, choices=budget_protocol.TOTALS, default=256
    )
    budget.add_argument(
        "--history-fraction",
        type=float,
        choices=budget_protocol.HISTORY_FRACTIONS,
        default=0.5,
    )
    budget.add_argument("--seed", type=int, default=9100)
    budget.add_argument("--output", type=Path, required=True)
    budget.add_argument(
        "--export-packet",
        action="store_true",
        help="Also save the inputs released to selection",
    )
    run = commands.add_parser("run", help="Fit classifiers and evaluate selectors")
    repair = commands.add_parser(
        "repair", help="Certify fixed-batch replacements at unchanged acceptance count"
    )
    for command, models, output in (
        (run, MODELS, "runs/main"),
        (repair, REPAIR_MODELS, "runs/repair"),
    ):
        command.add_argument(
            "--datasets",
            nargs="+",
            choices=DATASETS
            + EXTRA_DATASETS
            + (REPAIR_DATASETS if command is repair else ()),
            default=list(DATASETS),
        )
        command.add_argument(
            "--models", nargs="+", choices=models, default=list(models)
        )
        command.add_argument("--seeds", nargs="+", type=int, default=list(range(10)))
        command.add_argument("--output", type=Path, default=Path(output))
    run.add_argument(
        "--extended",
        action="store_true",
        help="Add exploratory locality controls and variance shrinkage",
    )
    repair.add_argument("--audit-repetitions", type=int, default=100)
    report = commands.add_parser("report", help="Summarize saved trial evidence")
    report.add_argument("source", type=Path)
    report.add_argument("--output", type=Path, default=Path("docs/results"))
    audit = commands.add_parser(
        "audit", help="Replay saved metrics and verify complete evidence"
    )
    audit.add_argument("source", type=Path)
    args = parser.parse_args()
    if args.command == "budget":
        from knowwhen.budget_comparison import run_condition

        config = budget_protocol.development_config(
            args.dataset, args.total, args.history_fraction, seed=args.seed
        )
        summary = run_condition(config, args.output, export_packet=args.export_packet)
        arms = summary["arms"]
        delta = (
            arms["fixed_selected"]["accepted_errors"]
            - arms["retrain_history"]["accepted_errors"]
        )
        print(f"{args.dataset}: selected minus retrained accepted errors {delta:+d}")
        return
    if args.command == "report":
        from knowwhen.report import build_report

        build_report(args.source, args.output)
        return
    if args.command == "audit":
        if (args.source / "trial/config.json").is_file() and not (
            args.source / "manifest.json"
        ).is_file():
            from knowwhen.budget_comparison import verify_condition

            verify_condition(args.source)
            print("Verified the budget trial and both retrained classifiers.")
            return
        from knowwhen.evidence import audit_run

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
    from knowwhen.data import load_dataset

    if args.command == "repair":
        from knowwhen.repair_study import run_repair_trial, write_repair_manifest

        if args.audit_repetitions < 1:
            parser.error("Audit repetitions must be positive.")
        write = partial(write_repair_manifest, repetitions=args.audit_repetitions)
        trial = partial(run_repair_trial, repetitions=args.audit_repetitions)
    else:
        from knowwhen.experiment import run_trial, write_manifest

        write = partial(write_manifest, extended=args.extended)
        trial = partial(run_trial, extended=args.extended)
    write(args.output, datasets=args.datasets, models=args.models, seeds=args.seeds)
    for name in args.datasets:
        dataset = load_dataset(name)
        for model in args.models:
            for seed in args.seeds:
                result = trial(dataset, model=model, seed=seed, output=args.output)
                if args.command == "repair":
                    outcome = "repair audit completed"
                else:
                    selectors = result["selectors"]
                    baseline = selectors["maximum_probability"]["test"]["aurc"]
                    corrected = selectors["residual"]["test"]["aurc"]
                    outcome = f"AURC {baseline:.5f} -> {corrected:.5f}"
                print(
                    f"{name}/{model}/{seed}: {outcome} "
                    f"({result['elapsed_seconds']:.1f}s)",
                    flush=True,
                )
