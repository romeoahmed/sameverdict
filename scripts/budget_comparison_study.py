"""Reproduce the development grid and report each policy's accepted errors."""

import argparse
from itertools import product
from pathlib import Path

from knowwhen.artifacts import read_json
from knowwhen.budget_comparison import run_condition, verify_condition
from knowwhen.budget_protocol import (
    DATASETS,
    HISTORY_FRACTIONS,
    TOTALS,
    development_config,
)
from knowwhen.budget_study import fit_split

ARMS = (
    "fixed_baseline",
    "fixed_selected",
    "retrain_history",
    "retrain_history_validation",
)
REPORT = (
    "# Selection or retraining at the same accepted count\n\n"
    "Each policy accepts {digits} Digits or {magic} MAGIC samples. "
    "The comparison charges each arm for the listed history labels and "
    "32 Validation labels. Only the fixed selector can spend the remaining "
    "budget on Deployment labels. Baseline, Selected and both refit columns "
    "count accepted errors before audit. Final counts the fixed policy's "
    "accepted errors after audit.\n\n"
    "| Dataset | Split | Budget | History | Selected rule | Baseline | Selected | "
    "History refit | Full refit | Final | Audit labels |\n"
    "| --- | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |\n"
)


def run_batch(root, *, report, verify_only):
    """Reuse the fixed fit across allocations within each dataset and split."""
    if report.exists():
        raise FileExistsError(report)
    if not verify_only:
        root.mkdir(parents=True, exist_ok=False)
    rows, coverage = [], {}
    for dataset, seed in product(DATASETS, (9100, 9200, 9210, 9220, 9230, 9240)):
        fitted = fit_split(dataset, seed)
        allocations = (
            product(TOTALS, HISTORY_FRACTIONS) if seed == 9100 else ((256, 0.5),)
        )
        for total, fraction in allocations:
            config = development_config(dataset, total, fraction, seed=seed)
            case = root / f"{dataset}_{seed}_{total}_{int(fraction * 100)}"
            if verify_only:
                if read_json(case / "config.json") != config:
                    raise ValueError(f"Unexpected condition in {case}.")
                summary = verify_condition(case, fitted=fitted)
            else:
                summary = run_condition(config, case, fitted=fitted)
            plan = read_json(case / "plan.json")
            decision = read_json(case / "decision.json")
            coverage[dataset] = (
                f"{summary['accepted']:,}/{summary['evaluation_labels']:,}"
            )
            row = (
                dataset,
                seed,
                total,
                len(plan["history_ids"]),
                plan["selected_candidate"]["method"],
                *(summary["arms"][arm]["accepted_errors"] for arm in ARMS),
                summary["final_errors"],
                decision["audit_labels"],
            )
            rows.append("| " + " | ".join(map(str, row)) + " |")
    report.parent.mkdir(parents=True, exist_ok=True)
    with report.open("x", encoding="utf-8") as stream:
        stream.write(REPORT.format(**coverage))
        stream.write("\n".join(rows) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument(
        "--report",
        required=True,
        type=Path,
        help="Write the comparison table to this Markdown file",
    )
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    run_batch(args.root, report=args.report, verify_only=args.verify_only)
