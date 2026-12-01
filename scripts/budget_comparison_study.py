"""Fit or verify a label-budget study and report accepted errors and audit costs."""

import argparse
from itertools import product
from pathlib import Path

from knowwhen.artifacts import read_json
from knowwhen.budget_comparison import run_condition, verify_condition
from knowwhen.budget_protocol import (
    DATASETS,
    EXCHANGE_DATASETS,
    EXCHANGE_SIZE,
    HISTORY_FRACTIONS,
    PROTOCOL,
    TOTALS,
    budget_config,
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


EXCHANGE_REPORT = (
    "# Exchange size at a fixed audit budget\n\n"
    "All policies accept {digits} Digits, {magic} MAGIC or {local_noise} synthetic "
    "examples. Validation gain counts accepted errors avoided among the 32 "
    "Validation labels. Each audit can spend 112 labels. The cap is 56 pairs. "
    "Paired entries give unrestricted / capped values, except for the last "
    "column, which gives "
    "history / full-packet refit errors. The difference is capped minus "
    "unrestricted final errors.\n\n"
    "| Dataset | Split | Rule | Validation gain | Baseline errors | "
    "Unrestricted pairs | Proposed errors | Final errors | Difference | "
    "Audit labels | Stop reason | Refit errors |\n"
    "| --- | ---: | --- | ---: | ---: | --- | --- | --- | ---: | --- | --- | --- |\n"
)


def exchange_row(case, summary, plan, decision):
    """Compare the paired results on one fixed batch."""
    capped = summary["capped"]
    capped_decision = read_json(case / "capped/decision.json")
    arms = summary["arms"]

    def pair(first, second):
        return f"{first} / {second}"

    return (
        plan["selected_candidate"]["method"],
        plan["validation_errors"][0] - min(plan["validation_errors"]),
        arms["fixed_baseline"]["accepted_errors"],
        len(plan["outgoing_ids"]),
        pair(arms["fixed_selected"]["accepted_errors"], capped["proposed_errors"]),
        pair(summary["final_errors"], capped["final_errors"]),
        capped["final_errors"] - summary["final_errors"],
        pair(decision["audit_labels"], capped_decision["audit_labels"]),
        pair(decision["stop_reason"], capped_decision["stop_reason"]),
        pair(*(arms[arm]["accepted_errors"] for arm in ARMS[2:])),
    )


def study_cases(root, exchange_size):
    """Map each frozen condition to its evidence directory in report order."""
    datasets = EXCHANGE_DATASETS if exchange_size else DATASETS
    seeds = (
        range(9300, 9350, 10) if exchange_size else (9100, 9200, 9210, 9220, 9230, 9240)
    )
    protocol = EXCHANGE_SIZE if exchange_size else PROTOCOL
    for dataset, seed in product(datasets, seeds):
        allocations = (
            product(TOTALS, HISTORY_FRACTIONS) if seed == 9100 else ((256, 0.5),)
        )
        cases = {}
        for total, fraction in allocations:
            path = root / f"{dataset}_{seed}_{total}_{int(fraction * 100)}"
            cases[path] = budget_config(
                dataset, total, fraction, seed=seed, protocol=protocol
            )
        yield dataset, seed, cases


def run_batch(root, *, report, verify_only, exchange_size=False):
    """Reuse the Train fit across allocations on the same split."""
    if report.exists():
        raise FileExistsError(report)
    splits = list(study_cases(root, exchange_size))
    if verify_only:
        actual = {path for path in root.iterdir() if path.is_dir()}
        expected = {path for _, _, cases in splits for path in cases}
        if actual != expected:
            raise ValueError(
                f"Missing or unexpected trial directories: {sorted(actual ^ expected)}"
            )
    else:
        root.mkdir(parents=True, exist_ok=False)
    rows, coverage = [], {}

    for dataset, seed, cases in splits:
        fitted = fit_split(dataset, seed)
        for case, config in cases.items():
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
                exchange_row(case, summary, plan, decision)
                if exchange_size
                else (
                    config["total_budget"],
                    len(plan["history_ids"]),
                    plan["selected_candidate"]["method"],
                    *(summary["arms"][arm]["accepted_errors"] for arm in ARMS),
                    summary["final_errors"],
                    decision["audit_labels"],
                )
            )
            rows.append("| " + " | ".join(map(str, (dataset, seed, *row))) + " |")
    report.parent.mkdir(parents=True, exist_ok=True)
    with report.open("x", encoding="utf-8") as stream:
        stream.write((EXCHANGE_REPORT if exchange_size else REPORT).format(**coverage))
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
    parser.add_argument(
        "--exchange-size",
        action="store_true",
        help="Compare full and affordable exchanges",
    )
    run_batch(**vars(parser.parse_args()))
