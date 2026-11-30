"""Run the two development datasets and regenerate their verified comparison table."""

import argparse
from itertools import product
from pathlib import Path

from knowwhen.artifacts import write_json
from knowwhen.budget_comparison import run_condition, verify_condition
from knowwhen.budget_protocol import (
    DATASETS,
    HISTORY_FRACTIONS,
    TOTALS,
    development_config,
    read_config,
    read_plan,
)


def configurations():
    """Yield all handoff allocations and the separately specified sensitivity series."""
    for dataset in DATASETS:
        for total, fraction in product(TOTALS, HISTORY_FRACTIONS):
            name = f"{dataset}_{total}_{int(fraction * 100)}"
            yield name, development_config(dataset, total, fraction)
            if (total, fraction) == (256, 0.5):
                for seed in range(9200, 9250, 10):
                    yield (
                        f"{name}_s{seed}",
                        development_config(dataset, total, fraction, seed=seed),
                    )


def run_batch(root, *, report, verify_only):
    """Write all conditions at fresh paths and independently replay each result."""
    if report.exists():
        raise FileExistsError(report)
    if not verify_only:
        root.mkdir(parents=True, exist_ok=False)
    rows = []
    for name, config in configurations():
        cache = root / "caches" / f"{config['dataset']}_{config['split_seed']}"
        trial = root / name / "trial"
        if not verify_only:
            run_condition(config, root / name, cache=cache)
        if read_config(trial / "config.json") != config:
            raise ValueError(f"Unexpected configuration: {name}.")
        summary = verify_condition(root / name)
        plan = read_plan(trial / "plan.json")
        rows.append(
            {
                "case": name,
                "selected_candidate": plan["selected_candidate"]["method"],
                "validation_errors": plan["validation_errors"],
                "pairs": len(plan["outgoing_ids"]),
                **summary,
            }
        )
        print(f"Verified {name}", flush=True)
    report.mkdir(parents=True, exist_ok=False)
    write_json(report / "trials.json", rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    run_batch(args.root, report=args.report, verify_only=args.verify_only)
