"""Recount one saved exchange-size case or all 20 cases from source labels."""

import argparse
import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import mean

import numpy as np
from budget_comparison_study import study_cases

from knowwhen.artifacts import read_json
from knowwhen.budget_protocol import (
    COVERAGE,
    EXCHANGE_DATASETS,
    EXCHANGE_SIZE,
    acceptance_sets,
    allocation,
    validate_config,
)
from knowwhen.data import load_dataset


def recount(case, config, source_labels):
    """Apply the recorded decisions to the frozen IDs and count each model's errors."""
    validate_config(config)
    if config["protocol"] != EXCHANGE_SIZE:
        raise ValueError(f"Expected exchange-size evidence in {case}.")
    plan = read_json(case / "plan.json")
    row = {"dataset": config["dataset"], "split": config["split_seed"]}
    with np.load(case / "predictions.npz", allow_pickle=False) as saved:
        ids = saved["deployment_ids"]
        deployment = set(ids.tolist())
        if (
            len(deployment) != len(ids)
            or ids.min() < 0
            or ids.max() >= len(source_labels)
        ):
            raise ValueError(f"Invalid Deployment IDs in {case}.")
        labels = source_labels[ids]
        count = max(1, int(COVERAGE * len(ids)))
        fixed = saved["fixed_probabilities"].argmax(axis=1)
        wrong = set(ids[fixed != labels].tolist())
        row.update(
            accepted=count,
            history=len(plan["history_ids"]),
            validation=len(plan["validation_ids"]),
            baseline=len(wrong.intersection(plan["baseline_ids"])),
        )
        for model in ("retrain_history", "retrain_history_validation"):
            accepted = saved[f"{model}_accepted"]
            if (
                accepted.dtype != bool
                or accepted.shape != ids.shape
                or accepted.sum() != count
            ):
                raise ValueError(f"Invalid {model} acceptance in {case}.")
            predicted = saved[f"{model}_probabilities"].argmax(axis=1)
            row[model] = int(np.count_nonzero(predicted[accepted] != labels[accepted]))

    cap = allocation(config)["audit"] // 2
    capped = {
        "baseline_ids": plan["baseline_ids"],
        "outgoing_ids": plan["outgoing_ids"][-cap:],
        "incoming_ids": plan["incoming_ids"][:cap],
    }
    for name, path, proposal in (
        ("unrestricted", case, plan),
        ("capped", case / "capped", capped),
    ):
        baseline, proposed = acceptance_sets(proposal)
        if len(baseline) != count or not (baseline | proposed) <= deployment:
            raise ValueError(f"Invalid {name} acceptance in {case}.")
        decision = read_json(path / "decision.json")
        final = proposed if decision["approved"] else baseline
        purchases = read_json(path / "queries.json")
        cost = sum(len(event["labels"]) for event in purchases)
        if cost != decision["audit_labels"]:
            raise ValueError(f"Ledger and decision costs differ in {path}.")
        row[f"{name}_pairs"] = len(proposed - baseline)
        row[f"{name}_proposed"] = len(wrong & proposed)
        row[f"{name}_final"] = len(wrong & final)
        row[f"{name}_audit_labels"] = cost
    row["difference"] = row["capped_final"] - row["unrestricted_final"]
    return row


def print_rows(rows):
    """Write a table with its column names."""
    writer = csv.DictWriter(sys.stdout, fieldnames=rows[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


def report(path):
    """Show the per-split counts and the five-split means for a complete study."""
    if (path / "config.json").is_file():
        config = read_json(path / "config.json")
        print_rows([recount(path, config, load_dataset(config["dataset"]).labels)])
        return

    labels = {name: load_dataset(name).labels for name in EXCHANGE_DATASETS}
    groups = defaultdict(list)
    for dataset, _, cases in study_cases(path, exchange_size=True):
        for case, config in cases.items():
            if read_json(case / "config.json") != config:
                raise ValueError(f"Unexpected condition in {case}.")
            groups[dataset].append(recount(case, config, labels[dataset]))
    print_rows([row for group in groups.values() for row in group])
    means = []
    for dataset, group in groups.items():
        summary = {
            "dataset": dataset,
            "splits": len(group),
            "splits_with_exchange": sum(row["unrestricted_pairs"] > 0 for row in group),
        }
        for key in ("difference", "unrestricted_audit_labels", "capped_audit_labels"):
            summary[f"mean_{key}"] = mean(row[key] for row in group)
        means.append(summary)
    print()
    print_rows(means)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "path", type=Path, help="Case directory or exchange-size study root"
    )
    report(parser.parse_args().path)
