"""Replay conditional binomial and KL tests on the saved matched audit orders."""

import argparse
import hashlib
from collections import defaultdict
from functools import cache
from pathlib import Path

import numpy as np

from knowwhen.artifacts import provenance, write_json
from knowwhen.evidence import audit_run
from knowwhen.protocol import REPAIR_PROTOCOL
from knowwhen.repair import CONDITIONAL_TAILS, replacement


def replay_order(change, errors, order, looks, alpha, tails):
    """Read new pairs once and stop each comparator at its first passing look."""
    first_pass = {}
    start = positive = negative = 0
    for count in looks:
        queried = order[start:count]
        outgoing = errors[change.outgoing[queried]]
        incoming = errors[change.incoming[queried]]
        positive += int(np.count_nonzero(outgoing > incoming))
        negative += int(np.count_nonzero(outgoing < incoming))
        for name, tail in tails.items():
            if name in first_pass:
                continue
            passed = (
                positive > negative
                if count == len(order)
                else tail(positive, negative) <= alpha
            )
            if passed:
                first_pass[name] = count
        if len(first_pass) == len(tails):
            break
        start = count
    return {
        name: {"approved": name in first_pass, "pairs": first_pass.get(name, looks[-1])}
        for name in tails
    }


def compare_trial(path, trial):
    """Use the saved matched pair order and stop at the first conditional pass."""
    tails = {name: cache(tail) for name, tail in CONDITIONAL_TAILS.items()}
    records = []
    with np.load(path.with_name("predictions.npz"), allow_pickle=False) as arrays:
        errors = arrays["batch_errors"]
        scores = arrays["batch_scores"]
        tie_order = arrays["batch_ties"]
        selected = trial["selected_specs"]
        for coverage, policy in trial["policies"].items():
            choice = policy["choice"]
            change = replacement(
                scores[selected.index(choice["baseline"])],
                scores[selected.index(choice["proposal"])],
                count=policy["accepted"],
                tie_order=tie_order,
                limit=int(choice["cap"] * len(errors)),
            )
            size = len(change.outgoing)
            audit = policy["audit"]
            originals = [r for r in audit["records"] if r["matching"] == "matched"]
            for order, original in zip(
                arrays[f"orders_{coverage}"], originals, strict=True
            ):
                decisions = replay_order(
                    change,
                    errors,
                    order,
                    audit["looks"],
                    audit["alpha_per_look"],
                    tails,
                )
                records.append(
                    {
                        "dataset": trial["dataset"],
                        "model": trial["model"],
                        "seed": trial["seed"],
                        "coverage": float(coverage),
                        "repetition": original["repetition"],
                        "population_pairs": size,
                        "gain": policy["baseline_errors"] - policy["proposal_errors"],
                        "accepted": policy["accepted"],
                        "decisions": original["decisions"] | decisions,
                    }
                )
    return records


def summarize(records):
    """Bound mean label savings conditional on the fitted batches."""
    groups = defaultdict(list)
    for row in records:
        groups[row["dataset"], row["model"], row["coverage"]].append(row)
    summary = []
    for (dataset, model, coverage), group in sorted(groups.items()):
        size = np.array([r["population_pairs"] for r in group])
        gain = np.array([r["gain"] for r in group])
        risk_delta = -gain / [r["accepted"] for r in group]
        paired = np.array([r["decisions"]["paired"]["pairs"] for r in group])
        radius = np.sqrt(
            np.sum((2 * size) ** 2) * np.log(2 / 0.05) / (2 * len(group) ** 2)
        )
        for method in group[0]["decisions"]:
            decisions = [r["decisions"][method] for r in group]
            pairs = np.array([d["pairs"] for d in decisions])
            approved = np.array([d["approved"] for d in decisions])
            row = {
                "dataset": dataset,
                "model": model,
                "coverage": coverage,
                "method": method,
                "mean_labels": float(np.mean(2 * pairs)),
                "mean_risk_delta": float(np.mean(risk_delta * approved)),
                "early_rate": float(np.mean(approved & (pairs < size))),
                "false_adoptions": int(np.count_nonzero(approved & (gain <= 0))),
                "null_audits": int(np.count_nonzero(gain <= 0)),
            }
            if method in CONDITIONAL_TAILS:
                savings = float(np.mean(2 * (pairs - paired)))
                row["mean_labels_saved_by_paired"] = savings
                row["conditional_mc_hoeffding_interval"] = [
                    max(0.0, savings - radius),
                    savings + radius,
                ]
            summary.append(row)
    return summary


def main():
    """Audit source evidence and write the supplemental comparison separately."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("Choose a fresh output directory.")
    manifest, trials, paths = audit_run(args.source)
    if manifest["protocol"] != REPAIR_PROTOCOL:
        parser.error("The comparator needs a paired-repair-v1 run.")
    records = [
        record
        for path, trial in zip(paths, trials, strict=True)
        for record in compare_trial(path, trial)
    ]
    args.output.mkdir(parents=True, exist_ok=False)
    evidence = {
        "protocol": "paired-conditional-supplement-v2",
        "source_manifest_sha256": hashlib.sha256(
            (args.source / "manifest.json").read_bytes()
        ).hexdigest(),
        "records": records,
        **provenance(script=__file__),
    }
    write_json(args.output / "comparison.json", evidence)
    write_json(args.output / "summary.json", summarize(records))
    print(f"Replayed {len(trials)} trials and {len(records)} matched audits.")


if __name__ == "__main__":
    main()
