"""Replay a closer conditional comparator on already frozen repair proposals."""

import argparse
import hashlib
from pathlib import Path

import numpy as np

from knowwhen.artifacts import provenance, write_json
from knowwhen.evidence import audit_run
from knowwhen.protocol import REPAIR_PROTOCOL
from knowwhen.repair import binomial_pvalue, conditional_pvalue, replacement


def compare_trial(path, trial):
    """Use the saved matched pair order and stop at the first conditional pass."""
    records = []
    with np.load(path.with_name("predictions.npz"), allow_pickle=False) as arrays:
        for coverage, policy in trial["policies"].items():
            choice = policy["choice"]
            selected = trial["selected_specs"]
            change = replacement(
                arrays["batch_scores"][selected.index(choice["baseline"])],
                arrays["batch_scores"][selected.index(choice["proposal"])],
                count=policy["accepted"],
                tie_order=arrays["batch_ties"],
                limit=int(choice["cap"] * len(arrays["batch"])),
            )
            size = len(change.outgoing)
            audit = policy["audit"]
            originals = [r for r in audit["records"] if r["matching"] == "matched"]
            for order, original in zip(
                arrays[f"orders_{coverage}"], originals, strict=True
            ):
                decisions = {}
                for method, pvalue in (
                    ("conditional", conditional_pvalue),
                    ("binomial", binomial_pvalue),
                ):
                    approved, count = False, 0
                    for count in audit["looks"]:
                        outgoing = arrays["batch_errors"][
                            change.outgoing[order[:count]]
                        ]
                        incoming = arrays["batch_errors"][
                            change.incoming[order[:count]]
                        ]
                        positive = int(np.sum((outgoing == 1) & (incoming == 0)))
                        negative = int(np.sum((outgoing == 0) & (incoming == 1)))
                        approved = (
                            positive > negative
                            if count == size
                            else pvalue(positive, negative) <= audit["alpha_per_look"]
                        )
                        if approved:
                            break
                    decisions[method] = {"approved": approved, "pairs": count}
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
        "source_manifest": manifest,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "records": records,
        **provenance(),
    }
    write_json(args.output / "comparison.json", evidence)
    summary = []
    settings = sorted({(r["dataset"], r["model"], r["coverage"]) for r in records})
    for dataset, model, coverage in settings:
        group = [
            r
            for r in records
            if (r["dataset"], r["model"], r["coverage"]) == (dataset, model, coverage)
        ]
        for method in group[0]["decisions"]:
            decisions = [r["decisions"][method] for r in group]
            summary.append(
                {
                    "dataset": dataset,
                    "model": model,
                    "coverage": coverage,
                    "method": method,
                    "mean_labels": float(np.mean([2 * d["pairs"] for d in decisions])),
                    "mean_risk_delta": float(
                        np.mean(
                            [
                                -r["gain"] / r["accepted"] * d["approved"]
                                for r, d in zip(group, decisions, strict=True)
                            ]
                        )
                    ),
                    "early_rate": float(
                        np.mean(
                            [
                                d["approved"] and d["pairs"] < r["population_pairs"]
                                for r, d in zip(group, decisions, strict=True)
                            ]
                        )
                    ),
                    "false_adoptions": sum(
                        d["approved"] and r["gain"] <= 0
                        for r, d in zip(group, decisions, strict=True)
                    ),
                    "null_audits": sum(r["gain"] <= 0 for r in group),
                }
            )
            if method in {"conditional", "binomial"}:
                savings = [
                    2 * (d["pairs"] - r["decisions"]["paired"]["pairs"])
                    for r, d in zip(group, decisions, strict=True)
                ]
                radius = np.sqrt(
                    sum((2 * r["population_pairs"]) ** 2 for r in group)
                    * np.log(2 / 0.05)
                    / (2 * len(group) ** 2)
                )
                mean = float(np.mean(savings))
                summary[-1] |= {
                    "mean_labels_saved_by_paired": mean,
                    "conditional_mc_hoeffding_interval": [
                        max(0.0, float(mean - radius)),
                        float(mean + radius),
                    ],
                }
    write_json(args.output / "summary.json", summary)
    print(f"Replayed {len(trials)} trials and {len(records)} matched audits.")


if __name__ == "__main__":
    main()
