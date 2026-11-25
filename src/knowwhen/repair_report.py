"""Summarize audited repair evidence and render batch-risk and label-cost figures."""

from collections import defaultdict
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure

from knowwhen.artifacts import write_json
from knowwhen.protocol import CERTIFICATES, COVERAGES


def summarize_repairs(results):
    """Keep fitted-trial variation separate from conditional audit repetitions."""
    rows = []
    groups = defaultdict(list)
    for result in results:
        groups[result["dataset"], result["model"]].append(result)
    for (dataset, model), trials in sorted(groups.items()):
        for coverage in COVERAGES:
            policies = [trial["policies"][str(coverage)] for trial in trials]
            context = {
                "dataset": dataset,
                "model": model,
                "coverage": coverage,
                "trials": len(trials),
                "mean_baseline_risk": float(
                    np.mean([p["baseline_errors"] / p["accepted"] for p in policies])
                ),
                "mean_unguarded_delta": float(
                    np.mean(
                        [
                            (p["proposal_errors"] - p["baseline_errors"])
                            / p["accepted"]
                            for p in policies
                        ]
                    )
                ),
                "mean_disagreement_census_labels": float(
                    np.mean([2 * p["replacement_pairs"] for p in policies])
                ),
                "mean_batch_size": float(
                    np.mean([t["split_sizes"]["batch"] for t in trials])
                ),
                "mean_reference_labels": float(
                    np.mean([t["split_sizes"]["reference"] for t in trials])
                ),
                "mean_validation_labels": float(
                    np.mean([t["split_sizes"]["validation"] for t in trials])
                ),
            }
            rows.extend(
                context | _audit_summary(policies, matching, method)
                for matching in ("matched", "random")
                for method in CERTIFICATES
            )
    return rows


def _audit_summary(policies, matching, method):
    differences, labels = [], []
    approved, early, false, improving = [], [], [], []
    for policy in policies:
        gain = (policy["baseline_errors"] - policy["proposal_errors"]) / policy[
            "accepted"
        ]
        decisions = [
            record["decisions"][method]
            for record in policy["audit"]["records"]
            if record["matching"] == matching
        ]
        adoptions = [decision["approved"] for decision in decisions]
        differences.append(float(np.mean([-gain * adopted for adopted in adoptions])))
        labels.append(float(np.mean([2 * decision["pairs"] for decision in decisions])))
        approved.extend(adoptions)
        early.extend(
            d["approved"] and d["pairs"] < policy["replacement_pairs"]
            for d in decisions
        )
        if gain <= 0:
            false.extend(adoptions)
        else:
            improving.extend(adoptions)
    return {
        "matching": matching,
        "certificate": method,
        "mean_delta": float(np.mean(differences)),
        "paired_sd": float(np.std(differences, ddof=1)) if len(policies) > 1 else None,
        "mean_audit_labels": float(np.mean(labels)),
        "adoption_rate": float(np.mean(approved)),
        "early_certificate_rate": float(np.mean(early)),
        "false_adoptions": sum(false),
        "null_audits": len(false),
        "improving_adoption_rate": float(np.mean(improving)) if improving else None,
    }


def write_repair_report(manifest, results, output):
    """Write complete repair tables and a plot from already audited evidence."""
    rows = summarize_repairs(results)
    output = Path(output)
    output.mkdir(parents=True, exist_ok=False)
    for name, value in (("manifest", manifest), ("summary", rows)):
        write_json(output / f"{name}.json", value)
    lines = [
        "# Coverage-preserving batch repair",
        "",
        f"Replayed {len(results)} fitted trials. Within each batch, both policies "
        "accept equal counts. Negative risk differences favor repair.",
        "",
        "Unguarded risk always uses the proposal. Guarded risk uses the proposal "
        "only if the audit approves it. Audit labels count both endpoints of every "
        "queried pair, including unsuccessful audits. Fitting and selection use "
        "additional labels.",
        "",
        "Early certification means approval before every replacement pair has been "
        "queried. False / null counts false approvals and all audits of non-improving "
        "proposals. Audit repetitions vary the sample on a fixed batch. Split SD "
        "describes variation across overlapping fitted splits.",
        "",
        "| Dataset / model | Coverage | Matching | Certificate | Baseline risk | "
        "Unguarded delta | Guarded delta | Audit labels | Early cert. | False / null |",
        "| --- | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    lines.extend(
        f"| {row['dataset']} / {row['model']} | {row['coverage']:.0%} | "
        f"{row['matching']} | {row['certificate']} | {row['mean_baseline_risk']:.5f} | "
        f"{row['mean_unguarded_delta']:+.5f} | {row['mean_delta']:+.5f} | "
        f"{row['mean_audit_labels']:.1f} | {row['early_certificate_rate']:.1%} | "
        f"{row['false_adoptions']} / {row['null_audits']} |"
        for row in rows
    )
    lines.extend(["", "![Audit cost and retained gain](repair.png)", ""])
    (output / "README.md").write_text("\n".join(lines), encoding="utf-8")
    figure = Figure(figsize=(11, 4.2), layout="constrained")
    FigureCanvasAgg(figure)
    axes = figure.subplots(1, 2)
    for axis, coverage in zip(axes, COVERAGES, strict=True):
        for method, marker in zip(CERTIFICATES, ("o", "s", "^"), strict=True):
            selected = [
                r
                for r in rows
                if r["coverage"] == coverage
                and r["matching"] == "matched"
                and r["certificate"] == method
            ]
            axis.scatter(
                [r["mean_audit_labels"] / r["mean_batch_size"] for r in selected],
                [-r["mean_delta"] for r in selected],
                marker=marker,
                label=method,
                alpha=0.8,
            )
        axis.axhline(0, color="0.6", linewidth=0.8)
        axis.set(
            title=f"{coverage:.0%} acceptance",
            xlabel="Audit labels / batch size",
            ylabel="Mean batch risk reduction",
        )
        axis.legend(frameon=False)
    figure.savefig(output / "repair.png", dpi=160)
    return rows
