"""Summarize audited repair evidence and render batch-risk and label-cost figures."""

from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure

from knowwhen.artifacts import write_json
from knowwhen.protocol import CERTIFICATES, COVERAGES


def summarize_repairs(results):
    """Keep fitted-trial variation separate from conditional audit repetitions."""
    rows = []
    settings = sorted({(result["dataset"], result["model"]) for result in results})
    for dataset, model in settings:
        trials = [r for r in results if (r["dataset"], r["model"]) == (dataset, model)]
        for coverage in COVERAGES:
            policies = [trial["policies"][str(coverage)] for trial in trials]
            for matching in ("matched", "random"):
                for method in CERTIFICATES:
                    differences, labels, approved, early, false, improving = (
                        [],
                        [],
                        [],
                        [],
                        [],
                        [],
                    )
                    for policy in policies:
                        gain = (
                            policy["baseline_errors"] - policy["proposal_errors"]
                        ) / policy["accepted"]
                        audit = [
                            record["decisions"][method]
                            for record in policy["audit"]["records"]
                            if record["matching"] == matching
                        ]
                        differences.append(
                            float(np.mean([-gain * item["approved"] for item in audit]))
                        )
                        labels.append(
                            float(np.mean([2 * item["pairs"] for item in audit]))
                        )
                        approved.extend(item["approved"] for item in audit)
                        early.extend(
                            item["approved"]
                            and item["pairs"] < policy["replacement_pairs"]
                            for item in audit
                        )
                        if gain <= 0:
                            false.extend(item["approved"] for item in audit)
                        else:
                            improving.extend(item["approved"] for item in audit)
                    rows.append(
                        {
                            "dataset": dataset,
                            "model": model,
                            "coverage": coverage,
                            "matching": matching,
                            "certificate": method,
                            "trials": len(trials),
                            "mean_baseline_risk": float(
                                np.mean(
                                    [
                                        p["baseline_errors"] / p["accepted"]
                                        for p in policies
                                    ]
                                )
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
                            "mean_delta": float(np.mean(differences)),
                            "paired_sd": float(np.std(differences, ddof=1))
                            if len(trials) > 1
                            else None,
                            "mean_audit_labels": float(np.mean(labels)),
                            "adoption_rate": float(np.mean(approved)),
                            "early_certificate_rate": float(np.mean(early)),
                            "false_adoptions": int(sum(false)),
                            "null_audits": len(false),
                            "improving_adoption_rate": float(np.mean(improving))
                            if improving
                            else None,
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
                                np.mean(
                                    [t["split_sizes"]["validation"] for t in trials]
                                )
                            ),
                        }
                    )
    return rows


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
        f"Replayed {len(results)} fitted trials. "
        "Risk differences are repair minus baseline; lower is better.",
        "Each method preserves the exact acceptance count in each fixed batch.",
        "The guarantee concerns that batch, over audit sampling; "
        "it is not future-population risk control.",
        "",
        "Reference and Validation labels train/select the proposals "
        "and are additional to audit labels.",
        "Repeated audits condition on a fitted trial; "
        "overlapping fitted splits are not independent evidence.",
        "No confidence interval is inferred from the across-split SD.",
        "An early certificate uses fewer labels than the full disagreement census.",
        "A census establishes the observed improvement exactly "
        "and is reported separately.",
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
