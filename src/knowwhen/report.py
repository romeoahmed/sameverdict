"""Rebuild compact tables and publication figures from saved trial evidence."""

from collections import defaultdict
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure

from knowwhen.artifacts import read_json, write_json
from knowwhen.diagnostics import extension_report
from knowwhen.evidence import audit_run
from knowwhen.metrics import acceptance_mask, risk_coverage_curve
from knowwhen.protocol import REPAIR_PROTOCOL
from knowwhen.repair_report import write_repair_report

DISPLAY_METHODS = (
    "maximum_probability",
    "temperature",
    "trust",
    "local_error",
    "blend",
    "residual",
)


def summarize(results):
    """Aggregate paired AURC differences without treating splits as independent."""
    grouped = defaultdict(list)
    for result in results:
        grouped[result["dataset"], result["model"]].append(result)
    rows = []
    for (dataset, model), trials in sorted(grouped.items()):
        for method in trials[0]["selectors"]:
            values = np.array(
                [trial["selectors"][method]["test"]["aurc"] for trial in trials]
            )
            baseline = np.array(
                [
                    trial["selectors"]["maximum_probability"]["test"]["aurc"]
                    for trial in trials
                ]
            )
            differences = values - baseline
            rows.append(
                {
                    "dataset": dataset,
                    "model": model,
                    "method": method,
                    "trials": len(trials),
                    "aurc_mean": float(values.mean()),
                    "paired_delta_mean": float(differences.mean()),
                    "paired_delta_sd": float(differences.std(ddof=1))
                    if len(trials) > 1
                    else None,
                    "wins": int((differences < -1e-12).sum()),
                    "ties": int((np.abs(differences) <= 1e-12).sum()),
                }
            )
    return rows


def _risk_figure(paths, destination):
    groups = defaultdict(list)
    for path in paths:
        result = read_json(path)
        groups[result["dataset"], result["model"]].append(path)
    figure = Figure(figsize=(11, 3.1 * ((len(groups) + 1) // 2)), layout="constrained")
    FigureCanvasAgg(figure)
    axes = figure.subplots((len(groups) + 1) // 2, 2, squeeze=False).ravel()
    for axis, ((dataset, model), trials) in zip(
        axes, sorted(groups.items()), strict=False
    ):
        risks = {method: [] for method in DISPLAY_METHODS}
        for path in trials:
            with np.load(
                path.with_name("predictions.npz"), allow_pickle=False
            ) as arrays:
                for method in DISPLAY_METHODS:
                    curve = risk_coverage_curve(
                        arrays["test_errors"], arrays[f"test_{method}"]
                    )
                    risks[method].append(curve.risk)
        for method, values in risks.items():
            axis.plot(
                curve.coverage, np.mean(values, axis=0), label=method.replace("_", " ")
            )
        axis.set(
            title=f"{dataset} / {model}",
            xlabel="Coverage",
            ylabel="Selective error rate",
        )
        axis.set_xlim(0, 1)
        axis.set_ylim(bottom=0)
        axis.grid(alpha=0.2)
    for axis in axes[len(groups) :]:
        axis.set_visible(False)
    axes[0].legend(fontsize=8)
    figure.savefig(destination / "risk-coverage.png", dpi=170)


def build_report(source: Path, destination: Path):
    """Audit a complete run and write English tables, JSON evidence, and PNG figures."""
    manifest, results, paths = audit_run(source)
    if manifest["protocol"] == REPAIR_PROTOCOL:
        return write_repair_report(manifest, results, destination)
    rows = summarize(results)
    destination.mkdir(parents=True, exist_ok=False)
    for name, evidence in (("manifest", manifest), ("trials", results)):
        write_json(destination / f"{name}.json", evidence)
    write_json(destination / "summary.json", rows)
    lines = [
        "# Experimental results",
        "",
        "Lower AURC is better. Delta is paired against maximum probability.",
        "SD describes variation across overlapping random splits, "
        "not an independent-sample confidence interval.",
        "All methods share a fixed classifier within each trial. "
        "These are empirical results, not risk guarantees.",
        "",
        "See [operating points and ablations](operating-points.md), "
        "[per-trial evidence](trials.json), and [run provenance](manifest.json).",
        "",
        "| Dataset | Model | Method | AURC | Paired delta ± SD | Wins / trials |",
        "| --- | --- | --- | ---: | ---: | ---: |",
    ]
    for row in rows:
        deviation = row["paired_delta_sd"]
        spread = f"{deviation:.5f}" if deviation is not None else "n/a"
        lines.append(
            f"| {row['dataset']} | {row['model']} | {row['method']} | "
            f"{row['aurc_mean']:.5f} | {row['paired_delta_mean']:+.5f} ± {spread} | "
            f"{row['wins']} / {row['trials']} |"
        )
    if manifest.get("extended", False):
        lines.extend(
            [
                "",
                "See [locality diagnostics](diagnostics.md) for extension results.",
            ]
        )
    lines.extend(
        [
            "",
            "![Risk-coverage curves](risk-coverage.png)",
            "",
            "## Recorded warnings",
            "",
        ]
    )
    recorded = sorted({warning for result in results for warning in result["warnings"]})
    lines.extend(f"- {warning}" for warning in recorded)
    if not recorded:
        lines.append("No fitting warnings were recorded.")
    (destination / "README.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    _risk_figure(paths, destination)
    _mechanism_figure(paths, destination)
    extension_report(results, paths, destination)
    _operating_tables(results, destination)
    return rows


def _operating_tables(results, destination):
    grouped = defaultdict(list)
    for result in results:
        grouped[result["dataset"], result["model"]].append(result)
    ranking = [
        "# Operating points and reference-budget ablations",
        "",
        "Values are means across seeds. Undefined values are omitted from means "
        "and their counts are shown for fixed-policy risk.",
        "",
        "## Retrospective ranking",
        "",
        "Risk uses the specified fraction of ranked Test examples. Error capture "
        "is the fraction of original errors removed by rejecting approximately 20%.",
        "",
        "| Dataset | Model | Method | Risk at 80% | Risk at 90% | "
        "Error capture at 20% rejection |",
        "| --- | --- | --- | ---: | ---: | ---: |",
    ]
    policies = [
        "",
        "## Frozen validation thresholds",
        "",
        "These are actual Test coverage and conditional error after selecting a "
        "threshold on Validation. Coverage is measured, not guaranteed.",
        "",
        "| Dataset | Model | Method | Validation budget | Test coverage | "
        "Test risk | Defined risks / trials |",
        "| --- | --- | --- | ---: | ---: | ---: | ---: |",
    ]
    ablations = [
        "",
        "## Reference-budget ablation",
        "",
        "AURC with independently validation-selected parameters at each nested budget.",
        "",
        "| Dataset | Model | Method | 25% Reference | 50% Reference | 100% Reference |",
        "| --- | --- | --- | ---: | ---: | ---: |",
    ]

    def average(values):
        defined = [value for value in values if value is not None]
        return f"{np.mean(defined):.5f}" if defined else "undefined"

    for (dataset, model), trials in sorted(grouped.items()):
        for method in ("maximum_probability", "residual", "blend"):
            selected = [trial["selectors"][method] for trial in trials]
            values = [
                average([trial["test"][key] for trial in selected])
                for key in ("risk_80", "risk_90", "error_capture_20")
            ]
            ranking.append(
                f"| {dataset} | {model} | {method} | " + " | ".join(values) + " |"
            )
            for coverage in ("0.8", "0.9"):
                outcomes = [trial["policies"][coverage]["test"] for trial in selected]
                coverage_mean = average([outcome["coverage"] for outcome in outcomes])
                risks = [outcome["risk"] for outcome in outcomes]
                count = sum(risk is not None for risk in risks)
                policies.append(
                    f"| {dataset} | {model} | {method} | {coverage} | "
                    f"{coverage_mean} | {average(risks)} | {count}/{len(trials)} |"
                )
        for method in ("residual", "local_error"):
            values = [
                average(
                    [
                        trial["selectors"][method + suffix]["test"]["aurc"]
                        for trial in trials
                    ]
                )
                for suffix in ("_25", "_50", "")
            ]
            ablations.append(
                f"| {dataset} | {model} | {method} | " + " | ".join(values) + " |"
            )
    (destination / "operating-points.md").write_text(
        "\n".join(ranking + policies + ablations) + "\n", encoding="utf-8"
    )


def _mechanism_figure(paths, destination):
    selected = [
        path for path in paths if path.parts[-4:-2] == ("local_noise", "logistic")
    ]
    if not selected:
        return
    path = min(selected, key=lambda item: int(item.parent.name))
    result = read_json(path)
    with np.load(path.with_name("predictions.npz")) as arrays:
        if "test_features" not in arrays:
            return
        points = arrays["test_features"]
        errors = arrays["test_errors"].astype(bool)
        base = arrays["test_maximum_probability"]
        corrected = arrays["test_residual"]
    figure = Figure(figsize=(12, 3.6), layout="constrained")
    FigureCanvasAgg(figure)
    axes = figure.subplots(1, 3)
    for axis, method, scores in zip(
        axes[:2], ("maximum_probability", "residual"), (base, corrected), strict=True
    ):
        policy = result["selectors"][method]["policies"]["0.8"]
        threshold = -np.inf if policy["reject_all"] else policy["threshold"]
        accepted = acceptance_mask(scores, threshold=threshold)
        for mask, color, marker, label in (
            (~accepted, "#cbd5e1", ".", "Rejected"),
            (accepted & ~errors, "#2563eb", ".", "Accepted, correct"),
            (accepted & errors, "#dc2626", "x", "Accepted, wrong"),
        ):
            axis.scatter(
                *points[mask].T, c=color, marker=marker, s=12, label=label, alpha=0.75
            )
        axis.set_title(method.replace("_", " "))
        axis.legend(fontsize=7, loc="lower left")
    correction = corrected - base
    limit = max(float(np.abs(correction).max()), 1e-12)
    scatter = axes[2].scatter(
        *points.T, c=correction, cmap="coolwarm", vmin=-limit, vmax=limit, s=12
    )
    axes[2].set_title("Local residual correction")
    figure.colorbar(scatter, ax=axes[2], label="Corrected score - original score")
    for axis in axes:
        axis.set(xlabel="Feature 1", ylabel="Feature 2", xlim=(-2, 2), ylim=(-2, 2))
        axis.axhline(0.5, color="black", linewidth=0.8, linestyle="--")
    figure.suptitle(
        f"Local-noise mechanism; seed {result['seed']}; validation coverage budget 80%"
    )
    figure.savefig(destination / "mechanism.png", dpi=170)
