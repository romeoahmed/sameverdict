"""Compact secondary diagnostics for the frozen locality extension."""

from collections import defaultdict

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure

from knowwhen.metrics import generalized_auc

EXTENSION_METHODS = (
    "maximum_probability",
    "blend",
    "residual",
    "shrinkage",
    "confidence_residual",
    "shuffled_residual",
)


def _paired_counts(delta):
    wins = int((delta < -1e-12).sum())
    losses = int((delta > 1e-12).sum())
    return f"{wins}/{len(delta) - wins - losses}/{losses}"


def extension_report(results, paths, destination):
    """Replay secondary metrics and expose paired changes and sparse error counts."""
    grouped = defaultdict(list)
    error_counts = defaultdict(list)
    for result, path in zip(results, paths, strict=True):
        with np.load(path.with_name("predictions.npz"), allow_pickle=False) as arrays:
            test_errors = arrays["test_errors"]
            dataset, model = result["dataset"], result["model"]
            error_counts[dataset, model].append(
                (
                    np.count_nonzero(arrays["reference_errors"]),
                    np.count_nonzero(arrays["validation_errors"]),
                    np.count_nonzero(test_errors),
                )
            )
            for method in EXTENSION_METHODS:
                selected = result["selectors"][method]
                grouped[dataset, model, method].append(
                    {
                        "aurc": selected["test"]["aurc"],
                        "augrc": generalized_auc(test_errors, arrays[f"test_{method}"]),
                        "delta_residual": selected["test"]["aurc"]
                        - result["selectors"]["residual"]["test"]["aurc"],
                        "delta_base": selected["test"]["aurc"]
                        - result["selectors"]["maximum_probability"]["test"]["aurc"],
                        "strength": selected["parameters"].get("strength"),
                        "coverage_80": selected["policies"]["0.8"]["test"]["coverage"],
                        "risk_80": selected["policies"]["0.8"]["test"]["risk"],
                    }
                )
    lines = [
        "# Locality extension diagnostics",
        "",
        "Validation AURC selects the local score parameters. AUGRC is secondary.",
        "Win/tie/loss counts compare Test AURC on the same split. Absolute differences",
        "up to 1e-12 count as ties. SD describes variation across overlapping splits.",
        "",
        (
            "| Dataset | Model | Method | AURC | AUGRC | Delta vs residual ± SD | "
            "W/T/L vs residual | W/T/L vs maximum probability | "
            "Test coverage at 80% budget | Test risk | "
            "Zero-strength trials |"
        ),
        "| --- | --- | --- | ---: | ---: | ---: | --- | --- | ---: | ---: | ---: |",
    ]
    for (dataset, model, method), trials in sorted(grouped.items()):
        delta = np.array([t["delta_residual"] for t in trials])
        sd = f"{delta.std(ddof=1):.5f}" if len(delta) > 1 else "undefined"
        base = np.array([t["delta_base"] for t in trials])
        risks = [t["risk_80"] for t in trials if t["risk_80"] is not None]
        risk = f"{np.mean(risks):.5f}" if risks else "undefined"
        zero = sum(t["strength"] == 0 for t in trials)
        lines.append(
            f"| {dataset} | {model} | {method} | "
            f"{np.mean([t['aurc'] for t in trials]):.5f} | "
            f"{np.mean([t['augrc'] for t in trials]):.5f} | "
            f"{delta.mean():+.5f} ± {sd} | "
            f"{_paired_counts(delta)} | {_paired_counts(base)} | "
            f"{np.mean([t['coverage_80'] for t in trials]):.5f} | "
            f"{risk} ({len(risks)}/{len(trials)}) | "
            f"{zero if method != 'maximum_probability' else 'n/a'} |"
        )
    lines += [
        "",
        "## Observed error counts",
        "",
        "Min-max across splits; counts are shared across selectors.",
        "",
        "| Dataset | Model | Reference | Validation | Test |",
        "| --- | --- | --- | --- | --- |",
    ]
    for (dataset, model), trials in sorted(error_counts.items()):
        ranges = [
            f"{min(counts)}-{max(counts)}" for counts in zip(*trials, strict=True)
        ]
        lines.append(f"| {dataset} | {model} | " + " | ".join(ranges) + " |")
    lines += ["", "![Paired locality comparisons](locality.png)"]
    (destination / "diagnostics.md").write_text(
        "\n".join(lines) + "\n", encoding="utf-8"
    )
    _comparison_figure(grouped, destination)


def _comparison_figure(grouped, destination):
    figure = Figure(figsize=(12, 6), layout="constrained")
    FigureCanvasAgg(figure)
    axes = figure.subplots(1, 2)
    groups = sorted({(d, m) for d, m, _ in grouped})
    methods = ("residual", "shrinkage", "blend", "confidence_residual")
    offsets = np.linspace(-0.27, 0.27, len(methods))
    for axis, key, title in zip(
        axes,
        ("delta_base", "delta_residual"),
        ("AURC change vs maximum probability", "AURC change vs original residual"),
        strict=True,
    ):
        for method, offset in zip(methods, offsets, strict=True):
            means = [
                np.mean([t[key] for t in grouped[d, m, method]]) for d, m in groups
            ]
            axis.scatter(means, np.arange(len(groups)) + offset, label=method, s=24)
        axis.axvline(0, color="black", linewidth=0.8)
        axis.set(
            yticks=np.arange(len(groups)),
            yticklabels=[f"{d} / {m}" for d, m in groups],
            xlabel="Mean paired difference (negative is better)",
            title=title,
        )
        axis.invert_yaxis()
        axis.grid(axis="x", alpha=0.2)
    axes[0].legend(fontsize=8, loc="lower left")
    figure.savefig(destination / "locality.png", dpi=170)
