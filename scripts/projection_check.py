"""Numerically check an oracle projection identity, not a fitted benchmark."""

import argparse
import json
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure


def main():
    """Save a deterministic quadrature check of within-neighborhood resolution."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    # Balanced Z and midpoint T give exact zero means and finite-grid variance.
    t = np.tile((np.arange(10000) + 0.5) / 5000 - 1, 2)
    z = np.repeat([-1, 1], 10000)
    b = 0.12
    uncertainty = 0.25 + b * t
    local_error = 0.25 + 0.08 * z
    residual_score = uncertainty + 0.08 * z
    records = []
    for a in np.linspace(0, 0.15, 31):
        eta = local_error + a * t
        residual_mse = float(np.mean((residual_score - eta) ** 2))
        local_mse = float(np.mean((local_error - eta) ** 2))
        identity = float((b * b - 2 * a * b) * np.mean(t * t))
        np.testing.assert_allclose(residual_mse - local_mse, identity, atol=1e-16)
        records.append(
            {
                "a": float(a),
                "residual_mse": residual_mse,
                "local_mse": local_mse,
                "difference_identity": identity,
            }
        )
    evidence = {
        "purpose": "Post-experiment explanatory quadrature, not new empirical evidence",
        "points": len(t),
        "b": b,
        "crossing": b / 2,
        "records": records,
    }
    (args.output / "projection.json").write_text(
        json.dumps(evidence, indent=2, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    figure = Figure(figsize=(7, 4), layout="constrained")
    FigureCanvasAgg(figure)
    axis = figure.subplots()
    for key, label in (
        ("residual_mse", "Oracle residual"),
        ("local_mse", "Oracle local error"),
    ):
        axis.plot([r["a"] for r in records], [r[key] for r in records], label=label)
    axis.axvline(b / 2, color="black", linestyle="--", linewidth=0.8)
    axis.set(
        xlabel="True within-group slope a (reported slope b = 0.12)",
        ylabel="Squared error against conditional error probability",
        title="Keeping confidence resolution can help or hurt",
    )
    axis.legend()
    figure.savefig(args.output / "projection.png", dpi=170)
    print("Verified projection identity at 31 slopes; predicted crossing a = 0.06.")


if __name__ == "__main__":
    main()
