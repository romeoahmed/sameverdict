"""Verify the oracle projection identity by midpoint quadrature and plot both errors."""

import argparse
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure


def plot_projection(output):
    """Check the mean squared errors on a balanced grid of groups and midpoints."""
    slopes = np.linspace(0, 0.15, 31)
    b = 0.12
    t = np.tile((np.arange(10_000) + 0.5) / 5_000 - 1, 2)
    z = np.repeat([-1, 1], 10_000)
    local = 0.25 + 0.08 * z
    residual = (0.25 + b * t) + 0.08 * z
    truth = local + slopes[:, None] * t
    local_mse = np.mean((local - truth) ** 2, axis=1)
    residual_mse = np.mean((residual - truth) ** 2, axis=1)
    difference = (b**2 - 2 * slopes * b) * np.mean(t**2)
    np.testing.assert_allclose(residual_mse - local_mse, difference, rtol=0, atol=1e-16)

    figure = Figure(figsize=(7, 4), layout="constrained")
    FigureCanvasAgg(figure)
    axis = figure.subplots()
    axis.plot(slopes, residual_mse, label="Oracle residual")
    axis.plot(slopes, local_mse, label="Oracle local error")
    axis.axvline(b / 2, color="black", linestyle="--", linewidth=0.8)
    axis.set(
        xlabel="True within-group slope a (reported slope b = 0.12)",
        ylabel="Squared error against conditional error probability",
        title="Keeping confidence resolution can help or hurt",
    )
    axis.legend()
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("xb") as stream:
        figure.savefig(stream, format="png", dpi=170)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output", type=Path, required=True, help="Write a new PNG file"
    )
    plot_projection(parser.parse_args().output)
