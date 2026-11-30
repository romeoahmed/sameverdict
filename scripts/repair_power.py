"""Frozen finite-population certificate comparisons, with saved sample counts."""

import argparse
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure
from scipy.stats import binomtest

from knowwhen.artifacts import provenance, write_json
from knowwhen.protocol import CERTIFICATES
from knowwhen.repair import CONDITIONAL_TAILS, certify_counts

CASES = {
    "null_sparse": (15, 1, 1, 15),
    "null_dense": (8, 8, 8, 8),
    "harmful": (10, 8, 6, 8),
    "gain_sparse": (14, 0, 4, 14),
    "gain_dense": (8, 6, 10, 8),
    "rare_gain": (15, 0, 1, 16),
}
SIZES = (32, 128, 512)
SEED = 20260909
FRACTIONS = (1 / 16, 1 / 8, 1 / 4, 1 / 2, 3 / 4, 1.0)
METHODS = (*CERTIFICATES, *CONDITIONAL_TAILS)


def sample_counts(joint_counts, looks, *, repetitions, rng):
    """Shuffle each population independently and count the four outcomes by look."""
    population = np.repeat(np.arange(4, dtype=np.uint8), joint_counts)
    orders = rng.permuted(
        np.broadcast_to(population, (repetitions, len(population))), axis=1
    )
    starts = np.r_[0, looks[:-1]]
    blocks = [
        np.add.reduceat(orders[:, : looks[-1]] == outcome, starts, axis=1, dtype=int)
        for outcome in range(4)
    ]
    return np.stack(blocks, axis=-1).cumsum(axis=1)


def decisions_from_counts(sampled, *, size, alpha):
    """Evaluate each distinct observed joint table once, then restore alignment."""
    distinct, inverse = np.unique(sampled.reshape(-1, 4), axis=0, return_inverse=True)
    decisions = []
    for both_correct, negative, positive, both_wrong in distinct:
        count = both_correct + negative + positive + both_wrong
        certificates = certify_counts(
            count, positive, negative, both_wrong, population=size, alpha=alpha
        )
        for name, tail in CONDITIONAL_TAILS.items():
            certificates[name] = (
                positive > negative
                if count == size
                else tail(positive, negative) <= alpha
            )
        decisions.append([certificates[method] for method in METHODS])
    fixed = np.asarray(decisions)[inverse].reshape(*sampled.shape[:2], -1)
    return np.logical_or.accumulate(fixed, axis=1)


def run_study(output):
    """Persist the frozen design, sufficient observations, and budget summaries."""
    output.mkdir(parents=True, exist_ok=False)
    rng = np.random.default_rng(SEED)
    arrays, records = {}, []
    for size in SIZES:
        looks = sorted({int(np.ceil(size * fraction)) for fraction in FRACTIONS})
        for name, units in CASES.items():
            joint_counts = np.asarray(units) * (size // 32)
            repetitions = 10000 if units[2] <= units[1] else 2000
            sampled = sample_counts(
                joint_counts, looks, repetitions=repetitions, rng=rng
            )
            approved = decisions_from_counts(
                sampled, size=size, alpha=0.05 / len(looks)
            )
            arrays[f"{name}_{size}_counts"] = sampled
            arrays[f"{name}_{size}_approved"] = approved
            # Every repetition pays for the first look. Only survivors pay the
            # increment to the next look, including the final census.
            adoptions = approved.sum(axis=0)
            total_pairs = repetitions * looks[0] + np.diff(looks) @ (
                repetitions - adoptions[:-1]
            )
            mean_labels = 2 * (total_pairs / repetitions)
            for method, totals, cost in zip(
                METHODS, adoptions.T, mean_labels, strict=True
            ):
                for count, successes in zip(looks, totals.tolist(), strict=True):
                    records.append(
                        {
                            "case": name,
                            "population_pairs": size,
                            "joint_counts": joint_counts.tolist(),
                            "gain": int(joint_counts[2] - joint_counts[1]),
                            "discordance": int(joint_counts[1] + joint_counts[2]),
                            "method": method,
                            "sampled_pairs": count,
                            "census": count == size,
                            "repetitions": repetitions,
                            "adoptions": successes,
                            "probability": successes / repetitions,
                            "mc_interval": list(
                                binomtest(successes, repetitions).proportion_ci(
                                    method="exact"
                                )
                            ),
                            "mean_stopping_labels": float(cost),
                        }
                    )
            print(
                f"{name}/{size}: {repetitions} audit permutations evaluated", flush=True
            )
    evidence = {
        "protocol": "paired-power-v3",
        "seed": SEED,
        "sizes": SIZES,
        "cases": CASES,
        "fractions": FRACTIONS,
        "alpha": 0.05,
        "methods": METHODS,
        "records": records,
        **provenance(script=__file__),
    }
    np.savez_compressed(output / "samples.npz", allow_pickle=False, **arrays)
    write_json(output / "power.json", evidence)
    plot_power(records, output / "power.png")


def plot_power(records, path):
    """Plot cumulative adoption at each budget for the 512-pair populations."""
    figure = Figure(figsize=(11, 7), layout="constrained")
    FigureCanvasAgg(figure)
    for axis, name in zip(figure.subplots(2, 3).flat, CASES, strict=True):
        for method in METHODS:
            selected = [
                row
                for row in records
                if row["case"] == name
                and row["population_pairs"] == 512
                and row["method"] == method
            ]
            axis.plot(
                [row["sampled_pairs"] / 512 for row in selected],
                [row["probability"] for row in selected],
                marker="o",
                label=method,
            )
        axis.set(
            title=name.replace("_", " "),
            xlabel="Fraction of pairs queried",
            ylabel="Cumulative adoption probability",
            ylim=(-0.02, 1.02),
        )
    figure.axes[0].legend()
    figure.suptitle("Fixed populations of 512 pairs; endpoint at 1 is an exact census")
    figure.savefig(path, dpi=170)


def main():
    """Run the controlled study in a fresh directory."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    run_study(args.output)


if __name__ == "__main__":
    main()
