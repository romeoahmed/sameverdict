"""Frozen finite-population certificate comparisons, with saved sample counts."""

import argparse
import hashlib
from pathlib import Path

import numpy as np
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure
from scipy.stats import beta

from knowwhen.artifacts import provenance, write_json
from knowwhen.protocol import CERTIFICATES
from knowwhen.repair import binomial_pvalue, certify_pairs, conditional_pvalue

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
METHODS = (*CERTIFICATES, "conditional", "binomial")


def interval(successes, repetitions):
    """Return an exact two-sided 95% binomial Monte Carlo interval."""
    return [
        float(beta.ppf(0.025, successes, repetitions - successes + 1))
        if successes
        else 0.0,
        float(beta.ppf(0.975, successes + 1, repetitions - successes))
        if successes < repetitions
        else 1.0,
    ]


def sample_counts(joint_counts, looks, *, repetitions, rng):
    """Draw uniform pair permutations and return joint counts at each prefix."""
    outcomes = np.arange(4)
    population = np.repeat(outcomes, joint_counts)
    endpoints = np.asarray(looks) - 1
    sampled = np.empty((repetitions, len(looks), 4), dtype=int)
    for counts in sampled:
        order = rng.permutation(population)
        cumulative = np.cumsum(order[:, None] == outcomes, axis=0)
        counts[:] = cumulative[endpoints]
    return sampled


def decisions_from_counts(sampled, *, size, alpha):
    """Evaluate each distinct observed joint table once, then restore alignment."""
    distinct, inverse = np.unique(sampled.reshape(-1, 4), axis=0, return_inverse=True)
    decisions = []
    for counts in distinct:
        observations = np.repeat(np.arange(4), counts)
        certificates = certify_pairs(
            observations // 2, observations % 2, population=size, alpha=alpha
        )
        for name, pvalue in (
            ("conditional", conditional_pvalue),
            ("binomial", binomial_pvalue),
        ):
            certificates[name] = (
                counts[2] > counts[1]
                if sum(counts) == size
                else pvalue(counts[2], counts[1]) <= alpha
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
            for column, method in enumerate(METHODS):
                stop = np.where(
                    approved[:, :, column].any(axis=1),
                    approved[:, :, column].argmax(axis=1),
                    len(looks) - 1,
                )
                mean_stopping_labels = float(2 * np.asarray(looks)[stop].mean())
                for index, count in enumerate(looks):
                    successes = int(approved[:, index, column].sum())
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
                            "mc_interval": interval(successes, repetitions),
                            "mean_stopping_labels": mean_stopping_labels,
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
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        **provenance(),
    }
    np.savez_compressed(output / "samples.npz", allow_pickle=False, **arrays)
    write_json(output / "power.json", evidence)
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
    figure.savefig(output / "power.png", dpi=170)


def main():
    """Run the controlled study in a fresh directory."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    run_study(args.output)


if __name__ == "__main__":
    main()
