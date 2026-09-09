"""Audit saved scientific evidence before turning it into a research report."""

import json
from itertools import product
from pathlib import Path

import numpy as np

from knowwhen.metrics import coverage_threshold, ranking_metrics, selective_metrics
from knowwhen.protocol import NEIGHBORS, STRENGTHS, candidate_parameters, selector_names


def audit_run(source: Path):
    """Require a complete manifest and replay every saved score and fixed policy.

    This checks numerical consistency and split identity, not scientific novelty,
    absence of all possible leakage, or external validity. Those require review
    of the fitting boundaries and the experimental design.
    """
    manifest = json.loads((source / "manifest.json").read_text(encoding="utf-8"))
    for key in ("datasets", "models", "seeds"):
        if not manifest[key] or len(set(manifest[key])) != len(manifest[key]):
            msg = f"Manifest {key} must be nonempty and unique."
            raise ValueError(msg)
    expected = set(product(manifest["datasets"], manifest["models"], manifest["seeds"]))
    paths = sorted(source.glob("*/*/*/result.json"))
    actual = set()
    results = []
    fingerprints = {}
    required_names = selector_names(extended=manifest.get("extended", False))
    if manifest["neighbors"] != list(NEIGHBORS) or manifest["strengths"] != list(
        STRENGTHS
    ):
        raise ValueError("Manifest candidate grid differs from the supported protocol.")
    for path in paths:
        result = json.loads(path.read_text(encoding="utf-8"))
        identity = (result["dataset"], result["model"], result["seed"])
        if (
            identity in actual
            or path
            != source / identity[0] / identity[1] / str(identity[2]) / "result.json"
        ):
            msg = f"Duplicate or misplaced trial: {path}."
            raise ValueError(msg)
        actual.add(identity)
        previous = fingerprints.setdefault(result["dataset"], result["dataset_sha256"])
        if previous != result["dataset_sha256"]:
            msg = f"Dataset changed within the run: {result['dataset']}."
            raise ValueError(msg)
        names = set(result["selectors"])
        if names != required_names:
            msg = f"Selector set does not match the protocol: {path}."
            raise ValueError(msg)
        _audit_trial(path, result)
        results.append(result)
    if actual != expected:
        msg = (
            f"Incomplete or unexpected trials: missing={expected - actual}, "
            f"extra={actual - expected}."
        )
        raise ValueError(msg)
    return manifest, results, paths


def _audit_trial(path, result):
    with np.load(path.with_name("predictions.npz"), allow_pickle=False) as arrays:
        partitions = [
            arrays[name] for name in ("train", "reference", "validation", "test")
        ]
        for name in ("train", "reference", "validation", "test"):
            if (
                arrays[name].ndim != 1
                or not np.issubdtype(arrays[name].dtype, np.integer)
                or arrays[name].size == 0
                or len(arrays[name]) != result["split_sizes"][name]
            ):
                msg = f"Recorded split size does not match sample identities: {path}."
                raise ValueError(msg)
            if name != "train" and arrays[f"{name}_errors"].shape != arrays[name].shape:
                msg = f"Error vector does not match its split: {path}, {name}."
                raise ValueError(msg)
        if not np.array_equal(
            np.sort(np.concatenate(partitions)), np.arange(result["samples"])
        ):
            msg = f"Splits do not partition the dataset: {path}."
            raise ValueError(msg)
        if not np.isin(arrays["reference_errors"], [0, 1]).all():
            raise ValueError(f"Reference errors must be binary: {path}.")
        if arrays["test_errors"].mean() != result["base_test_error"]:
            msg = f"Base error does not match saved predictions: {path}."
            raise ValueError(msg)
        for method, metrics in result["selectors"].items():
            parameters = metrics["parameters"]
            family = method.split("_")[0]
            if method.startswith("local_error"):
                family = "local_error"
            if method in {"confidence_residual", "shuffled_residual"}:
                family = "residual"
            if family in {"residual", "local_error", "blend", "shrinkage"}:
                candidates = parameters.get("candidates", [])
                grid = [
                    {
                        key: value
                        for key, value in item.items()
                        if key != "validation_aurc"
                    }
                    for item in candidates
                ]
                if grid != list(candidate_parameters(family)) or any(
                    not 0 <= item.get("validation_aurc", np.nan) <= 1
                    for item in candidates
                ):
                    raise ValueError(
                        f"Candidate evidence violates protocol: {path}, {method}."
                    )
                best = min(
                    parameters["candidates"], key=lambda item: item["validation_aurc"]
                )
                if best["validation_aurc"] != metrics["validation"]["aurc"] or any(
                    parameters[key] != value
                    for key, value in best.items()
                    if key != "validation_aurc"
                ):
                    msg = (
                        f"Parameters do not minimize validation AURC: {path}, {method}."
                    )
                    raise ValueError(msg)
            for split in ("validation", "test"):
                rebuilt = ranking_metrics(
                    arrays[f"{split}_errors"], arrays[f"{split}_{method}"]
                )
                if rebuilt != metrics[split]:
                    msg = f"Ranking metrics do not replay: {path}, {method}, {split}."
                    raise ValueError(msg)
            if set(metrics["policies"]) != {"0.8", "0.9"}:
                raise ValueError(
                    f"Policy budgets do not match the protocol: {path}, {method}."
                )
            for coverage, policy in metrics["policies"].items():
                threshold = coverage_threshold(
                    arrays[f"validation_{method}"], coverage=float(coverage)
                )
                stored = -np.inf if policy["reject_all"] else policy["threshold"]
                if threshold != stored:
                    msg = (
                        f"Threshold does not match validation scores: {path}, {method}."
                    )
                    raise ValueError(msg)
                for split in ("validation", "test"):
                    rebuilt = selective_metrics(
                        arrays[f"{split}_errors"],
                        arrays[f"{split}_{method}"],
                        threshold=threshold,
                    )
                    if rebuilt != policy[split]:
                        msg = f"Policy does not replay: {path}, {method}, {split}."
                        raise ValueError(msg)
