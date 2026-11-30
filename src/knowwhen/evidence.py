"""Audit complete numerical evidence; dispatch only explicitly supported protocols."""

from pathlib import Path

import numpy as np

from knowwhen.artifacts import audit_partitions, load_run
from knowwhen.metrics import coverage_threshold, ranking_metrics, selective_metrics
from knowwhen.protocol import (
    ALPHA,
    CAPS,
    COVERAGES,
    MODELS,
    NEIGHBORS,
    PAIR_LOOKS,
    RANKING_DATASETS,
    REPAIR_DATASETS,
    REPAIR_MODELS,
    REPAIR_PROTOCOL,
    STRENGTHS,
    candidate_parameters,
    proposal_specs,
    selector_names,
)
from knowwhen.repair_evidence import audit_repair_trial


def audit_run(source: Path):
    """Replay complete saved evidence, without claiming to re-fit its predictors."""
    manifest, results, paths = load_run(source)
    repair = manifest.get("protocol") == REPAIR_PROTOCOL
    if repair:
        expected = {
            "coverages": list(COVERAGES),
            "caps": list(CAPS),
            "pair_looks": list(PAIR_LOOKS),
            "alpha": ALPHA,
            "proposals": list(proposal_specs()),
        }
        if type(manifest.get("repetitions")) is not int or manifest["repetitions"] < 1:
            raise ValueError("Repair repetitions must be a positive integer.")
    else:
        extended = manifest.get("extended")
        if type(extended) is not bool or manifest.get("protocol") != (
            "local-residual-v2-exploration" if extended else "local-residual-v1"
        ):
            raise ValueError("Unknown or inconsistent ranking protocol.")
        expected = {"neighbors": list(NEIGHBORS), "strengths": list(STRENGTHS)}
    if any(manifest.get(key) != value for key, value in expected.items()):
        raise ValueError("Manifest differs from the frozen protocol.")
    if not set(manifest["datasets"]).issubset(
        REPAIR_DATASETS if repair else RANKING_DATASETS
    ):
        raise ValueError("Datasets differ from the frozen protocol.")
    if not set(manifest["models"]).issubset(REPAIR_MODELS if repair else MODELS):
        raise ValueError("Models differ from the frozen protocol.")
    for path, result in zip(paths, results, strict=True):
        if repair:
            audit_repair_trial(path, result, manifest)
        else:
            if set(result["selectors"]) != selector_names(
                extended=manifest["extended"]
            ):
                raise ValueError(f"Selector set does not match the protocol: {path}.")
            _audit_trial(path, result)
    return manifest, results, paths


def _audit_local_choice(path, method, metrics):
    family, _, suffix = method.rpartition("_")
    if suffix in {"25", "50"}:
        fraction = int(suffix) / 100
    else:
        family, fraction = method, 1.0
    parameters = metrics["parameters"]
    if family in {"local_error", "residual", "blend"} and (
        parameters.get("reference_fraction") != fraction
    ):
        raise ValueError(
            f"Reference fraction differs from the protocol: {path}, {method}."
        )
    if family in {"confidence_residual", "shuffled_residual"}:
        family = "residual"
    if family not in {"local_error", "residual", "blend", "shrinkage"}:
        return

    candidates = parameters.get("candidates", [])
    grid = candidate_parameters(family)
    if len(candidates) != len(grid):
        raise ValueError(f"Incomplete candidate grid: {path}, {method}.")
    for candidate, expected in zip(candidates, grid, strict=True):
        aurc = candidate.get("validation_aurc", np.nan)
        if not 0 <= aurc <= 1 or candidate != expected | {"validation_aurc": aurc}:
            raise ValueError(f"Candidate evidence violates protocol: {path}, {method}.")

    best = min(candidates, key=lambda item: item["validation_aurc"])
    if best["validation_aurc"] != metrics["validation"]["aurc"] or any(
        parameters.get(key) != value
        for key, value in best.items()
        if key != "validation_aurc"
    ):
        raise ValueError(
            f"Parameters do not minimize validation AURC: {path}, {method}."
        )


def _audit_trial(path, result):
    with np.load(path.with_name("predictions.npz"), allow_pickle=False) as arrays:
        audit_partitions(arrays, result, final="test")
        errors = {split: arrays[f"{split}_errors"] for split in ("validation", "test")}
        if result["dataset"] == "local_noise" and result["model"] == "logistic":
            features = arrays.get("test_features")
            if (
                features is None
                or features.shape != (len(errors["test"]), 2)
                or features.dtype.kind not in "iuf"
                or not np.isfinite(features).all()
            ):
                raise ValueError(
                    f"Invalid or missing Test features for the mechanism plot: {path}."
                )
        for method, metrics in result["selectors"].items():
            _audit_local_choice(path, method, metrics)
            scores = {split: arrays[f"{split}_{method}"] for split in errors}
            for split, split_errors in errors.items():
                rebuilt = ranking_metrics(split_errors, scores[split])
                if rebuilt != metrics[split]:
                    msg = f"Ranking metrics do not replay: {path}, {method}, {split}."
                    raise ValueError(msg)
            if set(metrics["policies"]) != {"0.8", "0.9"}:
                raise ValueError(
                    f"Policy budgets do not match the protocol: {path}, {method}."
                )
            for coverage, policy in metrics["policies"].items():
                threshold = coverage_threshold(
                    scores["validation"], coverage=float(coverage)
                )
                if policy["threshold"] != (
                    None if np.isneginf(threshold) else threshold
                ):
                    msg = (
                        f"Threshold does not match validation scores: {path}, {method}."
                    )
                    raise ValueError(msg)
                for split, split_errors in errors.items():
                    rebuilt = selective_metrics(
                        split_errors, scores[split], threshold=threshold
                    )
                    if rebuilt != policy[split]:
                        msg = f"Policy does not replay: {path}, {method}, {split}."
                        raise ValueError(msg)
