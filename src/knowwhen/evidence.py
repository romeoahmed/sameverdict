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
    if not set(manifest["models"]) <= set(REPAIR_MODELS if repair else MODELS):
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


def _audit_trial(path, result):
    with np.load(path.with_name("predictions.npz"), allow_pickle=False) as arrays:
        audit_partitions(arrays, result, final="test")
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
