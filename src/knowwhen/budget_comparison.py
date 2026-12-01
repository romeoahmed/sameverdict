"""Compare additional training with post-hoc selection on a verified budget batch."""

import numpy as np
from threadpoolctl import threadpool_limits

from knowwhen.artifacts import read_json, write_json
from knowwhen.budget_evidence import evaluate
from knowwhen.budget_protocol import COVERAGE, MODEL, validate_config
from knowwhen.budget_study import fit_split, frozen_plans, record_audit
from knowwhen.fitting import classifier_pipeline
from knowwhen.repair import accept_count


def _outcomes(labels, predictions, accepted):
    """Count each policy's own mistakes on the full batch and its accepted subset."""
    errors = predictions != labels
    return {
        "accepted_errors": int(errors[accepted].sum()),
        "batch_errors": int(errors.sum()),
    }


def _refit_policies(config, inputs, ids, features, labels):
    """Freeze scores, predictions and equal-count masks using only released labels."""
    deployment = inputs["deployment_ids"]
    ties = inputs["deployment_tie_keys"]
    count = max(1, int(len(deployment) * COVERAGE))
    arrays = {
        "deployment_ids": deployment,
        "fixed_probabilities": inputs["deployment_probabilities"],
    }
    for name, pool in (
        ("retrain_history", "history"),
        ("retrain_history_validation", "validation"),
    ):
        ids = np.concatenate((ids, inputs[f"{pool}_ids"]))
        features = np.concatenate((features, inputs[f"{pool}_features"]))
        labels = np.concatenate((labels, inputs[f"{pool}_labels"]))
        model = classifier_pipeline(MODEL, config["split_seed"])
        with threadpool_limits(limits=1):
            model.fit(features, labels)
            probabilities = model.predict_proba(inputs["deployment_features"])
        arrays[f"{name}_fit_ids"] = ids
        arrays[f"{name}_probabilities"] = probabilities
        arrays[f"{name}_accepted"] = accept_count(
            -probabilities.max(axis=1), count=count, tie_order=ties
        )
    return arrays


def _comparison(source, config, fitted, inputs, plans):
    train = fitted.split.train
    arrays = _refit_policies(
        config,
        inputs,
        train,
        fitted.dataset.features[train],
        fitted.dataset.labels[train],
    )
    labels = fitted.dataset.labels[inputs["deployment_ids"]]
    batch = {
        "ids": inputs["deployment_ids"],
        "predictions": inputs["deployment_predictions"],
        "labels": labels,
    }
    outcomes = {
        path: evaluate(
            plan,
            read_json(path / "decision.json"),
            batch,
            read_json(path / "queries.json"),
            config,
        )
        for path, plan in plans.items()
    }
    audit = outcomes[source]
    arms = {
        name: {"accepted_errors": audit[key], "batch_errors": audit["batch_errors"]}
        for name, key in (
            ("fixed_baseline", "baseline_errors"),
            ("fixed_selected", "proposed_errors"),
        )
    }
    for name in ("retrain_history", "retrain_history_validation"):
        arms[name] = _outcomes(
            labels,
            arrays[f"{name}_probabilities"].argmax(axis=1),
            arrays[f"{name}_accepted"],
        )
    summary = {
        "accepted": audit["accepted"],
        "evaluation_labels": audit["batch_size"],
        "arms": arms,
        "final_errors": audit["final_errors"],
    }
    if (capped := outcomes.get(source / "capped")) is not None:
        summary["capped"] = {
            key: capped[key] for key in ("proposed_errors", "final_errors")
        }
    return arrays, summary


def run_condition(config, destination, *, fitted=None):
    """Record a fresh trial and its four policies after replaying the audit."""
    validate_config(config)
    destination.mkdir(parents=True, exist_ok=False)
    write_json(destination / "config.json", config)
    if fitted is None:
        fitted = fit_split(config["dataset"], config["split_seed"])
    inputs = fitted.inputs(config)
    plans = frozen_plans(config, inputs, destination)
    write_json(destination / "plan.json", plans[destination])
    labels = fitted.dataset.labels[inputs["deployment_ids"]]
    for path, plan in plans.items():
        path.mkdir(exist_ok=True)
        record_audit(config, inputs, labels, plan, path)
    arrays, summary = _comparison(destination, config, fitted, inputs, plans)
    np.savez_compressed(destination / "predictions.npz", **arrays)
    write_json(destination / "summary.json", summary)
    return summary


def verify_condition(source, *, fitted=None):
    """Refit from source data and verify decisions, predictions, fit IDs and masks."""
    config = read_json(source / "config.json")
    validate_config(config)
    if fitted is None:
        fitted = fit_split(config["dataset"], config["split_seed"])
    inputs = fitted.inputs(config)
    plans = frozen_plans(config, inputs, source)
    saved_plan = read_json(source / "plan.json")
    if plans[source] != saved_plan:
        raise ValueError("Frozen selection differs from replay.")
    plans[source] = saved_plan
    arrays, summary = _comparison(source, config, fitted, inputs, plans)
    if read_json(source / "summary.json") != summary:
        raise ValueError("Saved comparison outcomes differ from replay.")
    predictions = source / "predictions.npz"
    with np.load(predictions, allow_pickle=False) as saved:
        if set(saved.files) != set(arrays):
            raise ValueError("Comparison array inventory differs from replay.")
        for name, computed in arrays.items():
            actual = saved[name]
            if actual.shape != computed.shape or actual.dtype != computed.dtype:
                raise ValueError(f"Comparison shape or dtype changed: {name}.")
            if np.issubdtype(actual.dtype, np.floating):
                matches = np.allclose(actual, computed, rtol=1e-12, atol=1e-12)
            else:
                matches = np.array_equal(actual, computed)
            if not matches:
                raise ValueError(f"Comparison values differ from replay: {name}.")
    return summary
