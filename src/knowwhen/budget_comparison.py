"""Compare additional training with post-hoc selection on a verified budget batch."""

import numpy as np
from threadpoolctl import threadpool_limits

from knowwhen.artifacts import read_json, write_json
from knowwhen.budget import select
from knowwhen.budget_evidence import evaluate
from knowwhen.budget_protocol import (
    COVERAGE,
    MODEL,
    validate_config,
)
from knowwhen.budget_study import fit_split, run_study
from knowwhen.fitting import classifier_pipeline
from knowwhen.repair import accept_count


def _refit(features, labels, deployment, config):
    """Fit on the supplied rows only; apply the fitted pipeline to unlabeled rows."""
    model = classifier_pipeline(MODEL, config["split_seed"])
    with threadpool_limits(limits=1):
        model.fit(features, labels)
        return model.predict_proba(deployment)


def _outcomes(labels, predictions, accepted):
    """Count each policy's own mistakes on the full batch and its accepted subset."""
    errors = predictions != labels
    return {
        "accepted_errors": int(errors[accepted].sum()),
        "batch_errors": int(errors.sum()),
    }


def _refit_policies(config, inputs, train, train_features, train_labels):
    """Freeze scores, predictions and equal-count masks using only released labels."""
    deployment = inputs["deployment_ids"]
    ties = inputs["deployment_tie_keys"]
    count = max(1, int(len(deployment) * COVERAGE))
    arrays = {
        "deployment_ids": deployment,
        "fixed_probabilities": inputs["deployment_probabilities"],
    }
    ids, features, labels = train, train_features, train_labels
    for name, pool in (
        ("retrain_history", "history"),
        ("retrain_history_validation", "validation"),
    ):
        ids = np.concatenate((ids, inputs[f"{pool}_ids"]))
        features = np.concatenate((features, inputs[f"{pool}_features"]))
        labels = np.concatenate((labels, inputs[f"{pool}_labels"]))
        probabilities = _refit(features, labels, inputs["deployment_features"], config)
        scores = -probabilities.max(axis=1)
        mask = accept_count(scores, count=count, tie_order=ties)
        arrays.update(
            {
                f"{name}_fit_ids": ids,
                f"{name}_probabilities": probabilities,
                f"{name}_accepted": mask,
            }
        )
    return arrays


def _comparison(source, config, fitted, inputs):
    plan = read_json(source / "plan.json")
    if plan != select(inputs):
        raise ValueError("Frozen selection differs from replay.")
    decision = read_json(source / "decision.json")
    labels = fitted.dataset.labels[inputs["deployment_ids"]]
    audit = evaluate(
        plan,
        decision,
        {
            "ids": inputs["deployment_ids"],
            "predictions": inputs["deployment_predictions"],
            "labels": labels,
        },
        read_json(source / "queries.json"),
        config,
    )
    train = fitted.split.train
    arrays = _refit_policies(
        config,
        inputs,
        train,
        fitted.dataset.features[train],
        fitted.dataset.labels[train],
    )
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
    return arrays, summary


def run_condition(config, destination, *, fitted=None):
    """Record a fresh trial and its four policies after replaying the audit."""
    validate_config(config)
    destination.mkdir(parents=True, exist_ok=False)
    write_json(destination / "config.json", config)
    if fitted is None:
        fitted = fit_split(config["dataset"], config["split_seed"])
    inputs = fitted.inputs(config)
    run_study(
        config, inputs, fitted.dataset.labels[inputs["deployment_ids"]], destination
    )
    arrays, summary = _comparison(destination, config, fitted, inputs)
    np.savez_compressed(destination / "predictions.npz", **arrays)
    write_json(destination / "summary.json", summary)
    return summary


def verify_condition(source, *, fitted=None):
    """Refit from source data and verify decisions, predictions, fit IDs and masks."""
    config = read_json(source / "config.json")
    validate_config(config)
    if fitted is None:
        fitted = fit_split(config["dataset"], config["split_seed"])
    arrays, summary = _comparison(source, config, fitted, fitted.inputs(config))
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
