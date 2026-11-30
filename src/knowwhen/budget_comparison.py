"""Compare additional training with post-hoc selection on a verified budget batch."""

import warnings
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from knowwhen.artifacts import digest, read_json, write_json
from knowwhen.budget import deployment_scores
from knowwhen.budget_cache import build_inputs, prepare_cache, validate_cache
from knowwhen.budget_evidence import deployment_outcomes, verify_trial
from knowwhen.budget_protocol import (
    COVERAGE,
    MODEL,
    acceptance_sets,
    read_config,
    validate_config,
)
from knowwhen.budget_study import run_study
from knowwhen.data import load_dataset, split_indices
from knowwhen.fitting import classifier_pipeline
from knowwhen.repair import accept_count


def run_condition(config, destination, *, cache=None, export_packet=False):
    """Fit all arms for one condition, reusing a shared split cache when supplied."""
    validate_config(config)
    destination.mkdir(parents=True, exist_ok=False)
    if cache is None:
        cache = destination / "cache"
    if not cache.exists():
        prepare_cache(config, cache)
    trial = destination / "trial"
    run_study(
        config, cache, trial, packet=destination / "packet" if export_packet else None
    )
    return compare(trial, cache, destination / "comparison")


def _refit(features, labels, deployment, config):
    """Fit on the supplied rows only; apply the fitted pipeline to unlabeled rows."""
    model = classifier_pipeline(MODEL, config["split_seed"])
    with warnings.catch_warnings(record=True) as caught, threadpool_limits(limits=1):
        model.fit(features, labels)
        probabilities = model.predict_proba(deployment)
    predictions = model.classes_[probabilities.argmax(axis=1)]
    return probabilities, predictions, [str(item.message) for item in caught]


def _outcomes(labels, predictions, accepted):
    """Count each policy's own mistakes on the full batch and its accepted subset."""
    errors = predictions != labels
    return {
        "accepted_errors": int(errors[accepted].sum()),
        "batch_errors": int(errors.sum()),
    }


def _freeze_policies(config, plan, inputs, train, train_features, train_labels):
    """Freeze scores, predictions and equal-count masks using only released labels."""
    history = inputs["history_ids"]
    validation = inputs["validation_ids"]
    deployment = inputs["deployment_ids"]
    ties = inputs["deployment_tie_keys"]
    count = max(1, int(len(deployment) * COVERAGE))
    fixed_predictions = inputs["deployment_predictions"]
    fixed_probabilities = inputs["deployment_probabilities"]
    arrays = {
        "classes": inputs["classes"],
        "deployment_ids": deployment,
        "tie_keys": ties,
        "fixed_fit_ids": train,
        "history_ids": history,
        "validation_ids": validation,
        "fixed_probabilities": fixed_probabilities,
        "fixed_predictions": fixed_predictions,
    }
    baseline, proposed = acceptance_sets(plan)
    for name, scores, accepted_ids in (
        ("fixed_baseline", -fixed_probabilities.max(axis=1), baseline),
        (
            "fixed_selected",
            deployment_scores(inputs, plan["selected_candidate"]),
            proposed,
        ),
    ):
        mask = accept_count(scores, count=count, tie_order=ties)
        if set(deployment[mask].tolist()) != accepted_ids:
            raise ValueError(f"Frozen acceptance does not match replay: {name}.")
        arrays[f"{name}_scores"] = scores
        arrays[f"{name}_accepted"] = mask

    fitting_warnings = {}
    ids, features, labels = train, train_features, train_labels
    for name, pool in (
        ("retrain_history", "history"),
        ("retrain_history_validation", "validation"),
    ):
        ids = np.concatenate((ids, inputs[f"{pool}_ids"]))
        features = np.concatenate((features, inputs[f"{pool}_features"]))
        labels = np.concatenate((labels, inputs[f"{pool}_labels"]))
        probabilities, predictions, messages = _refit(
            features, labels, inputs["deployment_features"], config
        )
        scores = -probabilities.max(axis=1)
        mask = accept_count(scores, count=count, tie_order=ties)
        arrays.update(
            {
                f"{name}_fit_ids": ids,
                f"{name}_predictions": predictions,
                f"{name}_probabilities": probabilities,
                f"{name}_scores": scores,
                f"{name}_accepted": mask,
            }
        )
        if messages:
            fitting_warnings[name] = messages

    return arrays, fitting_warnings


def _comparison(run, cache, data_cache):
    """Verify identities, fit both retraining arms and evaluate frozen policies."""
    config = read_config(run / "config.json")
    manifest, public, private = validate_cache(cache, config)
    inputs = build_inputs(public, private, config)
    plan, decision = verify_trial(
        run, config, inputs, deployment_outcomes(public, private)
    )
    dataset = load_dataset(config["dataset"], cache=data_cache)
    if manifest["dataset_sha256"] != dataset.fingerprint():
        raise ValueError("The original training dataset differs from the fixed cache.")
    partitions = split_indices(dataset.labels, seed=config["split_seed"]).partitions(
        final="deployment"
    )
    for name, ids in partitions.items():
        if not np.array_equal(public[f"{name}_ids"], ids) or not np.array_equal(
            private[f"{name}_labels"], dataset.labels[ids]
        ):
            raise ValueError(f"Dataset partition does not match cache: {name}.")
        if name != "train" and not np.array_equal(
            public[f"{name}_features"], dataset.features[ids]
        ):
            raise ValueError(f"Dataset features do not match cache: {name}.")

    train = partitions["train"]
    arrays, fitting_warnings = _freeze_policies(
        config, plan, inputs, train, dataset.features[train], dataset.labels[train]
    )
    deployment = inputs["deployment_ids"]
    labels = dataset.labels[deployment]
    history = inputs["history_ids"]
    validation = inputs["validation_ids"]
    arms = {}
    for name, model in (
        ("fixed_baseline", "fixed"),
        ("fixed_selected", "fixed"),
        ("retrain_history", "retrain_history"),
        ("retrain_history_validation", "retrain_history_validation"),
    ):
        arms[name] = _outcomes(
            labels, arrays[f"{model}_predictions"], arrays[f"{name}_accepted"]
        )
    final = "fixed_selected" if decision["approved"] else "fixed_baseline"
    summary = {
        "training_labels": len(train),
        "released_history": len(history),
        "released_validation": len(validation),
        "evaluation_labels": len(labels),
        "accepted": len(plan["baseline_ids"]),
        "arms": arms,
        "fixed_audit": {
            "accepted_errors": arms[final]["accepted_errors"],
            "approved": decision["approved"],
            "stop_reason": decision["stop_reason"],
            "audit_labels": decision["audit_labels"],
        },
    }
    return arrays, summary, fitting_warnings


def compare(run, cache, output, *, data_cache=Path("data"), verify=False):
    """Create fresh comparison evidence or replay it against a verified budget run."""
    run, cache, output = Path(run), Path(cache), Path(output)
    if not verify and output.exists():
        raise FileExistsError(output)
    predictions = output / "predictions.npz"
    summary_path = output / "summary.json"
    arrays, summary, messages = _comparison(run, cache, data_cache)
    if not verify:
        output.mkdir(parents=True)
        np.savez_compressed(predictions, **arrays)
        record = dict(summary)
        if messages:
            record["fitting_warnings"] = messages
        write_json(summary_path, record)
        return summary

    saved_summary = read_json(summary_path)
    if "difference_order" in saved_summary:
        manifest = read_json(output / "manifest.json")
        if manifest["summary_sha256"] != digest(summary_path):
            raise ValueError("Altered historical comparison summary.")
        saved_summary["accepted"] = saved_summary["arms"]["fixed_baseline"]["accepted"]
        saved_summary["arms"] = {
            name: {key: saved_summary["arms"][name][key] for key in values}
            for name, values in summary["arms"].items()
        }
        saved_summary["fixed_audit"] = {
            key: saved_summary["fixed_audit"][key] for key in summary["fixed_audit"]
        }
        saved_summary = {key: saved_summary[key] for key in summary}
    saved_summary.pop("fitting_warnings", None)
    if saved_summary != summary:
        raise ValueError("Saved comparison outcomes differ from replay.")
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


def verify_condition(source):
    """Replay a case using its local or batch-wide prediction cache."""
    cache = source / "cache"
    if not cache.exists():
        config = read_config(source / "trial" / "config.json")
        cache = source.parent / "caches" / f"{config['dataset']}_{config['split_seed']}"
    return compare(source / "trial", cache, source / "comparison", verify=True)
