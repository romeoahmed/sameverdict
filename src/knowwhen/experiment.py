"""Explicit fitting boundaries and validation-only selector selection."""

import hashlib
import json
import platform
import time
import warnings
from dataclasses import asdict, dataclass
from datetime import UTC, datetime
from importlib.metadata import version
from pathlib import Path

import numpy as np
from sklearn.decomposition import PCA
from sklearn.linear_model import LogisticRegression
from sklearn.neural_network import MLPClassifier
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import StandardScaler
from threadpoolctl import threadpool_limits

from knowwhen.data import Dataset, split_indices
from knowwhen.metrics import coverage_threshold, ranking_metrics, selective_metrics
from knowwhen.protocol import NEIGHBORS, STRENGTHS, candidate_parameters
from knowwhen.scores import (
    correct_uncertainty,
    fit_temperature,
    neighborhoods,
    probability_scores,
    temperature_score,
    trust_scores,
)


@dataclass(frozen=True, slots=True)
class Selection:
    """A chosen pair of validation and test scores with auditable parameters."""

    validation: np.ndarray
    test: np.ndarray
    parameters: dict


def _local_score(uncertainty, statistic, *, method, strength=1.0):
    if method == "local_error":
        return statistic
    if method == "blend":
        return (1 - strength) * uncertainty + strength * statistic
    return correct_uncertainty(uncertainty, statistic, strength=strength)


def _local_statistic(neighborhood, k, *, method):
    if method == "shrinkage":
        return neighborhood.shrunk_residual(k)
    error, residual = neighborhood.local_means(k)
    return error if method in {"local_error", "blend"} else residual


def choose_local(validation_errors, uncertainties, neighborhoods_pair, *, method):
    """Select on Validation, then evaluate only the winning candidate on Test.

    Cache each validation neighborhood statistic once. Candidate order preserves
    the frozen preference for weaker correction and then larger neighborhoods.
    Test arrays never enter candidate evaluation or tie breaking.
    """
    parameters = candidate_parameters(method)
    validation_uncertainty, test_uncertainty = uncertainties
    validation_neighbors, test_neighbors = neighborhoods_pair
    statistics = {
        k: _local_statistic(validation_neighbors, k, method=method) for k in NEIGHBORS
    }
    evidence = []
    for candidate in parameters:
        score = _local_score(
            validation_uncertainty,
            statistics[candidate["k"]],
            method=method,
            strength=candidate.get("strength", 1.0),
        )
        evidence.append(
            candidate
            | {"validation_aurc": ranking_metrics(validation_errors, score)["aurc"]}
        )
    best = min(evidence, key=lambda item: item["validation_aurc"])
    k, strength = best["k"], best.get("strength", 1.0)
    selected = {key: value for key, value in best.items() if key != "validation_aurc"}
    return Selection(
        _local_score(
            validation_uncertainty, statistics[k], method=method, strength=strength
        ),
        _local_score(
            test_uncertainty,
            _local_statistic(test_neighbors, k, method=method),
            method=method,
            strength=strength,
        ),
        selected | {"candidates": evidence},
    )


def _fit_predictor(dataset, split, model, seed):
    if model == "logistic":
        estimator = LogisticRegression(max_iter=1000, random_state=seed)
    elif model == "mlp":
        estimator = MLPClassifier(
            hidden_layer_sizes=(64,),
            max_iter=500,
            early_stopping=True,
            n_iter_no_change=30,
            random_state=seed,
        )
    else:
        msg = f"Unknown model: {model}."
        raise ValueError(msg)
    predictor = make_pipeline(StandardScaler(), estimator)
    predictor.fit(dataset.features[split.train], dataset.labels[split.train])
    # A shared, training-only geometry makes neighborhood comparisons fair.
    geometry = make_pipeline(
        StandardScaler(), PCA(n_components=0.95, svd_solver="full")
    )
    geometry.fit(dataset.features[split.train])
    return predictor, geometry


def _selectors(dataset, split, predictor, geometry, *, extended=False):
    partitions = (split.reference, split.validation, split.test)
    probabilities = tuple(
        predictor.predict_proba(dataset.features[i]) for i in partitions
    )
    predictions = tuple(probability.argmax(axis=1) for probability in probabilities)
    errors = tuple(
        (prediction != dataset.labels[indices]).astype(float)
        for prediction, indices in zip(predictions, partitions, strict=True)
    )
    basic = tuple(probability_scores(probability) for probability in probabilities)
    uncertainties = tuple(scores["maximum_probability"] for scores in basic)
    logits = tuple(np.log(np.maximum(p, np.finfo(float).tiny)) for p in probabilities)
    coordinates = tuple(geometry.transform(dataset.features[i]) for i in partitions)
    selections = {
        name: Selection(basic[1][name], basic[2][name], {}) for name in basic[1]
    }
    temperature = fit_temperature(logits[0], dataset.labels[split.reference])
    selections["temperature"] = Selection(
        temperature_score(logits[1], temperature),
        temperature_score(logits[2], temperature),
        {"temperature": temperature},
    )
    selections["random"] = Selection(
        np.zeros(len(split.validation)), np.zeros(len(split.test)), {}
    )
    combined_trust = trust_scores(
        coordinates[0],
        dataset.labels[split.reference],
        np.concatenate(coordinates[1:]),
        np.concatenate(predictions[1:]),
    )
    selections["trust"] = Selection(
        combined_trust[: len(split.validation)],
        combined_trust[len(split.validation) :],
        {"density_k": 10, "trim": 0.1},
    )
    full_pair = neighborhoods(
        coordinates[0],
        coordinates[1:],
        errors[0],
        uncertainties[0],
        max_neighbors=max(NEIGHBORS),
    )
    for fraction in (1.0, 0.5, 0.25):
        count = int(len(split.reference) * fraction)
        pair = (
            full_pair
            if fraction == 1
            else neighborhoods(
                coordinates[0][:count],
                coordinates[1:],
                errors[0][:count],
                uncertainties[0][:count],
                max_neighbors=max(NEIGHBORS),
            )
        )
        suffix = "" if fraction == 1 else f"_{int(100 * fraction)}"
        for name in ("residual", "local_error", "blend"):
            if name == "blend" and fraction != 1:
                continue
            selection = choose_local(errors[1], uncertainties[1:], pair, method=name)
            selections[name + suffix] = Selection(
                selection.validation,
                selection.test,
                selection.parameters | {"reference_fraction": fraction},
            )
    if extended:
        confidence_pair = neighborhoods(
            uncertainties[0][:, None],
            tuple(u[:, None] for u in uncertainties[1:]),
            errors[0],
            uncertainties[0],
            max_neighbors=max(NEIGHBORS),
        )
        # Permute reference evidence jointly: preserve error/confidence association,
        # destroy its association with position. This is one fixed negative control.
        permutation = np.random.default_rng(731).permutation(len(errors[0]))
        shuffled_pair = neighborhoods(
            coordinates[0],
            coordinates[1:],
            errors[0][permutation],
            uncertainties[0][permutation],
            max_neighbors=max(NEIGHBORS),
        )
        for name, pair, method in (
            ("shrinkage", full_pair, "shrinkage"),
            ("confidence_residual", confidence_pair, "residual"),
            ("shuffled_residual", shuffled_pair, "residual"),
        ):
            selections[name] = choose_local(
                errors[1],
                uncertainties[1:],
                pair,
                method=method,
            )
    return selections, errors, coordinates


def _evaluate(selection, errors):
    policies = {}
    for coverage in (0.8, 0.9):
        threshold = coverage_threshold(selection.validation, coverage=coverage)
        policies[str(coverage)] = {
            "threshold": float(threshold) if np.isfinite(threshold) else None,
            "reject_all": bool(np.isneginf(threshold)),
            "validation": selective_metrics(
                errors[1], selection.validation, threshold=threshold
            ),
            "test": selective_metrics(errors[2], selection.test, threshold=threshold),
        }
    return {
        "parameters": selection.parameters,
        "validation": ranking_metrics(errors[1], selection.validation),
        "test": ranking_metrics(errors[2], selection.test),
        "policies": policies,
    }


def run_trial(dataset: Dataset, *, model, seed, output: Path, extended=False):
    """Fit one fixed classifier, select policies, and persist transparent evidence.

    Native linear algebra is restricted to one thread to avoid oversubscription
    and reduce numerical scheduling variation. No fitted estimators are pickled.
    Each trial occupies a new directory so previous evidence is never overwritten.
    """
    destination = output / dataset.name / model / str(seed)
    destination.mkdir(parents=True, exist_ok=False)
    started = time.perf_counter()
    split = split_indices(dataset.labels, seed=seed)
    with threadpool_limits(limits=1), warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        predictor, geometry = _fit_predictor(dataset, split, model, seed)
        selections, errors, coordinates = _selectors(
            dataset, split, predictor, geometry, extended=extended
        )
    results = {
        name: _evaluate(selection, errors) for name, selection in selections.items()
    }
    arrays = {
        **asdict(split),
        "reference_errors": errors[0],
        "validation_errors": errors[1],
        "test_errors": errors[2],
        "test_coordinates": coordinates[2],
    }
    if dataset.features.shape[1] == 2:
        arrays["test_features"] = dataset.features[split.test]
    for name, selection in selections.items():
        arrays[f"validation_{name}"] = selection.validation
        arrays[f"test_{name}"] = selection.test
    np.savez_compressed(destination / "predictions.npz", **arrays)
    fingerprint = hashlib.sha256(dataset.features.tobytes() + dataset.labels.tobytes())
    result = {
        "dataset": dataset.name,
        "dataset_sha256": fingerprint.hexdigest(),
        "model": model,
        "seed": seed,
        "samples": len(dataset.labels),
        "geometry_dimensions": coordinates[0].shape[1],
        "split_sizes": {name: len(indices) for name, indices in asdict(split).items()},
        "base_test_error": float(errors[2].mean()),
        "training_iterations": np.asarray(predictor[-1].n_iter_).tolist(),
        "elapsed_seconds": time.perf_counter() - started,
        "warnings": sorted({str(warning.message) for warning in caught}),
        "selectors": results,
    }
    (destination / "result.json").write_text(
        json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8"
    )
    return result


def write_manifest(output, *, datasets, models, seeds, extended=False):
    """Record run protocol, source hashes, and installed package versions once."""
    output.mkdir(parents=True, exist_ok=True)
    manifest = {
        "created_at": datetime.now(UTC).isoformat(),
        "protocol": "local-residual-v2-exploration"
        if extended
        else "local-residual-v1",
        "extended": extended,
        "datasets": list(datasets),
        "models": list(models),
        "seeds": list(seeds),
        "python": platform.python_version(),
        "platform": platform.platform(),
        "versions": {
            name: version(name)
            for name in (
                "numpy",
                "scipy",
                "scikit-learn",
                "matplotlib",
                "threadpoolctl",
                "knowwhen",
            )
        },
        "neighbors": NEIGHBORS,
        "strengths": STRENGTHS,
        "source_sha256": {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(Path(__file__).parent.glob("*.py"))
        },
        "configuration_sha256": {
            name: hashlib.sha256(Path(name).read_bytes()).hexdigest()
            for name in ("pyproject.toml", "uv.lock", "pytest.toml", ".python-version")
            if Path(name).is_file()
        },
    }
    with (output / "manifest.json").open("x", encoding="utf-8") as stream:
        json.dump(manifest, stream, indent=2, allow_nan=False)
        stream.write("\n")
