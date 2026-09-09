"""Frozen proposals, explicit batch-label acquisition, and repair experiments."""

import hashlib
import time
import warnings
from dataclasses import asdict
from datetime import UTC, datetime

import numpy as np
from sklearn.ensemble import HistGradientBoostingClassifier
from threadpoolctl import threadpool_limits

from knowwhen.artifacts import provenance, write_json
from knowwhen.data import split_indices
from knowwhen.fitting import fit_predictor
from knowwhen.protocol import (
    ALPHA,
    CAPS,
    COVERAGES,
    PAIR_LOOKS,
    REPAIR_PROTOCOL,
    proposal_specs,
)
from knowwhen.repair import (
    audit_orders,
    audit_replacement,
    choose_replacement,
    replacement,
)
from knowwhen.scores import (
    delta_knn,
    fit_temperature,
    local_calibration,
    neighborhoods,
    probability_scores,
    temperature_score,
)


def _score_proposals(reference, query, *, temperature, error_model, specs):
    reference_z, reference_p, reference_e = reference
    query_z, query_p = query
    reference_u = 1 - reference_p.max(axis=1)
    basic = probability_scores(query_p)
    uncertainty = basic["maximum_probability"]
    basic["temperature"] = temperature_score(
        np.log(np.maximum(query_p, np.finfo(float).tiny)), temperature
    )
    local_ks = {
        spec["k"]
        for spec in specs
        if spec["method"] in {"residual", "blend", "local_error"}
    }
    local = {}
    if local_ks:
        (neighbors,) = neighborhoods(
            reference_z,
            (query_z,),
            reference_e,
            reference_u,
            max_neighbors=max(local_ks),
        )
        local = {k: neighbors.local_means(k) for k in local_ks}
    delta = {}
    scores = []
    for spec in specs:
        method = spec["method"]
        if method in basic:
            score = basic[method]
        elif method in {"residual", "blend", "local_error"}:
            errors, residuals = local[spec["k"]]
            strength = spec.get("strength", 1.0)
            if method == "residual":
                score = uncertainty + strength * residuals
            elif method == "blend":
                score = (1 - strength) * uncertainty + strength * errors
            else:
                score = errors
        elif method == "lore":
            score = local_calibration(
                reference_z,
                query_z,
                reference_e,
                reference_u,
                uncertainty,
                gamma=spec["gamma"],
            )
        elif method == "delta_knn":
            k = spec["k"]
            if len(np.unique(reference_e)) < 2:
                score = uncertainty
            else:
                if k not in delta:
                    delta[k] = delta_knn(reference_z, query_z, reference_e, k=k)
                score = delta[k] + spec["weight"] * uncertainty
        elif method == "error_boosting":
            if error_model is None:
                score = np.full(len(query_z), reference_e.mean())
            else:
                score = error_model.predict_proba(
                    np.column_stack((query_z, uncertainty))
                )[:, 1]
        else:
            raise ValueError(f"Unknown proposal: {method}.")
        scores.append(score)
    return np.asarray(scores)


def run_repair_trial(dataset, *, model, seed, output, repetitions=100):
    """Fit on Train/Reference, freeze on Validation, then audit a deployment batch."""
    destination = output / dataset.name / model / str(seed)
    destination.mkdir(parents=True, exist_ok=False)
    started = time.perf_counter()
    split = split_indices(dataset.labels, seed=seed)
    rng = np.random.default_rng(seed + 71000)
    ties = {
        "validation_ties": rng.permutation(len(split.validation)),
        "batch_ties": rng.permutation(len(split.test)),
    }
    specs = proposal_specs()
    with threadpool_limits(limits=1), warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        predictor, geometry = fit_predictor(dataset, split, model, seed)
        indices = (split.reference, split.validation, split.test)
        probabilities = tuple(
            predictor.predict_proba(dataset.features[i]) for i in indices
        )
        errors = tuple(
            (p.argmax(axis=1) != dataset.labels[i]).astype(int)
            for p, i in zip(probabilities, indices, strict=True)
        )
        coordinates = tuple(geometry.transform(dataset.features[i]) for i in indices)
        temperature = fit_temperature(
            np.log(np.maximum(probabilities[0], np.finfo(float).tiny)),
            dataset.labels[split.reference],
        )
        error_model = None
        if len(np.unique(errors[0])) == 2:
            error_model = HistGradientBoostingClassifier(
                max_iter=100,
                max_leaf_nodes=7,
                l2_regularization=1.0,
                early_stopping=False,
                random_state=seed,
            ).fit(
                np.column_stack((coordinates[0], 1 - probabilities[0].max(axis=1))),
                errors[0],
            )
        reference = (coordinates[0], probabilities[0], errors[0])
        validation_scores = _score_proposals(
            reference,
            (coordinates[1], probabilities[1]),
            temperature=temperature,
            error_model=error_model,
            specs=specs,
        )
        choices = {
            str(coverage): choose_replacement(
                validation_scores,
                errors[1],
                coverage=coverage,
                tie_order=ties["validation_ties"],
            )
            for coverage in COVERAGES
        }
        selected = sorted(
            {
                choice[key]
                for choice in choices.values()
                for key in ("baseline", "proposal")
            }
        )
        batch_scores = _score_proposals(
            reference,
            (coordinates[2], probabilities[2]),
            temperature=temperature,
            error_model=error_model,
            specs=tuple(specs[index] for index in selected),
        )
    arrays = {
        "train": split.train,
        "reference": split.reference,
        "validation": split.validation,
        "batch": split.test,
        "reference_errors": errors[0],
        "validation_errors": errors[1],
        "batch_errors": errors[2],
        "validation_scores": validation_scores,
        "batch_scores": batch_scores,
        **ties,
    }
    policies = {}
    for key, choice in choices.items():
        count = max(1, int(float(key) * len(split.test)))
        change = replacement(
            batch_scores[selected.index(choice["baseline"])],
            batch_scores[selected.index(choice["proposal"])],
            count=count,
            tie_order=ties["batch_ties"],
            limit=int(choice["cap"] * len(split.test)),
        )
        orders, matches = audit_orders(
            len(change.outgoing),
            repetitions=repetitions,
            seed=seed + int(float(key) * 1000),
        )
        arrays[f"orders_{key}"] = orders
        arrays[f"matches_{key}"] = matches
        audit = audit_replacement(change, errors[2], orders, matches)
        policies[key] = {
            "choice": choice,
            "accepted": count,
            "replacement_pairs": len(change.outgoing),
            "baseline_errors": int(errors[2][change.baseline].sum()),
            "proposal_errors": int(errors[2][change.proposed].sum()),
            "audit": audit,
        }
    result = {
        "dataset": dataset.name,
        "dataset_sha256": hashlib.sha256(
            dataset.features.tobytes() + dataset.labels.tobytes()
        ).hexdigest(),
        "model": model,
        "seed": seed,
        "samples": len(dataset.labels),
        "split_sizes": {
            ("batch" if name == "test" else name): len(value)
            for name, value in asdict(split).items()
        },
        "reference_errors": int(errors[0].sum()),
        "validation_errors": int(errors[1].sum()),
        "batch_errors": int(errors[2].sum()),
        "selected_specs": selected,
        "delta_knn_available": bool(len(np.unique(errors[0])) == 2),
        "temperature": temperature,
        "policies": policies,
        "warnings": sorted({str(warning.message) for warning in caught}),
        "elapsed_seconds": time.perf_counter() - started,
    }
    np.savez_compressed(destination / "predictions.npz", allow_pickle=False, **arrays)
    write_json(destination / "result.json", result)
    return result


def write_repair_manifest(output, *, datasets, models, seeds, repetitions=100):
    """Record a fresh repair study and the complete frozen decision protocol."""
    output.mkdir(parents=True, exist_ok=False)
    manifest = {
        "created_at": datetime.now(UTC).isoformat(),
        "protocol": REPAIR_PROTOCOL,
        "datasets": list(datasets),
        "models": list(models),
        "seeds": list(seeds),
        "repetitions": repetitions,
        "coverages": COVERAGES,
        "caps": CAPS,
        "pair_looks": PAIR_LOOKS,
        "alpha": ALPHA,
        "proposals": proposal_specs(),
        **provenance(),
    }
    write_json(output / "manifest.json", manifest)
