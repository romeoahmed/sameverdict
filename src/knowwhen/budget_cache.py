"""Train-fitted prediction caches and the label packets released for selection."""

import warnings
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from knowwhen.artifacts import file_digests, read_json, write_json
from knowwhen.budget_protocol import MODEL, allocation, validate_config
from knowwhen.data import load_dataset, split_indices
from knowwhen.fitting import fit_predictor

CACHE_PROTOCOL = "knowwhen-fixed-predictions-v1"
PARTITIONS = ("train", "reference", "validation", "deployment")
CACHE_FILES = ("predictions.npz", "private_labels.npz")


def _cache_identity(config):
    return {
        "dataset": config["dataset"],
        "model": MODEL,
        **{key: config[key] for key in ("split_seed", "pool_seed", "tie_seed")},
    }


def _load_npz(path):
    with np.load(path, allow_pickle=False) as archive:
        return dict(archive)


def _sample_orders(partitions, config):
    """Reproduce the four permutations in their declared RNG draw order."""
    pools = np.random.default_rng(config["pool_seed"])
    ties = np.random.default_rng(config["tie_seed"])
    return {
        "reference_order": pools.permutation(len(partitions["reference"])),
        "validation_order": pools.permutation(len(partitions["validation"])),
        "validation_tie_keys": ties.permutation(len(partitions["validation"])),
        "deployment_tie_keys": ties.permutation(len(partitions["deployment"])),
    }


def prepare_cache(config, destination, *, data_cache=Path("data")):
    """Fit once on Train; persist fixed public arrays and a separate label bank."""
    validate_config(config)
    destination = Path(destination)
    if destination.exists():
        raise FileExistsError(destination)
    with warnings.catch_warnings(record=True) as caught, threadpool_limits(limits=1):
        dataset = load_dataset(config["dataset"], cache=Path(data_cache))
        split = split_indices(dataset.labels, seed=config["split_seed"])
        predictor, geometry = fit_predictor(dataset, split, MODEL, config["split_seed"])
        partitions = split.partitions(final="deployment")
        public = {}
        private = {}
        for name, indices in partitions.items():
            public[f"{name}_ids"] = indices
            private[f"{name}_labels"] = dataset.labels[indices]
            if name == "train":
                continue
            features = dataset.features[indices]
            public[f"{name}_features"] = features
            public[f"{name}_geometry"] = geometry.transform(features)
            probabilities = predictor.predict_proba(features)
            public[f"{name}_probabilities"] = probabilities
            public[f"{name}_predictions"] = predictor.classes_[
                np.argmax(probabilities, axis=1)
            ]
        public["classes"] = predictor.classes_.copy()
        public.update(_sample_orders(partitions, config))
    destination.mkdir(parents=True)
    np.savez_compressed(destination / "predictions.npz", **public)
    np.savez_compressed(destination / "private_labels.npz", **private)
    manifest = {
        "protocol": CACHE_PROTOCOL,
        "identity": _cache_identity(config),
        "dataset_sha256": dataset.fingerprint(),
        "samples": len(dataset.labels),
        "files": file_digests(destination, CACHE_FILES),
    }
    if caught:
        manifest["warnings"] = [str(item.message) for item in caught]
    write_json(destination / "manifest.json", manifest)


def validate_cache(source, config):
    """Check identity, hashes, partition coverage, shapes, probabilities, and IDs."""
    validate_config(config)
    source = Path(source)
    manifest = read_json(source / "manifest.json")
    if manifest["protocol"] != CACHE_PROTOCOL:
        raise ValueError("Unexpected prediction-cache protocol.")
    if manifest["identity"] != _cache_identity(config):
        raise ValueError("Cache identity does not match configuration.")
    if manifest["files"] != file_digests(source, CACHE_FILES):
        raise ValueError("Prediction cache checksum mismatch.")
    public, private = (_load_npz(source / name) for name in CACHE_FILES)
    partitions = {name: public[f"{name}_ids"] for name in PARTITIONS}
    classes = public["classes"]
    if not np.array_equal(classes, np.arange(len(classes))) or len(classes) < 2:
        raise ValueError("Invalid classifier classes.")
    geometry_dimensions = set()
    feature_dimensions = set()
    for name, ids in partitions.items():
        labels = private[f"{name}_labels"]
        if (
            ids.ndim != 1
            or not np.issubdtype(ids.dtype, np.integer)
            or not len(ids)
            or labels.shape != ids.shape
            or not np.isin(labels, classes).all()
        ):
            raise ValueError(f"Invalid partition: {name}.")
        if name == "train":
            continue
        for key in ("features", "geometry", "probabilities"):
            value = public[f"{name}_{key}"]
            if (
                value.ndim != 2
                or value.shape[1] == 0
                or len(value) != len(ids)
                or not np.isfinite(value).all()
            ):
                raise ValueError(f"Invalid array: {name}_{key}.")
        feature_dimensions.add(public[f"{name}_features"].shape[1])
        geometry_dimensions.add(public[f"{name}_geometry"].shape[1])
        probabilities = public[f"{name}_probabilities"]
        if (
            probabilities.shape[1] != len(classes)
            or np.any(probabilities < 0)
            or np.any(probabilities > 1)
            or not np.allclose(probabilities.sum(axis=1), 1, rtol=0, atol=1e-12)
            or not np.array_equal(
                public[f"{name}_predictions"], classes[probabilities.argmax(axis=1)]
            )
        ):
            raise ValueError(f"Invalid fixed predictions: {name}.")
    if not np.array_equal(
        np.sort(np.concatenate(tuple(partitions.values()))),
        np.arange(manifest["samples"]),
    ):
        raise ValueError("Partitions must cover the dataset exactly once.")
    if len(feature_dimensions) != 1 or len(geometry_dimensions) != 1:
        raise ValueError("Feature/geometry dimensions do not align across partitions.")
    for key, expected in _sample_orders(partitions, config).items():
        order = public[key]
        if not np.issubdtype(order.dtype, np.integer) or not np.array_equal(
            order, expected
        ):
            raise ValueError(f"Cached order differs from its seed: {key}.")
    return manifest, public, private


def build_inputs(public, private, config):
    """Build an independent restricted packet from one validated cache."""
    budget = allocation(config)
    result = {"classes": public["classes"].copy()}
    for source_name, target, count in (
        ("reference", "history", budget["history"]),
        ("validation", "validation", budget["validation"]),
        ("deployment", "deployment", len(public["deployment_ids"])),
    ):
        if count > len(public[f"{source_name}_ids"]):
            raise ValueError("The requested labeled prefix exceeds the available pool.")
        positions = (
            np.arange(count)
            if source_name == "deployment"
            else public[f"{source_name}_order"][:count]
        )
        for key in ("ids", "features", "geometry", "probabilities", "predictions"):
            result[f"{target}_{key}"] = public[f"{source_name}_{key}"][positions]
        if source_name != "deployment":
            labels = private[f"{source_name}_labels"][positions]
            result[f"{target}_labels"] = labels
            result[f"{target}_errors"] = (
                labels != result[f"{target}_predictions"]
            ).astype(int)
        if source_name in ("validation", "deployment"):
            result[f"{target}_tie_keys"] = public[f"{source_name}_tie_keys"][positions]
    for value in result.values():
        value.flags.writeable = False
    return result


def write_packet(destination, inputs, config):
    """Export exactly the arrays released to selection."""
    destination.mkdir(parents=True, exist_ok=False)
    np.savez_compressed(destination / "input_B.npz", **inputs)
    write_json(destination / "config.json", config)
