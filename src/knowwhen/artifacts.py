"""Read and write trial evidence and record source provenance."""

import hashlib
import json
import math
import platform
from importlib.metadata import version
from itertools import product
from pathlib import Path


def digest(path):
    """Return a file's SHA-256 digest."""
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def file_digests(directory, filenames):
    """Fingerprint a known set of files relative to one evidence directory."""
    return {name: digest(directory / name) for name in filenames}


def read_json(path):
    """Read standards-compliant JSON, rejecting nonfinite numbers and duplicate keys."""

    def reject_constant(value):
        raise ValueError(f"Nonfinite JSON constant: {value}.")

    def finite_float(value):
        number = float(value)
        if not math.isfinite(number):
            raise ValueError(f"Nonfinite JSON number: {value}.")
        return number

    def unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"Duplicate JSON key: {key}.")
            result[key] = value
        return result

    return json.loads(
        Path(path).read_text(encoding="utf-8"),
        parse_constant=reject_constant,
        parse_float=finite_float,
        object_pairs_hook=unique_object,
    )


def write_json(path, value):
    """Write strict UTF-8 JSON to a fresh evidence file."""
    content = json.dumps(value, indent=2, allow_nan=False) + "\n"
    with Path(path).open("x", encoding="utf-8") as stream:
        stream.write(content)


def load_run(source):
    """Load the manifest's complete trial product with consistent dataset identities."""
    source = Path(source)
    manifest = read_json(source / "manifest.json")
    for key in ("datasets", "models", "seeds"):
        values = manifest.get(key)
        if (
            not isinstance(values, list)
            or not values
            or len(values) != len(set(values))
        ):
            raise ValueError(f"Manifest {key} must be nonempty and unique.")
    if any(
        type(seed) is not int or not 0 <= seed < 2**32 - 2 for seed in manifest["seeds"]
    ):
        raise ValueError("Manifest seeds must fit the three deterministic splits.")
    expected = set(product(manifest["datasets"], manifest["models"], manifest["seeds"]))
    actual, fingerprints, results = set(), {}, []
    paths = sorted(source.glob("*/*/*/result.json"))
    for path in paths:
        result = read_json(path)
        identity = (result["dataset"], result["model"], result["seed"])
        if (
            identity in actual
            or path
            != source / identity[0] / identity[1] / str(identity[2]) / "result.json"
        ):
            raise ValueError(f"Duplicate or misplaced trial: {path}.")
        actual.add(identity)
        fingerprint = result["dataset_sha256"]
        if len(fingerprint) != 64 or any(
            c not in "0123456789abcdef" for c in fingerprint
        ):
            raise ValueError(f"Invalid dataset fingerprint: {path}.")
        if fingerprints.setdefault(identity[0], fingerprint) != fingerprint:
            raise ValueError(f"Dataset changed within the run: {identity[0]}.")
        results.append(result)
    if actual != expected:
        raise ValueError(
            f"Incomplete or unexpected trials: missing={expected - actual}, "
            f"extra={actual - expected}."
        )
    return manifest, results, paths


def audit_partitions(arrays, result, *, final):
    """Require nonempty disjoint sample identities and aligned binary errors."""
    import numpy as np

    names = ("train", "reference", "validation", final)
    partitions = [arrays[name] for name in names]
    for name, indices in zip(names, partitions, strict=True):
        if (
            indices.ndim != 1
            or not np.issubdtype(indices.dtype, np.integer)
            or not len(indices)
            or len(indices) != result["split_sizes"][name]
        ):
            raise ValueError("Partition identities or sizes are invalid.")
        if name != "train":
            errors = arrays[f"{name}_errors"]
            if errors.shape != indices.shape or not np.isin(errors, [0, 1]).all():
                raise ValueError("Expected aligned binary partition errors.")
    if not np.array_equal(
        np.sort(np.concatenate(partitions)), np.arange(result["samples"])
    ):
        raise ValueError("Partitions must cover every sample exactly once.")


def provenance():
    """Describe the current source, configuration, and numerical environment."""
    return {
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
