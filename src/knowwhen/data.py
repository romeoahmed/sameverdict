"""Fixed datasets and disjoint, stratified experimental partitions."""

import hashlib
from dataclasses import dataclass
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

import numpy as np
from sklearn.datasets import fetch_covtype, load_digits, make_moons
from sklearn.model_selection import train_test_split

DATASETS = ("local_noise", "uniform_noise", "moons", "digits", "covertype")
EXTRA_DATASETS = ("spambase", "banknote")
UCI_FILES = {
    "spambase": (
        "https://archive.ics.uci.edu/static/public/94/spambase.zip",
        "spambase.data",
        "813ac1df8effac70463c09c9c4b11e8803eefcab54771af66150852bcdcd1636",
        (4601, 58),
    ),
    "banknote": (
        "https://archive.ics.uci.edu/static/public/267/banknote%2Bauthentication.zip",
        "data_banknote_authentication.txt",
        "1e2acd9a2085fadf3d8145c12d3d22af853320d52294a6590c2eaf75fdc05227",
        (1372, 5),
    ),
}


def _load_uci(name, cache):
    url, member, expected_hash, shape = UCI_FILES[name]
    path = cache / "uci" / f"{name}.zip"
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        with urlopen(url, timeout=60) as response:
            content = response.read()
        if hashlib.sha256(content).hexdigest() != expected_hash:
            msg = f"Unexpected UCI archive checksum: {name}."
            raise ValueError(msg)
        path.write_bytes(content)
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected_hash:
        msg = f"UCI cache checksum mismatch: {path}."
        raise ValueError(msg)
    with ZipFile(path) as archive, archive.open(member) as stream:
        values = np.loadtxt(stream, delimiter=",")
    if values.shape != shape or not np.isfinite(values).all():
        msg = f"Unexpected UCI numeric table: {name}."
        raise ValueError(msg)
    if not np.isin(values[:, -1], [0, 1]).all():
        msg = f"Expected binary UCI labels: {name}."
        raise ValueError(msg)
    # Feature-only deduplication keeps the first source row, without choosing by
    # outcome. This avoids identical feature vectors crossing the four splits.
    _, first = np.unique(values[:, :-1], axis=0, return_index=True)
    values = values[np.sort(first)]
    return values[:, :-1], values[:, -1]


@dataclass(frozen=True, slots=True)
class Dataset:
    """Numeric features and contiguous zero-based class labels."""

    name: str
    features: np.ndarray
    labels: np.ndarray


@dataclass(frozen=True, slots=True)
class Split:
    """Indices into a dataset, preserving sample identity for leakage audits."""

    train: np.ndarray
    reference: np.ndarray
    validation: np.ndarray
    test: np.ndarray


def split_indices(labels, *, seed):
    """Partition approximately 50/20/15/15 with stratification at every step."""
    indices = np.arange(len(labels))
    train, rest = train_test_split(
        indices, test_size=0.5, stratify=labels, random_state=seed
    )
    reference, rest = train_test_split(
        rest, train_size=0.4, stratify=labels[rest], random_state=seed + 1
    )
    validation, test = train_test_split(
        rest, test_size=0.5, stratify=labels[rest], random_state=seed + 2
    )
    return Split(train, reference, validation, test)


def load_dataset(name, *, cache=Path("data")):
    """Load a fixed benchmark; Covertype and UCI extensions download once.

    Synthetic data use a fixed generation seed independent of split seeds.
    Local and uniform noise share the same features and expected flip rate.
    Covertype uses a fixed stratified 20,000-row subset of the original data.
    """
    rng = np.random.default_rng(2026)
    if name in {"local_noise", "uniform_noise"}:
        features = rng.uniform(-2, 2, size=(6000, 2))
        clean = features[:, 0] > 0
        # A strip contains noisy labels even far from the decision boundary.
        # Uniform noise is a matched negative control for locality.
        noise = np.where(features[:, 1] > 0.5, 0.4, 0.02)
        if name == "uniform_noise":
            noise = np.full(len(features), 0.375 * 0.4 + 0.625 * 0.02)
        labels = np.logical_xor(clean, rng.random(len(features)) < noise).astype(int)
    elif name == "moons":
        features, labels = make_moons(n_samples=6000, noise=0.25, random_state=2026)
    elif name == "digits":
        features, labels = load_digits(return_X_y=True)
    elif name == "covertype":
        features, labels = fetch_covtype(data_home=cache, return_X_y=True)
        selected, _ = train_test_split(
            np.arange(len(labels)),
            train_size=20000,
            stratify=labels,
            random_state=2026,
        )
        features, labels = features[selected], labels[selected] - 1
    elif name in EXTRA_DATASETS:
        features, labels = _load_uci(name, cache)
    else:
        msg = f"Unknown dataset: {name}. Choose from {DATASETS + EXTRA_DATASETS}."
        raise ValueError(msg)
    return Dataset(
        name, np.asarray(features, dtype=float), np.asarray(labels, dtype=int)
    )
