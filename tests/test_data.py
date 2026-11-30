"""Archive parsing preserves source labels and deduplicates before splitting."""

import hashlib
from zipfile import ZipFile

import numpy as np
import pytest
from numpy.testing import assert_array_equal

from knowwhen.data import UCI_FILES, load_dataset, split_indices


@pytest.mark.parametrize(
    ("name", "content", "features", "labels"),
    [
        ("htru2", "3,4,0\r1,2,1\r3,4,1\r", [[3, 4], [1, 2]], [0, 1]),
        ("magic", "1,2,h\n3,4,g\n1,2,g\n", [[1, 2], [3, 4]], [1, 0]),
        ("letter", "Z,1,2\r\nA,3,4\r\nB,1,2\r\n", [[1, 2], [3, 4]], [25, 0]),
    ],
)
def test_uci_schema_newlines_and_first_feature_occurrence(
    tmp_path, monkeypatch, name, content, features, labels
):
    """Mixed labels and CR/CRLF files follow source order, including conflicts."""
    directory = tmp_path / "uci"
    directory.mkdir()
    archive_path = directory / f"{name}.zip"
    with ZipFile(archive_path, "w") as archive:
        archive.writestr("table.csv", content)
    digest = hashlib.sha256(archive_path.read_bytes()).hexdigest()
    monkeypatch.setitem(UCI_FILES, name, ("unused", "table.csv", digest, (3, 3)))
    dataset = load_dataset(name, cache=tmp_path)
    assert_array_equal(dataset.features, features)
    assert_array_equal(dataset.labels, labels)
    assert np.issubdtype(dataset.labels.dtype, np.integer)


def test_only_verified_downloads_enter_the_cache(tmp_path, monkeypatch):
    """A failed checksum can be retried and a verified cache works offline."""
    source = tmp_path / "source.zip"
    with ZipFile(source, "w") as archive:
        archive.writestr("table.csv", "1,2,0\n3,4,1\n")
    valid = source.read_bytes()
    monkeypatch.setitem(
        UCI_FILES,
        "htru2",
        (source.as_uri(), "table.csv", hashlib.sha256(valid).hexdigest(), (2, 3)),
    )
    source.write_bytes(b"incomplete")
    with pytest.raises(ValueError, match="checksum"):
        load_dataset("htru2", cache=tmp_path)
    assert not (tmp_path / "uci/htru2.zip").exists()
    source.write_bytes(valid)
    first = load_dataset("htru2", cache=tmp_path)
    source.unlink()
    assert_array_equal(load_dataset("htru2", cache=tmp_path).features, first.features)
    (tmp_path / "uci/htru2.zip").write_bytes(b"damaged")
    with pytest.raises(ValueError, match="checksum"):
        load_dataset("htru2", cache=tmp_path)


def test_split_is_a_reproducible_partition():
    """Each original sample belongs to exactly one split, with every class present."""
    seed = 41
    labels = np.tile(np.arange(3), 100)
    split = split_indices(labels, seed=seed)
    again = split_indices(labels, seed=seed)
    partitions = split.partitions()
    assert_array_equal(
        np.sort(np.concatenate(list(partitions.values()))), np.arange(len(labels))
    )
    for name, per_class in (
        ("train", 50),
        ("reference", 20),
        ("validation", 15),
        ("test", 15),
    ):
        indices = partitions[name]
        assert_array_equal(indices, getattr(again, name))
        assert_array_equal(np.bincount(labels[indices]), [per_class] * 3)
