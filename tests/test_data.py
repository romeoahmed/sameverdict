"""Archive parsing preserves source labels and deduplicates before splitting."""

import hashlib
from zipfile import ZipFile

import numpy as np
import pytest
from hypothesis import given
from hypothesis import strategies as st
from numpy.testing import assert_array_equal

from knowwhen.data import UCI_FILES, load_dataset, split_indices


@pytest.mark.parametrize(
    ("name", "content", "features", "labels"),
    [
        ("htru2", "1,2,0\r3,4,1\r1,2,1\r", [[1, 2], [3, 4]], [0, 1]),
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
    archive_path.write_bytes(b"damaged")
    with pytest.raises(ValueError, match="checksum"):
        load_dataset(name, cache=tmp_path)


@given(st.integers(0, 10000))
def test_split_is_a_reproducible_partition(seed):
    """Each original sample belongs to exactly one split, with every class present."""
    labels = np.tile(np.arange(3), 100)
    split = split_indices(labels, seed=seed)
    again = split_indices(labels, seed=seed)
    arrays = [split.train, split.reference, split.validation, split.test]
    assert_array_equal(np.sort(np.concatenate(arrays)), np.arange(len(labels)))
    assert_array_equal(split.test, again.test)
    for indices in arrays:
        assert_array_equal(np.unique(labels[indices]), [0, 1, 2])
