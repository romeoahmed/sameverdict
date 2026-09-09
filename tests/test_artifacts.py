"""Evidence serialization is finite, unambiguous, and never overwrites a record."""

import pytest

from knowwhen.artifacts import read_json, write_json


@pytest.mark.parametrize(
    "content", ['{"x": NaN}', '{"x": Infinity}', '{"x": 1e999}', '{"x": 1, "x": 2}']
)
def test_ambiguous_or_nonfinite_json_is_rejected(tmp_path, content):
    """Default Python JSON permissiveness must not mask damaged evidence."""
    path = tmp_path / "record.json"
    path.write_text(content)
    with pytest.raises(ValueError):
        read_json(path)


def test_failed_serialization_and_repeated_writes_preserve_evidence(tmp_path):
    """Serialize before opening so invalid data cannot leave a partial result."""
    path = tmp_path / "record.json"
    with pytest.raises(ValueError):
        write_json(path, {"risk": float("nan")})
    assert not path.exists()
    value = {"risk": None, "label": "λ", "accepted": 0}
    write_json(path, value)
    with pytest.raises(FileExistsError):
        write_json(path, {})
    assert read_json(path) == value
