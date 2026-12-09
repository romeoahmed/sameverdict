"""Evaluator-side tests use only synthetic selected and deliberately opaque labels."""

from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

import pytest

from .. import reveal
from ..reveal import acs_labels, covariance, sensor_labels


def test_selected_income_only(tmp_path: Path) -> None:
    """Only selected incomes are parsed, with a strict threshold and missing gate."""
    with ZipFile(tmp_path / "csv_pfl.zip", "w") as z:
        z.writestr(
            "psam_p12.csv",
            b"SERIALNO,SPORDER,PINCP\na,1,50000\na,2,50001\nb,1,\nc,1,\xff\n",
        )
    wanted = {("FL", "a", 1): 0, ("FL", "a", 2): 1}
    assert acs_labels(tmp_path, "FL", set(wanted)) == wanted
    with pytest.raises(ValueError, match="Missing income"):
        acs_labels(tmp_path, "FL", {("FL", "b", 1)})
    with pytest.raises(ValueError, match="Missing selected"):
        acs_labels(tmp_path, "FL", {("FL", "absent", 1)})


def test_selected_gas_only(tmp_path: Path) -> None:
    """Class tokens outside the sealed lines never reach the outcome decoder."""
    with ZipFile(tmp_path / "gas.zip", "w") as z:
        for period in range(1, 11):
            z.writestr(f"Dataset/batch{period}.dat", b"6 1:3\n\xff 1:4\n1:5\n")
    assert sensor_labels(tmp_path, 6, {(6, 1)}) == {(6, 1): 6}
    for line in (2, 3):
        with pytest.raises(ValueError, match="invalid selected class"):
            sensor_labels(tmp_path, 6, {(6, line)})


def test_sampling_covariance_changes_with_matching() -> None:
    """Compare the three-pair sample covariance with its defining centered sum."""
    truth = [0] * 6
    old, new = {0: 1, 1: 0, 2: 0}, {3: 1, 4: 0, 5: 0}
    assert covariance([(0, 3), (1, 4), (2, 5)], old, new, truth) == Fraction(1, 3)
    assert covariance([(0, 4), (1, 5), (2, 3)], old, new, truth) == Fraction(-1, 6)


@pytest.mark.parametrize("pairs", [[], [(0, 1)]])
def test_covariance_requires_two_pairs(pairs: list[tuple[int, int]]) -> None:
    """A sample covariance is undefined for fewer than two pairs."""
    with pytest.raises(ValueError, match="two pairs"):
        covariance(pairs, {0: 1}, {1: 0}, [0, 0])


def test_census_includes_label_independent_changes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """One accepted action has constant loss; another still needs a label."""
    monkeypatch.setattr(reveal, "ASYMMETRIC", ((0, 1), (0, 0)))
    batch = {
        "dataset": "acs2018",
        "target": "FL",
        "block": 0,
        "truth": [0, 0],
        "plan": {
            "accepted": {"LR65": [], "RF85": [0, 1]},
            "predictions": {"LR": {"class": [0, 1]}, "RF": {"class": [0, 1]}},
        },
        "designs": [{"old": "LR65", "new": "RF85", "loss": "income"}],
    }
    (row,) = reveal.baseline(batch)
    assert row["gain"] == Fraction(-1, 2)
