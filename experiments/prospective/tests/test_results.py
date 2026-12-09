"""Check exact binomial inversion and the fixed-batch summaries on synthetic cells."""

import csv
import json
from fractions import Fraction
from math import comb, log, sqrt
from pathlib import Path

import pytest

from ..results import (
    INDIVIDUAL,
    RANKS,
    EarlyStops,
    Pair,
    Trial,
    clopper_pearson,
    paired,
    summarize,
)


@pytest.mark.parametrize(("k", "n"), [(0, 10), (2, 11), (9, 11), (512, 512)])
def test_clopper_pearson_by_binomial_definition(k: int, n: int) -> None:
    """Each interior boundary brackets the specified tail within one printed unit."""
    lower, upper = clopper_pearson(k, n)
    unit = Fraction(1, 1_000_000)

    def survival(p: Fraction, count: int) -> Fraction:
        return sum(
            (comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(count, n + 1)),
            Fraction(),
        )

    for count, boundary in ((k, lower), (n - k, 1 - upper)):
        p = round(boundary * 1_000_000) * unit
        if count:
            assert survival(p, count) <= Fraction(1, 40)
            assert survival(p + unit, count) >= Fraction(1, 40)
        else:
            assert p == 0


def test_contrasts_pair_ranks_and_use_independent_repetition_count() -> None:
    """Discordances identify alignment and the interval has four independent ranks."""
    a = Trial(bytes([1, 1, 0, 1]), bytes([0, 2, 2, 1]))
    b = Trial(bytes([0, 1, 1, 0]), bytes([1, 2, 0, 0]))
    c = Trial(bytes([0, 0, 1, 1]), bytes([1, 0, 0, 0]))
    result = paired([Pair(a, b, 2), Pair(c, b, 4)])
    assert (result["only_a"], result["only_b"]) == (3, 2)
    assert result["delta_approval"] == "0.125000"
    assert result["delta_cost"] == "0.000000"
    # A larger number of cells cannot narrow the fixed 512-rank interval.
    wide = paired([Pair(a, b, 2)] * 40)
    assert wide["approval_lo"] == "-1.000000"
    assert wide["approval_hi"] == "1.000000"
    clean = Trial(bytes(512), bytes(512))
    width = 2 * sqrt(log(40) / 1024)
    precise = paired([Pair(clean, clean, 32)] * 2)
    assert width <= float(precise["approval_hi"]) < width + 1e-6
    assert 32 * width <= float(precise["cost_hi"]) < 32 * width + 1e-6


def _write(path: Path, rows: list[dict]) -> None:
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)


def _read(path: Path) -> list[dict[str, str]]:
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def test_complete_cells_and_paired_arms_from_verified_transcripts(
    tmp_path: Path,
) -> None:
    """Unequal-coverage outputs retain signs, controls and affordable cells."""
    source = tmp_path / "verified"
    source.mkdir()
    base, screen, trials = [], [], []
    for old, delta, binary in (("RF65", 2, 1), ("LR65", -1, 0)):
        key = {
            "dataset": "uci224",
            "target": "9",
            "block": 0,
            "old": old,
            "new": "RF85",
            "loss": "0-1",
        }
        totals = {"q_old": 65, "q_new": 85, "n": 100}
        base.append(
            key
            | totals
            | {
                "gain": delta,
                "old_loss": 5 + delta,
                "new_loss": 5,
                "old_coverage": "13/20",
                "new_coverage": "17/20",
                "old_error_rate": "1/65",
                "new_error_rate": "1/85",
                "old_mean_loss": str(Fraction(5 + delta, 100)),
                "new_mean_loss": "1/20",
                "mean_gain": str(Fraction(delta, 100)),
                "old_errors": 1,
                "new_errors": 1,
                "id_cov": "",
                "difficulty_cov": "",
                "random_cov": "",
            }
        )
        screen.append(
            key
            | totals
            | {
                "two_point": binary,
                "diag8": 0,
                "B32": "primary",
                "B64": "primary",
                "B128": "affordable",
            }
        )
        for budget in (32, 64, 128):
            for method in INDIVIDUAL:
                approved = [1] * (RANKS // 4) + [0] * (3 * RANKS // 4)
                trials.append(
                    key
                    | {
                        "method": method,
                        "budget": budget,
                        "approved": approved,
                        "cost": [budget // 2] * RANKS,
                        "reason": ["certified" if a else "budget" for a in approved],
                    }
                )
    s, b, out = tmp_path / "screen.csv", tmp_path / "base.csv", tmp_path / "out"
    _write(s, screen)
    _write(b, base)
    shard = source / "example.jsonl"
    shard.write_text("".join(json.dumps(t) + "\n" for t in reversed(trials)))
    summarize(source, b, out, s)
    cells = _read(out / "v03-cells.csv")
    assert len(cells) == 2 * 3 * 4
    switch = next(r for r in cells if r["old"] == "LR65" and r["method"] == "switch")
    assert switch["realized_gain"] == "-0.010000"
    assert switch["false_approvals"] == "512"
    assert switch["mean_labels"] == "0.000000"
    groups = _read(out / "v03-groups.csv")
    all_primary = next(
        r
        for r in groups
        if (r["target"], r["sign"], r["status"], r["method"])
        == ("all", "all", "primary", "individual/anytime")
    )
    assert all_primary["cells"] == "4"
    assert all_primary["realized_gain"] == "0.001250"
    assert all_primary["missed_gain"] == "0.007500"
    assert all_primary["false_approvals"] == "256"
    assert not any(r["sign"] == "tie" for r in groups)
    arms = _read(out / "v03-coverage.csv")
    assert (arms[0]["cross_support"], arms[0]["threshold_support"]) == (
        "heterogeneous",
        "two-point",
    )
    repeat = tmp_path / "repeat"
    shard.write_text("".join(json.dumps(t) + "\n" for t in trials))
    summarize(source, b, repeat, s)
    assert {p.name: p.read_bytes() for p in out.iterdir()} == {
        p.name: p.read_bytes() for p in repeat.iterdir()
    }
    shard.write_text("".join(json.dumps(t) + "\n" for t in trials[1:]))
    with pytest.raises(ValueError, match="Expected 12 verified cells"):
        summarize(source, b, out, s)

    trials[0]["reason"].pop()
    shard.write_text("".join(json.dumps(t) + "\n" for t in trials))
    with pytest.raises(ValueError, match="Invalid stop reasons"):
        summarize(source, b, out, s)


def test_exact_savings_require_a_cheaper_determined_stop() -> None:
    """Equal-cost decisions and successful statistical tests cannot claim savings."""
    anytime = Trial(
        bytes([0, 1, 0, 1, 0]), bytes([1, 2, 3, 1, 5]), bytes([1, 1, 1, 0, 1])
    )
    terminal = Trial(bytes(5), bytes([4, 5, 3, 4, 7]))
    assert EarlyStops.compare(anytime, terminal) == EarlyStops(2, 1, 5, 3)


def test_rank_costs_above_one_byte() -> None:
    """Label counts keep their full integer precision across all repetitions."""
    row = {"approved": [1] * RANKS, "cost": [512] * RANKS, "reason": ["census"] * RANKS}
    assert Trial.parse(row, 512).cost == (512,) * RANKS
