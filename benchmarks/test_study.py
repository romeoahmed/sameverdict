"""Check prefix counts, attainable scheduling extremes and the raw-free handoff."""

import csv
import json
import tarfile
from collections import defaultdict
from fractions import Fraction
from io import BytesIO
from itertools import permutations, product
from pathlib import Path

import pytest

from benchmarks.power import prefix_bounds
from benchmarks.study import fastest
from benchmarks.study.__main__ import collect
from benchmarks.study.report import report
from sameverdict import Plan, Rule, run


def test_prefix_probabilities_match_serial_review_and_funded_deadlines():
    population = (4, 1, 2)
    rule = Rule.sign_test(sum(population), 5, Fraction(1, 5))
    ids = tuple(range(rule.size))
    serial = Plan(rule, ids, capacity=1)
    funded = Plan(rule, ids, capacity=2, extra=rule.size - rule.minimum)
    # Repeated signs stand for different IDs, so keep repeated tuples.
    words = list(permutations((1, 1, 1, 1, 0, -1, -1), rule.size))
    stops, on_time = [], 0
    for word in words:

        def buy(keys: tuple[int, ...], values=word) -> dict[int, int]:
            return {i: values[i] for i in keys}

        receipt = run(serial, buy)
        stops.append((receipt.approved, receipt.labels))
        batched = run(funded, buy)
        on_time += batched.approved and batched.rounds <= 2
    for t in range(rule.size + 1):
        lo, hi = prefix_bounds(rule, population, t)
        assert lo == Fraction(sum(a and s <= t for a, s in stops), len(words))
        assert hi - lo == Fraction(sum(s > t for _, s in stops), len(words))
    assert prefix_bounds(rule, population, 4)[0] == Fraction(on_time, len(words))


def test_both_round_bounds_are_attained_at_every_stop():
    rule = Rule.sign_test(5, 5)
    plan = Plan(rule, tuple(range(rule.size)))
    rounds = defaultdict(list)
    for word in product((-1, 0, 1), repeat=rule.size):
        receipt = run(plan, lambda ids, votes=word: {i: votes[i] for i in ids})
        # With no allowance the bill identifies the serial stop.
        rounds[receipt.labels].append(receipt.rounds)

    fast = tuple(fastest(plan.schedule, rule.minimum))
    fixed = plan.schedule.checkpoints(rule.minimum)
    for stop in range(rule.minimum, rule.size + 1):
        assert min(rounds[stop]) == 1 + sum(t < stop for t in fast)
        assert max(rounds[stop]) == 1 + sum(t < stop for t in fixed)


def test_reviewer_can_recompute_a_partial_track_without_raw_data(
    tmp_path: Path, monkeypatch
):
    monkeypatch.chdir(tmp_path)
    data = Path("data")
    data.mkdir()
    (data / "wmt23.unavailable.json").write_text('{"zh-en":"absent","he-en":"absent"}')
    scores = (
        "A None\nB 5\nA 0\nB None\nA -1\nB 0\nA 0\nB 0\n"
        + "refA 0\nsynthetic_ref 0\n" * 4
    )
    with tarfile.open(data / "mtme.tgz", "w:gz") as archive:
        for name, content in {
            "references/en-de.refA.txt": "",
            "documents/en-de.docs": "news d\n" * 4,
            "human-scores/en-de.mqm.seg.score": scores,
        }.items():
            entry = tarfile.TarInfo(f"mt-metrics-eval-v2/wmt23/{name}")
            entry.size = len(content)
            archive.addfile(entry, BytesIO(content.encode()))
    collect("wmt23", "frozen")
    data.rename("private")
    runs = Path("runs")
    result = json.loads((runs / "wmt23.json").read_bytes())
    source = result["sources"]["en-de"]
    assert source["excluded"] == ["refA", "synthetic_ref"]
    assert [c["population"] for c in source["cases"]] == [[1, 1, 0]]
    with pytest.raises(ValueError, match="revision"):
        report("different")
    report("frozen")
    with (runs / "cases.csv").open() as f:
        row = next(csv.DictReader(f))
    assert (row["total"], row["eligible"], row["full_labels"]) == ("4", "2", "4")
    assert Fraction(row["approval"]) == 1
    with (runs / "summary.csv").open() as f:
        row = next(csv.DictReader(f))
    assert (row["sources"], row["planned"], row["census_cases"]) == ("1", "3", "1")
