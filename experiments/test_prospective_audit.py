"""Check paid, serialized and replayed v0.3 trials on synthetic policies."""

import gzip
import json
from pathlib import Path

import pytest

from knowwhen import Diff, Event, Result, freeze

from .prospective import candidates
from .prospective_audit import Shard, check_offers, design_for, run_shard
from .prospective_inputs import save


def _batch() -> dict:
    ids = {
        "LR80": [0, 1, 2, 3],
        "RF80": [1, 3, 4, 5],
        "LR65": [0, 1, 2],
        "RF65": [1, 3, 4],
        "RF85": [0, 1, 3, 4, 5],
    }
    lr, rf = [0, 0, 0, 1, 0, 0], [0, 1, 0, 1, 1, 1]
    models = {
        "LR": {"class": lr, "score": [0.6, 0.8, 0.9, 0.7, 0.8, 0.9]},
        "RF": {"class": rf, "score": [0.7, 0.8, 0.9, 0.8, 0.9, 0.6]},
    }
    policies = {
        n: {i: (lr if n.startswith("LR") else rf)[i] for i in v} for n, v in ids.items()
    }
    scores = {
        m: {i: 1 - p for i, p in enumerate(v["score"])} for m, v in models.items()
    }
    _, designs = candidates("acs2018", "FL", 0, 6, policies, scores)
    return {
        "dataset": "acs2018",
        "target": "FL",
        "block": 0,
        "truth": [0, 1, 1, 1, 1, 0],
        "plan": {"predictions": models, "accepted": ids},
        "designs": designs,
        "matching": {"LR80-RF80": [[0, 5], [2, 4]], "RF80-LR80": [[4, 2], [5, 0]]},
        "master": "01" * 32,
    }


def test_signed_random_matching_in_both_directions() -> None:
    """Signed forward and inverse bijections determine pair order independently."""
    batch = _batch()
    for design in batch["designs"][:2]:
        diff = design_for(batch, design, "random")
        assert isinstance(diff, Diff)
        pairs = [[u.old_id, u.new_id] for u in diff.pairs]
        assert pairs == batch["matching"][f"{design['old']}-{design['new']}"]
    batch["matching"]["LR80-RF80"][1][1] = 5
    with pytest.raises(ValueError, match="difficulty"):
        design_for(batch, batch["designs"][0], "random")


@pytest.mark.parametrize("matching", ["id", "individual"])
def test_isolated_purchase_round_trip_and_tamper_rejection(
    tmp_path: Path, matching: str
) -> None:
    """Every isolated result survives serialization; a changed paid label fails."""
    for d in ("batches", "transcripts", "verified", "replay"):
        (tmp_path / d).mkdir()
    source = tmp_path / "batches" / "test.json"
    save(source, _batch())
    shard = Shard(source, 0, matching, 3, "synthetic")
    first, second = tmp_path / "verified", tmp_path / "replay"
    count = run_shard(shard, first, replay=False, repetitions=4)
    assert count == run_shard(shard, second, replay=True, repetitions=4)
    assert (first / "synthetic.jsonl").read_bytes() == (
        second / "synthetic.jsonl"
    ).read_bytes()

    raw = tmp_path / "transcripts" / "synthetic.jsonl.gz"
    with gzip.open(raw, "rt") as f:
        records = [json.loads(line) for line in f]
    records[1][2][2][0][-1] ^= 1
    with gzip.open(raw, "wt") as f:
        f.writelines(json.dumps(row) + "\n" for row in records)
    for destination, replay in ((first, False), (second, True)):
        with pytest.raises(ValueError, match=r"labels differ|transcript differs"):
            run_shard(shard, destination, replay=replay, repetitions=4)


def test_pooled_offer_differs_from_terminal_and_funded_census() -> None:
    """One rank offers a pair first under pooling and a single first otherwise."""
    diff = freeze({0: 0, 1: 0, 2: 0}, {0: 1, 3: 0, 4: 0})
    pair = Result((Event("P", 0, (0, 0)),), False, "budget")
    single = Result((Event("S", 0, (0,)),), False, "budget")
    check_offers(diff, pair, 4, 5, "pooled")
    for budget, method in ((4, "terminal"), (5, "pooled")):
        check_offers(diff, single, budget, 5, method)
        with pytest.raises(ValueError, match="offered draw prefix"):
            check_offers(diff, pair, budget, 5, method)
