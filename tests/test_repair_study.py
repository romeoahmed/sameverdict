"""Selection isolation, partial-label decisions, and repair evidence integrity."""

import json
import shutil

import numpy as np
import pytest

from knowwhen.data import load_dataset
from knowwhen.evidence import audit_run
from knowwhen.protocol import proposal_specs
from knowwhen.repair import Replacement, audit_replacement, choose_replacement
from knowwhen.repair_report import summarize_repairs
from knowwhen.repair_study import (
    run_repair_trial,
    write_repair_manifest,
)
from knowwhen.report import build_report


@pytest.fixture(scope="module")
def repair_run(tmp_path_factory):
    """Share one real fitted run; damage tests copy it before editing."""
    source = tmp_path_factory.mktemp("repair") / "run"
    write_repair_manifest(
        source, datasets=["digits"], models=["logistic"], seeds=[90], repetitions=4
    )
    run_repair_trial(
        load_dataset("digits"), model="logistic", seed=90, output=source, repetitions=4
    )
    return source


def test_identical_proposals_keep_baseline():
    """A larger candidate bank cannot manufacture improvement from equal scores."""
    scores = np.tile(np.arange(100, dtype=float), (len(proposal_specs()), 1))
    selected = choose_replacement(
        scores, np.arange(100) % 2, coverage=0.8, tie_order=np.arange(100)
    )
    assert selected["baseline"] == selected["proposal"] == 0
    assert selected["cap"] == 0


def test_unqueried_labels_cannot_change_an_early_paired_decision():
    """Change every unseen label after the selected stopping time, then replay."""
    size = 128
    change = Replacement(
        np.arange(2 * size) < size, np.arange(size), np.arange(size, 2 * size)
    )
    errors = np.concatenate((np.ones(size, dtype=int), np.zeros(size, dtype=int)))
    order = np.arange(size)[None, :]
    original = audit_replacement(change, errors, order, order)
    decision = original["records"][0]["decisions"]["paired"]
    assert decision["approved"]
    assert decision["pairs"] < size
    changed = errors.copy()
    changed[decision["pairs"] : size] = 0
    changed[size + decision["pairs"] :] = 1
    replay = audit_replacement(change, changed, order, order)
    assert replay["records"][0]["decisions"]["paired"] == decision


def test_repair_pipeline_replays_and_reports(repair_run, tmp_path):
    """The public audit/report path covers real proposals and every audit variant."""
    manifest, results, _ = audit_run(repair_run)
    assert manifest["protocol"] == "paired-repair-v1"
    rows = summarize_repairs(results)
    assert len(rows) == 12
    report = tmp_path / "report"
    build_report(repair_run, report)
    assert json.loads((report / "summary.json").read_text()) == rows
    assert (report / "repair.png").stat().st_size > 0
    with pytest.raises(FileExistsError):
        build_report(repair_run, report)


@pytest.mark.parametrize(
    "damage", ["choice", "decision", "coverage", "sample", "tie", "availability"]
)
def test_repair_evidence_rejects_damaged_decisions(repair_run, tmp_path, damage):
    """Neither hidden selection changes nor edited certificates survive replay."""
    source = tmp_path / "damaged"
    shutil.copytree(repair_run, source)
    path = source / "digits/logistic/90/result.json"
    result = json.loads(path.read_text())
    policy = result["policies"]["0.8"]
    if damage == "choice":
        policy["choice"]["cap"] = 0.731
    elif damage == "decision":
        del policy["audit"]["records"][0]["decisions"]["paired"]
    elif damage == "coverage":
        del result["policies"]["0.9"]
    elif damage == "availability":
        result["delta_knn_available"] = not result["delta_knn_available"]
    else:
        arrays_path = path.with_name("predictions.npz")
        with np.load(arrays_path, allow_pickle=False) as archive:
            arrays = dict(archive)
        if damage == "sample":
            arrays["orders_0.8"][0] = 0
        else:
            arrays["batch_ties"] = arrays["batch_ties"][::-1]
        np.savez_compressed(arrays_path, allow_pickle=False, **arrays)
    path.write_text(json.dumps(result))
    with pytest.raises(ValueError, match="Repair"):
        audit_run(source)


def test_repair_audit_requires_complete_cartesian_product(repair_run, tmp_path):
    """An omitted fitted trial cannot disappear from a research report."""
    source = tmp_path / "incomplete"
    shutil.copytree(repair_run, source)
    path = source / "manifest.json"
    manifest = json.loads(path.read_text())
    manifest["seeds"].append(91)
    path.write_text(json.dumps(manifest))
    with pytest.raises(ValueError, match="Incomplete"):
        audit_run(source)
