"""Reject plausible but incomplete scientific records, even if metrics still replay."""

import json
from shutil import copytree

import numpy as np
import pytest

from knowwhen.data import load_dataset
from knowwhen.evidence import audit_run
from knowwhen.experiment import run_trial, write_manifest
from knowwhen.report import build_report


@pytest.fixture(scope="module")
def evidence(tmp_path_factory):
    """Fit one real trial; each corruption test receives an isolated file copy."""
    root = tmp_path_factory.mktemp("evidence")
    write_manifest(root, datasets=["digits"], models=["logistic"], seeds=[42])
    run_trial(load_dataset("digits"), model="logistic", seed=42, output=root)
    return root


@pytest.mark.parametrize(
    "damage",
    ["method", "candidate", "policy", "reject_all", "reference", "indices", "metric"],
)
def test_audit_rejects_incomplete_or_invalid_evidence(evidence, tmp_path, damage):
    """Missing methods or search entries must fail despite metric consistency."""
    root = copytree(evidence, tmp_path / "run")
    path = root / "digits/logistic/42/result.json"
    result = json.loads(path.read_text())
    match damage:
        case "method":
            del result["selectors"]["residual"]
        case "candidate":
            result["selectors"]["residual"]["parameters"]["candidates"].pop()
        case "policy":
            del result["selectors"]["residual"]["policies"]["0.9"]
        case "reject_all":
            policy = result["selectors"]["random"]["policies"]["0.8"]
            assert policy["reject_all"] and policy["threshold"] is None
            policy["threshold"] = 0
        case "metric":
            result["selectors"]["residual"]["test"]["aurc"] += 0.1
        case "reference" | "indices":
            archive = path.with_name("predictions.npz")
            with np.load(archive, allow_pickle=False) as saved:
                arrays = dict(saved)
            if damage == "reference":
                arrays["reference_errors"][0] = 0.5
            else:
                arrays["train"] = arrays["train"].astype(float)
            np.savez_compressed(archive, **arrays)
    path.write_text(json.dumps(result))
    with pytest.raises(ValueError):
        audit_run(root)


def test_report_is_rebuilt_from_audited_evidence(evidence, tmp_path):
    """The report retains the trial and leaves its single-split SD undefined."""
    destination = tmp_path / "report"
    rows = build_report(evidence, destination)
    trial = json.loads((evidence / "digits/logistic/42/result.json").read_text())
    assert json.loads((destination / "trials.json").read_text()) == [trial]
    baseline = next(row for row in rows if row["method"] == "maximum_probability")
    assert baseline["paired_delta_mean"] == 0
    assert baseline["paired_delta_sd"] is None


@pytest.mark.parametrize(
    ("field", "value", "error"),
    [
        ("protocol", "unrecognized-v1", "ranking protocol"),
        ("extended", True, "ranking protocol"),
        ("seeds", [42, 43], "Incomplete"),
        ("datasets", ["digits", "digits"], "unique"),
        ("seeds", [True], "seeds"),
    ],
)
def test_manifest_must_describe_a_complete_supported_run(
    evidence, tmp_path, field, value, error
):
    """Check which manifest rule rejects the record before any metric replay."""
    root = copytree(evidence, tmp_path / "run")
    path = root / "manifest.json"
    manifest = json.loads(path.read_text())
    manifest[field] = value
    path.write_text(json.dumps(manifest))
    with pytest.raises(ValueError, match=error):
        audit_run(root)


def test_ranking_protocol_rejects_a_repair_only_model(evidence, tmp_path):
    """The manifest and trial agree on the model, so the protocol must reject it."""
    root = copytree(evidence, tmp_path / "run")
    (root / "digits/logistic").rename(root / "digits/histogram")
    for path, key, value in (
        (root / "manifest.json", "models", ["histogram"]),
        (root / "digits/histogram/42/result.json", "model", "histogram"),
    ):
        record = json.loads(path.read_text())
        record[key] = value
        path.write_text(json.dumps(record))
    with pytest.raises(ValueError, match="Models differ"):
        audit_run(root)
