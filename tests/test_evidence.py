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
    "damage", ["method", "candidate", "policy", "reference", "indices", "metric"]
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
    """Reports preserve trial identities and paired comparisons, and produce PNG."""
    destination = tmp_path / "report"
    rows = build_report(evidence, destination)
    _, trials, _ = audit_run(evidence)
    assert json.loads((destination / "trials.json").read_text()) == trials
    baseline = next(row for row in rows if row["method"] == "maximum_probability")
    assert baseline["paired_delta_mean"] == 0
    assert baseline["paired_delta_sd"] is None
    assert (
        (destination / "risk-coverage.png")
        .read_bytes()
        .startswith(b"\x89PNG\r\n\x1a\n")
    )


@pytest.mark.parametrize(
    "damage", ["unknown", "extension", "model", "extra", "duplicate", "seed"]
)
def test_audit_requires_a_supported_complete_manifest(evidence, tmp_path, damage):
    """Plausible metrics cannot authorize a different or incomplete protocol."""
    root = copytree(evidence, tmp_path / "run")
    path = root / "manifest.json"
    manifest = json.loads(path.read_text())
    match damage:
        case "unknown":
            manifest["protocol"] = "unrecognized-v1"
        case "extension":
            manifest["extended"] = True
        case "model":
            manifest["models"] = ["histogram"]
        case "extra":
            manifest["seeds"].append(43)
        case "duplicate":
            manifest["datasets"] *= 2
        case "seed":
            manifest["seeds"] = [True]
    path.write_text(json.dumps(manifest))
    with pytest.raises(ValueError):
        audit_run(root)
