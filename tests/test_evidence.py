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
    root = tmp_path_factory.mktemp("evidence") / "run"
    write_manifest(root, datasets=["digits"], models=["logistic"], seeds=[42])
    run_trial(load_dataset("digits"), model="logistic", seed=42, output=root)
    return root


@pytest.mark.parametrize(
    "damage",
    [
        "method",
        "candidate",
        "fraction",
        "policy",
        "reject_all",
        "reference",
        "indices",
        "metric",
    ],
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
        case "fraction":
            result["selectors"]["local_error_25"]["parameters"][
                "reference_fraction"
            ] = 1.0
        case "policy":
            del result["selectors"]["residual"]["policies"]["0.9"]
        case "reject_all":
            policy = result["selectors"]["random"]["policies"]["0.8"]
            assert policy["threshold"] is None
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
    """The report shows the baseline and leaves single-split SD undefined."""
    destination = tmp_path / "report"
    rows = build_report(evidence, destination)
    baseline = next(row for row in rows if row["method"] == "maximum_probability")
    assert f"{baseline['aurc_mean']:.5f}" in (destination / "README.md").read_text()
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


@pytest.mark.parametrize(
    ("key", "old", "new"),
    [("dataset", "digits", "magic"), ("model", "logistic", "histogram")],
)
def test_ranking_protocol_rejects_repair_only_trials(evidence, tmp_path, key, old, new):
    """A consistent manifest, directory and trial can still name the wrong study."""
    root = copytree(evidence, tmp_path / "run")
    directory = root if key == "dataset" else root / "digits"
    (directory / old).rename(directory / new)
    manifest = root / "manifest.json"
    trial = next(root.glob("*/*/*/result.json"))
    for path, patch in ((manifest, {key + "s": [new]}), (trial, {key: new})):
        path.write_text(json.dumps(json.loads(path.read_text()) | patch))
    with pytest.raises(ValueError, match="differ from the frozen protocol"):
        audit_run(root)


def test_report_checks_mechanism_features_before_writing(tmp_path):
    """Incomplete plot evidence must fail before a report directory is created."""
    source, report = tmp_path / "run", tmp_path / "report"
    write_manifest(source, datasets=["local_noise"], models=["logistic"], seeds=[0])
    run_trial(load_dataset("local_noise"), model="logistic", seed=0, output=source)
    path = source / "local_noise/logistic/0/predictions.npz"
    with np.load(path, allow_pickle=False) as archive:
        arrays = {k: archive[k] for k in archive.files if k != "test_features"}
    np.savez_compressed(path, **arrays)
    with pytest.raises(ValueError, match="mechanism plot"):
        build_report(source, report)
    assert not report.exists()
