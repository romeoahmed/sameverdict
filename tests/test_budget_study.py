"""Check data leakage, identities, label accounting, and integration boundaries."""

import shutil

import numpy as np
import pytest

from knowwhen import budget_study as study
from knowwhen.artifacts import digest, read_json, write_json
from knowwhen.budget_cache import build_inputs, prepare_cache, validate_cache
from knowwhen.budget_evidence import deployment_outcomes, verify_trial
from knowwhen.budget_protocol import allocation, development_config, validate_config


def _restricted_inputs(path, config):
    _, public, private = validate_cache(path, config)
    return build_inputs(public, private, config)


@pytest.fixture(scope="module")
def prepared(tmp_path_factory):
    """Fit a real Digits classifier once for the data-boundary checks."""
    path = tmp_path_factory.mktemp("budget") / "cache"
    prepare_cache(development_config(), path)
    return path


@pytest.mark.parametrize(
    "total,fraction,history,audit",
    [
        (128, 0.25, 24, 72),
        (128, 0.5, 48, 48),
        (128, 0.75, 72, 24),
        (256, 0.25, 56, 168),
        (256, 0.5, 112, 112),
        (256, 0.75, 168, 56),
    ],
)
def test_six_real_prefixes(prepared, total, fraction, history, audit):
    """Every condition releases its declared labels with identical batch predictions."""
    config = development_config(total=total, fraction=fraction)
    assert allocation(config) == {
        "history": history,
        "validation": 32,
        "audit": audit,
    }
    data = _restricted_inputs(prepared, config)
    reference = _restricted_inputs(prepared, development_config())
    assert len(data["history_labels"]) == history
    assert len(data["validation_labels"]) == 32
    assert "deployment_labels" not in data and "deployment_errors" not in data
    assert np.array_equal(
        data["deployment_probabilities"], reference["deployment_probabilities"]
    )
    assert np.array_equal(
        data["history_ids"][: min(history, 112)],
        reference["history_ids"][: min(history, 112)],
    )
    assert len(
        set(
            np.concatenate(
                [
                    data["history_ids"],
                    data["validation_ids"],
                    data["deployment_ids"],
                ]
            )
        )
    ) == history + 32 + len(data["deployment_ids"])
    assert not data["history_features"].flags.writeable


def test_hidden_labels_cannot_reach_selection(prepared, tmp_path):
    """Alter every unpurchased label and preserve every released array byte for byte."""
    path = tmp_path / "changed"
    shutil.copytree(prepared, path)
    config = development_config(total=128, fraction=0.25)
    before = _restricted_inputs(path, config)
    with np.load(path / "predictions.npz", allow_pickle=False) as archive:
        reference_order = archive["reference_order"]
        validation_order = archive["validation_order"]
    with np.load(path / "private_labels.npz", allow_pickle=False) as archive:
        private = {key: archive[key] for key in archive.files}
    private["deployment_labels"] = (private["deployment_labels"] + 1) % 10
    for name, indices in (
        ("reference", reference_order[24:]),
        ("validation", validation_order[32:]),
    ):
        private[f"{name}_labels"][indices] = (
            private[f"{name}_labels"][indices] + 1
        ) % 10
    np.savez_compressed(path / "private_labels.npz", **private)
    manifest = read_json(path / "manifest.json")
    manifest["files"]["private_labels.npz"] = digest(path / "private_labels.npz")
    (path / "manifest.json").unlink()
    write_json(path / "manifest.json", manifest)
    after = _restricted_inputs(path, config)
    assert before.keys() == after.keys()
    assert all(np.array_equal(before[key], after[key]) for key in before)


def test_repeated_fit_is_numerically_reproducible(prepared, tmp_path):
    """Repeat a real fit and compare fixed predictions, geometry, and identities."""
    path = tmp_path / "second"
    config = development_config()
    prepare_cache(config, path)
    first = validate_cache(prepared, config)[1]
    second = validate_cache(path, config)[1]
    for key in first:
        np.testing.assert_allclose(first[key], second[key], rtol=1e-12, atol=1e-12)
    with pytest.raises(FileExistsError):
        prepare_cache(config, path)


def test_corruption_and_seed_mismatch_are_rejected(prepared, tmp_path):
    """Reject both a different split and damaged cached evidence."""
    config = development_config()
    config["split_seed"] += 1
    with pytest.raises(ValueError, match="identity"):
        validate_cache(prepared, config)
    path = tmp_path / "broken"
    shutil.copytree(prepared, path)
    with (path / "predictions.npz").open("ab") as stream:
        stream.write(b"corruption")
    with pytest.raises(ValueError, match="checksum"):
        validate_cache(path, development_config())


def test_quota_access_is_atomic_and_deduplicated():
    """An over-budget pair releases nothing; repeat access cannot inflate cost."""
    access = study.LabelAccess(
        [10, 20, 30, 40], [0, 1, 1, 0], np.array([10, 20]), np.array([30, 40]), 3
    )
    assert access.query_pair(0) == (0, 1)
    assert access.spent == 2
    assert access.query_pair(0) == (0, 1)
    assert len(access.events) == 1
    with pytest.raises(ValueError, match="quota"):
        access.query_pair(1)
    assert access.spent == 2
    with pytest.raises(ValueError, match="index"):
        access.query_pair(-1)
    events = access.events
    events[0]["labels"][0] = 99
    assert access.events[0]["labels"][0] == 0


def test_failed_audit_preserves_actual_purchases(prepared, tmp_path, monkeypatch):
    """Persist a purchased pair even if the audit fails before recording a decision."""
    path = tmp_path / "trial"
    select = study.select

    def one_exchange(inputs):
        plan = select(inputs)
        outgoing = plan["baseline_ids"][0]
        incoming = next(
            int(i) for i in inputs["deployment_ids"] if i not in plan["baseline_ids"]
        )
        predictions = dict(
            zip(inputs["deployment_ids"], inputs["deployment_predictions"], strict=True)
        )
        return {
            **plan,
            "outgoing_ids": [outgoing],
            "incoming_ids": [incoming],
            "outgoing_predictions": [int(predictions[outgoing])],
            "incoming_predictions": [int(predictions[incoming])],
        }

    def interrupted(plan, query_pair, config):
        assert plan == read_json(path / "plan.json")
        query_pair(0)
        raise RuntimeError("interrupted after purchase")

    monkeypatch.setattr(study, "select", one_exchange)
    monkeypatch.setattr(study, "audit", interrupted)
    with pytest.raises(RuntimeError, match="after purchase"):
        study.run_study(development_config(), prepared, path)
    events = read_json(path / "queries.json")
    assert len(events) == 1 and events[0]["pair_index"] == 0
    assert not (path / "evaluation.json").exists()


def test_config_rejects_an_unknown_protocol():
    """A saved development condition must identify its frozen design."""
    config = {**development_config(), "protocol": "formal"}
    with pytest.raises(ValueError, match="development"):
        validate_config(config)


@pytest.mark.parametrize(
    "name,key,value,error",
    [
        ("evaluation.json", "final_errors", -1, "metrics"),
        ("plan.json", "baseline_ids", [], "Frozen selection"),
    ],
)
def test_real_decision_replay_rejects_changed_evidence(
    prepared, tmp_path, name, key, value, error
):
    """Recompute the saved acceptance and outcome from observations."""
    config = development_config()
    path = tmp_path / "trial"
    study.run_study(config, prepared, path)
    _, public, private = validate_cache(prepared, config)
    inputs = build_inputs(public, private, config)
    outcomes = deployment_outcomes(public, private)
    verify_trial(path, config, inputs, outcomes)
    file = path / name
    record = read_json(file)
    record[key] = value
    file.unlink()
    write_json(file, record)
    with pytest.raises(ValueError, match=error):
        verify_trial(path, config, inputs, outcomes)


@pytest.mark.parametrize("key", ["reference_order", "deployment_tie_keys"])
def test_rehashed_cache_must_match_seeded_order(prepared, tmp_path, key):
    """A valid permutation from the wrong seed changes purchases or acceptance."""
    path = tmp_path / "cache"
    shutil.copytree(prepared, path)
    predictions = path / "predictions.npz"
    with np.load(predictions, allow_pickle=False) as archive:
        arrays = dict(archive)
    arrays[key][[0, 1]] = arrays[key][[1, 0]]
    np.savez_compressed(predictions, **arrays)
    manifest = read_json(path / "manifest.json")
    manifest["files"][predictions.name] = digest(predictions)
    (path / "manifest.json").unlink()
    write_json(path / "manifest.json", manifest)
    with pytest.raises(ValueError, match=key):
        validate_cache(path, development_config())
