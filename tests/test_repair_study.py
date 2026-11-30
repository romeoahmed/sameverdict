"""Selection isolation, partial-label decisions, and repair evidence integrity."""

import json
import shutil
from collections import Counter

import numpy as np
import pytest

from knowwhen.data import Dataset, load_dataset
from knowwhen.evidence import audit_run
from knowwhen.protocol import CAPS, COVERAGES, proposal_specs
from knowwhen.repair import (
    Replacement,
    audit_replacement,
    choose_replacements,
)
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


def test_error_free_reference_uses_the_declared_fallback_scores(tmp_path):
    """Fit a separable dataset where Delta-KNN has no error population."""
    x = np.r_[np.linspace(-2, -1, 160), np.linspace(1, 2, 160)]
    dataset = Dataset("separable", x[:, None], (x > 0).astype(int))
    result = run_repair_trial(
        dataset, model="logistic", seed=0, output=tmp_path, repetitions=1
    )
    assert result["delta_knn_available"] is False
    with np.load(tmp_path / "separable/logistic/0/predictions.npz") as arrays:
        assert not arrays["reference_errors"].any()
        scores = arrays["validation_scores"]
    for row, spec in zip(scores, proposal_specs(), strict=True):
        if spec["method"] == "delta_knn":
            np.testing.assert_array_equal(row, scores[0])
        elif spec["method"] == "error_boosting":
            assert np.all(row == 0)


def test_proposal_must_reduce_the_exact_error_count():
    """Float16 rounds 2,053 outgoing and 2,051 incoming errors to the same sum."""
    count = 8_800
    pairs = 2_200
    ties = np.arange(count + pairs)
    scores = np.tile(ties, (len(proposal_specs()), 1))
    errors = np.zeros(len(ties), dtype=np.float16)
    errors[:2053] = 1
    errors[pairs] = 1
    errors[count : count + 2051] = 1
    choices, _ = choose_replacements(scores, errors, tie_order=ties)
    selected = choices["0.8"]
    assert selected["baseline"] == selected["proposal"] == 0
    assert selected["cap"] == 0
    scores[5, :pairs] = ties[count:]
    scores[5, count:] = ties[:pairs]
    choices, _ = choose_replacements(scores, errors, tie_order=ties)
    selected = choices["0.8"]
    assert selected["proposal"] == 5
    assert selected["validation_errors"] == 2052


@pytest.mark.parametrize("coverage", COVERAGES)
def test_proposal_choice_matches_counting_full_masks(coverage):
    """Python ordering and set operations check ties, cap truncation, and selection."""
    rng = np.random.default_rng(71)
    scores = rng.integers(5, size=(len(proposal_specs()), 137))
    errors = rng.integers(2, size=137).astype(bool)
    ties = rng.permutation(len(errors))
    count = int(coverage * len(errors))
    orders = [
        sorted(range(len(errors)), key=lambda i, row=score: (row[i], ties[i]))
        for score in scores
    ]
    base = min(range(5), key=lambda i: sum(errors[orders[i][:count]]))
    accepted = set(orders[base][:count])
    choices = [(int(sum(errors[list(accepted)])), 0, base, 0.0)]
    for index, order in enumerate(orders):
        outgoing = [i for i in reversed(order[count:]) if i in accepted]
        incoming = [i for i in order[:count] if i not in accepted]
        for cap in CAPS:
            limit = int(cap * len(errors))
            proposed = accepted.difference(outgoing[:limit]).union(incoming[:limit])
            choices.append(
                (int(sum(errors[list(proposed)])), len(proposed - accepted), index, cap)
            )
    mistakes, pairs, proposal, cap = min(choices, key=lambda choice: choice[:2])
    choices, _ = choose_replacements(scores, errors, tie_order=ties)
    assert choices[str(coverage)] == {
        "baseline": base,
        "proposal": proposal,
        "cap": cap,
        "validation_errors": mistakes,
        "validation_replacements": pairs,
        "validation_accepted": count,
    }


@pytest.mark.parametrize("invalid", ["order", "matching"])
def test_repeated_pairs_cannot_count_as_new_observations(invalid):
    """Sampling and matching must each cover the replacement pairs exactly once."""
    change = Replacement(
        np.array([True, True, False, False]), np.array([0, 1]), np.array([2, 3])
    )
    order = np.array([[0, 1]])
    repeated = np.array([[0, 0]])
    with pytest.raises(ValueError, match="permute"):
        audit_replacement(
            change,
            np.array([1, 0, 0, 1]),
            repeated if invalid == "order" else order,
            repeated if invalid == "matching" else order,
        )


@pytest.mark.parametrize("incoming", [[2, 2], [1, 2], [-1, 2]])
def test_audit_rejects_invalid_replacement_endpoints(incoming):
    """Each purchased label must belong to a distinct item on its declared side."""
    change = Replacement(
        np.array([True, True, False, False]), np.arange(2), np.array(incoming)
    )
    order = np.array([[0, 1]])
    with pytest.raises(ValueError, match="endpoints"):
        audit_replacement(change, np.array([1, 1, 0, 0]), order, order)


def test_unqueried_labels_cannot_change_an_early_paired_decision():
    """Change every unseen label after the selected stopping time, then replay."""
    size = 128
    change = Replacement(
        np.arange(2 * size) < size, np.arange(size), np.arange(size, 2 * size)
    )
    errors = np.concatenate((np.ones(size, dtype=int), np.zeros(size, dtype=int)))
    order = np.arange(size)[None, :]
    matches = order[:, ::-1]
    reads = Counter()

    class IndexedLabels:
        shape = errors.shape

        def __getitem__(self, indices):
            reads.update(indices)
            return errors[indices]

    original = audit_replacement(change, IndexedLabels(), order, matches)
    expected_reads = Counter()
    for record in original["records"]:
        stop = max(d["pairs"] for d in record["decisions"].values())
        incoming = (
            change.incoming
            if record["matching"] == "matched"
            else change.incoming[::-1]
        )
        expected_reads.update(change.outgoing[:stop])
        expected_reads.update(incoming[:stop])
    assert reads == expected_reads
    decision = original["records"][0]["decisions"]["paired"]
    assert decision["approved"]
    assert decision["pairs"] < size
    changed = errors.copy()
    changed[decision["pairs"] : size] = 0
    changed[size + decision["pairs"] :] = 1
    replay = audit_replacement(change, changed, order, matches)
    assert replay["records"][0]["decisions"]["paired"] == decision


def test_repair_pipeline_replays_and_reports(repair_run, tmp_path):
    """The public audit/report path covers real proposals and every audit variant."""
    report = tmp_path / "report"
    rows = build_report(repair_run, report)
    assert {(r["coverage"], r["matching"], r["certificate"]) for r in rows} == {
        (coverage, matching, method)
        for coverage in (0.8, 0.9)
        for matching in ("matched", "random")
        for method in ("paired", "separate", "serfling")
    }
    trial = json.loads((repair_run / "digits/logistic/90/result.json").read_text())
    policy = trial["policies"]["0.8"]
    decisions = [
        r["decisions"]["paired"]
        for r in policy["audit"]["records"]
        if r["matching"] == "matched"
    ]
    row = next(
        r
        for r in rows
        if (r["coverage"], r["matching"], r["certificate"])
        == (0.8, "matched", "paired")
    )
    assert row["mean_audit_labels"] == 2 * np.mean([d["pairs"] for d in decisions])
    adopted = sum(d["approved"] for d in decisions)
    delta = (policy["proposal_errors"] - policy["baseline_errors"]) / policy["accepted"]
    assert row["mean_delta"] == pytest.approx(delta * adopted / len(decisions))
    with pytest.raises(FileExistsError):
        build_report(repair_run, report)


@pytest.fixture
def saved_trial(repair_run, tmp_path):
    """Isolate mutations of a fitted run from the report and other audit checks."""
    source = shutil.copytree(repair_run, tmp_path / "run")
    return source, source / "digits/logistic/90/result.json"


def test_repair_replays_the_frozen_certificate(saved_trial):
    """Flipping a decision leaves a well-formed record with the wrong outcome."""
    root, path = saved_trial
    result = json.loads(path.read_text())
    paired = result["policies"]["0.8"]["audit"]["records"][0]["decisions"]["paired"]
    paired["approved"] = not paired["approved"]
    path.write_text(json.dumps(result))
    with pytest.raises(ValueError, match="certificate"):
        audit_run(root)


@pytest.mark.parametrize(
    ("field", "error"), [("batch_ties", "tie orders"), ("orders_0.8", "sampling")]
)
def test_repair_replays_randomization(saved_trial, field, error):
    """A different tie ordering or an omitted repetition changes the experiment."""
    root, path = saved_trial
    archive = path.with_name("predictions.npz")
    with np.load(archive) as saved:
        arrays = dict(saved)
    arrays[field] = arrays[field][::-1] if field == "batch_ties" else arrays[field][1:]
    np.savez(archive, **arrays)
    with pytest.raises(ValueError, match=error):
        audit_run(root)
