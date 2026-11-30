"""Exercise the visibility boundary of saved budget replay pages."""

from html.parser import HTMLParser

import pytest

from knowwhen.artifacts import file_digests, read_json, write_json
from knowwhen.budget_protocol import TRIAL_FILES, development_config
from knowwhen.budget_replay import write_replay


class _Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.targets = []

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            self.targets.append(dict(attrs)["href"])


@pytest.fixture
def case(tmp_path):
    """Create a saved case with a value that requires HTML escaping."""
    source = tmp_path / "case"
    source.mkdir()
    write_json(source / "config.json", development_config(dataset="<Digits>"))
    return source


def _records(source, status, events, *, complete=False):
    if status:
        write_json(source / "status.json", {"protocol": "dev", "status": status})
    write_json(
        source / "plan.json",
        {
            "baseline_ids": [10, 20],
            "history_ids": [2],
            "validation_ids": [3],
            "outgoing_ids": [10, 20] if events else [],
            "incoming_ids": [15, 25] if events else [],
            "outgoing_predictions": [101, 201] if events else [],
            "incoming_predictions": [102, 202] if events else [],
            "selected_candidate": {"method": "local_error"},
        },
    )
    write_json(source / "queries.json", events)
    if complete:
        write_json(
            source / "decision.json",
            {
                "approved": False,
                "stop_reason": "full_census" if events else "no_exchange",
                "checks": [
                    {
                        "sampled_pairs": len(events),
                        "positive": 1,
                        "negative": 1,
                        "alpha": 0.025,
                        "pvalue": 1.0,
                        "approved": False,
                    }
                ]
                if events
                else [],
            },
        )
        write_json(
            source / "evaluation.json",
            {
                "accepted": 2,
                "baseline_errors": 1,
                "proposed_errors": 1,
                "final_errors": 1,
                "batch_errors": 1,
                "batch_size": 4,
            },
        )


def _events():
    return [
        {"pair_index": 0, "labels": [771921, 771922]},
        {"pair_index": 1, "labels": [887731, 887732]},
    ]


def test_whole_page_excludes_future_labels_checks_and_outcomes(case, tmp_path):
    """The raw HTML at every step excludes future observations and stop reasons."""
    _records(case, None, _events(), complete=True)
    dest = tmp_path / "replay"
    write_replay(case, dest)
    start, first, second, final = (
        (dest / name).read_text()
        for name in ("index.html", "step-1.html", "step-2.html", "step-3.html")
    )
    assert "Frozen proposal" in start and "&lt;Digits&gt;" in start
    assert "<Digits>" not in start and "771921" not in start
    assert "771921" in first and "887731" not in first
    assert "887731" in second and "Recorded checks" in second
    assert "Recorded checks" not in first
    for predecision in (start, first, second):
        assert "full_census" not in predecision and "Full batch:" not in predecision
    assert "full_census" in final and "Full batch:" in final
    links = _Links()
    links.feed(first)
    assert links.targets == ["index.html", "step-2.html"]
    with pytest.raises(FileExistsError):
        write_replay(case, dest)


@pytest.mark.parametrize("status", [None, "failed"])
def test_partial_replay_uses_only_purchases_and_never_evaluation(
    case, tmp_path, status
):
    """A failed audit may leave actual charges and an incomplete record."""
    _records(case, status, _events()[:1])
    if status == "failed":
        (case / "evaluation.json").write_text("deliberately unreadable")
    # A failure during evaluation can leave an unverified decision behind.
    write_json(
        case / "decision.json",
        {"approved": True, "checks": [], "stop_reason": "early_pass"},
    )
    dest = tmp_path / "replay"
    write_replay(case, dest)
    assert "771921" in (dest / "step-1.html").read_text()
    final = (dest / "step-2.html").read_text()
    assert ("Run failed" if status else "Incomplete trial") in final
    assert "Post-decision evaluation" not in final
    assert "Replacement approved" not in final


def test_no_exchange_has_a_separate_decision_page(case, tmp_path):
    """A zero-query outcome stays hidden until the user advances."""
    _records(case, None, [], complete=True)
    dest = tmp_path / "replay"
    write_replay(case, dest)
    assert "Decision" not in (dest / "index.html").read_text()
    assert "no_exchange" in (dest / "step-1.html").read_text()


@pytest.mark.parametrize(
    ("status", "record", "text"),
    [
        (
            "prepared_waiting_for_B_C_D",
            {
                "limits": {"history": 112, "validation": 32, "audit": 112},
                "released_labels": {"history": 112, "validation": 32, "audit": 0},
                "deployment_count": 270,
                "accepted_count": 216,
            },
            "270 deployment samples",
        ),
        (
            "blocked_missing_modules",
            {
                "missing": [
                    {"owner": "C", "module": "<audit>", "functions": ["audit"]}
                ],
            },
            "&lt;audit&gt;",
        ),
        ("failed", {"stage": "load_inputs"}, "load_inputs"),
    ],
)
def test_incomplete_inputs_render_actual_state(case, tmp_path, status, record, text):
    """Prepared, blocked and early failures need no private inputs."""
    write_json(case / "status.json", {"protocol": "dev", "status": status, **record})
    dest = tmp_path / "replay"
    write_replay(case, dest)
    assert text in (dest / "index.html").read_text()
    assert sorted(p.name for p in dest.iterdir()) == ["index.html"]


def test_completed_replay_checks_recorded_files_before_rendering(case, tmp_path):
    """An edited outcome must not appear in a versioned replay."""
    _records(case, "completed_pending_cross_review", [], complete=True)
    status = read_json(case / "status.json")
    status.update(
        record_version="budget-trial-v1", files=file_digests(case, TRIAL_FILES)
    )
    (case / "status.json").unlink()
    write_json(case / "status.json", status)
    (case / "evaluation.json").write_text("{}")
    destination = tmp_path / "pages"
    with pytest.raises(ValueError, match="fingerprint"):
        write_replay(case, destination)
    assert not destination.exists()
