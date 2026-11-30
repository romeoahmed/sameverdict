"""Render saved budget decisions as a sequence of local, read-only HTML pages."""

import argparse
from html import escape
from pathlib import Path

import numpy as np

from knowwhen.artifacts import file_digests, read_json
from knowwhen.budget_protocol import (
    COVERAGE,
    MODEL,
    TRIAL_FILES,
    allocation,
    evaluation_counts,
    purchases,
)

_STYLE = """
:root {color-scheme:light; font:16px/1.55 Inter,system-ui,sans-serif; color:#202e31;
       background:#f4f5f0}
body {max-width:55rem; margin:0 auto; padding:2rem clamp(1rem,4vw,3rem)}
header,footer {color:#38544c} header {border-bottom:2px solid #3f6756}
main {padding-block:1.3rem} h1,h2 {line-height:1.2} h1 {font-size:2.3rem}
h2 {font-size:1.22rem; margin:1.8rem 0 .6rem}
section {overflow-x:auto} table {width:100%; border-collapse:collapse}
th,td {padding:.5rem .6rem; text-align:left; border-bottom:1px solid #c9d1c9}
th {font-size:.88rem} tr:nth-child(even) {background:#ebeee7}
nav {display:flex; gap:1rem; margin-top:1rem} a {color:#194c43;
     padding:.45rem .85rem; border:1px solid #718f82; border-radius:.25rem}
a:focus-visible {outline:3px solid #164b97} footer {font-size:.84rem}
"""


def _text(value):
    return escape(str(value), quote=True)


def _table(title, headings, rows):
    columns = "".join(f'<th scope="col">{_text(name)}</th>' for name in headings)
    body = "".join(
        "<tr>" + "".join(f"<td>{_text(value)}</td>" for value in row) + "</tr>"
        for row in rows
    )
    return (
        f"<section><h2>{_text(title)}</h2><table><thead><tr>{columns}</tr></thead>"
        f"<tbody>{body}</tbody></table></section>"
    )


def _budget(limits, history, validation, audit):
    released = (history, validation, audit)
    return _table(
        "Label budget",
        ("Pool", "Limit", "Released"),
        [
            (pool.title(), limits[pool], count)
            for pool, count in zip(
                ("history", "validation", "audit"), released, strict=True
            )
        ]
        + [("Total", sum(limits.values()), sum(released))],
    )


def _prepared(source, config, status):
    if "released_labels" in status:
        limits = status["limits"]
        released = status["released_labels"]
        accepted = status["accepted_count"]
        size = status.get("deployment_count")
    else:
        limits = allocation(config)
        released = {**limits, "audit": 0}
        size = None
    if size is None:
        with np.load(source / "input_B.npz", allow_pickle=False) as packet:
            size = len(packet["deployment_ids"])
        accepted = max(1, int(size * COVERAGE))
    return (
        f"<h1>Input prepared</h1><p>{_text(size)} deployment samples · "
        f"{_text(accepted)} accepted places.</p>"
        + _budget(
            limits, released["history"], released["validation"], released["audit"]
        )
    )


def _decision(decision):
    outcome = "Replacement approved" if decision["approved"] else "Baseline retained"
    return f"<h1>Decision</h1><p>{outcome} · {_text(decision['stop_reason'])}</p>"


def _outcomes(result):
    result = evaluation_counts(result)
    count = result["accepted"]
    return _table(
        "Post-decision evaluation",
        ("Policy", "Accepted", "Errors", "Risk"),
        [
            (
                name.title(),
                count,
                result[f"{name}_errors"],
                f"{result[f'{name}_errors'] / count:.5f}",
            )
            for name in ("baseline", "proposed", "final")
        ],
    ) + (
        f"<p>Full batch: {_text(result['batch_errors'])} errors among "
        f"{_text(result['batch_size'])} samples.</p>"
    )


def _pages(source, config, status):
    state = status.get("status")
    if (source / "input_B.npz").exists() or state == "prepared_waiting_for_B_C_D":
        yield _prepared(source, config, status)
        return
    if state == "blocked_missing_modules":
        yield "<h1>Run blocked</h1>" + _table(
            "Missing modules",
            ("Owner", "Module", "Required functions"),
            [
                (item["owner"], item["module"], ", ".join(item["functions"]))
                for item in status["missing"]
            ],
        )
        return
    if state not in (None, "failed", "completed_pending_cross_review"):
        raise ValueError(f"Unsupported replay status: {state}.")

    complete = state != "failed" and (source / "evaluation.json").is_file()
    failure = (
        f"<h1>Run failed</h1><p>Stage: {_text(status.get('stage', 'unknown'))}</p>"
    )
    if state is None:
        failure = "<h1>Incomplete trial</h1>"
    ledger_path = source / "queries.json"
    if not complete and not ledger_path.exists():
        ledger_path = source / "queries_partial.json"
    if not complete and not ledger_path.exists():
        yield failure
        return

    ledger = read_json(ledger_path)
    plan = read_json(source / "plan.json")
    decision = read_json(source / "decision.json") if complete else None
    checks = decision["checks"] if decision else []
    limits = ledger["limits"] if isinstance(ledger, dict) else allocation(config)
    events = purchases(ledger, plan, limits["audit"])
    history, validation = len(plan["history_ids"]), len(plan["validation_ids"])
    candidate = plan["selected_candidate"]["method"]
    acceptance = len(plan["baseline_ids"])
    pairs = len(plan["outgoing_ids"])
    known = []
    for step in range(len(events) + 1):
        spent = 2 * step
        if step:
            event = events[step - 1]
            i = event["pair_index"]
            labels = event["labels"]
            known.append(
                (
                    step,
                    i,
                    plan["outgoing_ids"][i],
                    plan["outgoing_predictions"][i],
                    labels[0],
                    plan["incoming_ids"][i],
                    plan["incoming_predictions"][i],
                    labels[1],
                )
            )
        title = "Frozen proposal" if step == 0 else f"Purchased pair {step}"
        body = (
            f"<h1>{title}</h1><p>{_text(candidate)} · {acceptance} accepted · "
            f"{pairs} proposed pairs</p>" + _budget(limits, history, validation, spent)
        )
        visible = [
            (
                check["sampled_pairs"],
                check["positive"],
                check["negative"],
                check["alpha"],
                check["pvalue"],
                "Pass" if check["approved"] else "Did not pass",
            )
            for check in checks
            if check["sampled_pairs"] <= step
        ]
        if visible:
            body += _table(
                "Recorded checks",
                ("Pairs", "Positive", "Negative", "Alpha", "p-value", "Result"),
                visible,
            )
        if known:
            body += _table(
                "Revealed pairs",
                (
                    "Step",
                    "Pair index",
                    "Outgoing ID",
                    "Prediction",
                    "Label",
                    "Incoming ID",
                    "Prediction",
                    "Label",
                ),
                reversed(known),
            )
        yield body

    budget = _budget(limits, history, validation, 2 * len(events))
    if decision is None:
        yield failure + budget
    else:
        yield (
            _decision(decision)
            + budget
            + _outcomes(read_json(source / "evaluation.json"))
        )


def _filename(index):
    return f"step-{index}.html" if index else "index.html"


def write_replay(source: Path, destination: Path):
    """Write linked snapshots; each document contains only its visible prefix."""
    if destination.exists():
        raise FileExistsError(destination)
    status_path = source / "status.json"
    status = read_json(status_path) if status_path.is_file() else {}
    if "files" in status:
        names = (
            ("config.json", "input_B.npz")
            if (source / "input_B.npz").is_file()
            else TRIAL_FILES
        )
        if status["files"] != file_digests(source, names):
            raise ValueError("Historical replay files differ from their fingerprints.")
    config = read_json(source / "config.json")
    pages = list(_pages(source, config, status))
    destination.mkdir(parents=True, exist_ok=False)
    case = f"{_text(config['dataset'])} / {_text(config.get('model', MODEL))}"
    protocol = config.get("protocol", status.get("protocol", ""))
    for index, content in enumerate(pages):
        links = []
        if index:
            links.append(f'<a href="{_filename(index - 1)}">Previous</a>')
        if index + 1 < len(pages):
            links.append(f'<a href="{_filename(index + 1)}">Continue</a>')
        nav = f'<nav aria-label="Replay steps">{"".join(links)}</nav>' if links else ""
        page = (
            '<!doctype html><html lang="en"><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width,initial-scale=1">'
            f"<title>Budget replay · {case}</title><style>{_STYLE}</style>"
            f"<header>KnowWhen · Budget replay · {case}</header>"
            f"{nav}<main>{content}</main><footer>{_text(protocol)}"
            "</footer></html>\n"
        )
        (destination / _filename(index)).write_text(page, encoding="utf-8")


def main():
    """Render a budget run, prepared input packet, or blocked integration record."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    write_replay(args.source, args.output)
    print(f"Open {args.output / 'index.html'}")


if __name__ == "__main__":
    main()
