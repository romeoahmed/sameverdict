"""Preview the aggregate study or export the identical, self-contained page."""

import json
from pathlib import Path

from flask import Flask, render_template

from benchmarks.deadlines import reservations
from study import RUNS

app = Flask(__name__, static_folder=None)
ROOT = Path(app.root_path)
CHART = ROOT / "node_modules/chart.js"


def calendar(m: int, d: int, reference: int) -> dict:
    """A reservation depends only on the panel and the shortest certificate."""
    peaks = reservations(m, d)
    horizons = range(1, len(peaks) + 1)
    return {
        "peaks": peaks,
        "targets": [reservations(m, d, h) for h in horizons],
        "joint": [
            sum(reservations(m, d, reference, h)) if h > reference else None
            for h in horizons
        ],
    }


@app.template_filter()
def pct(x: float | None) -> str:
    if x is None:
        return "—"
    if 0 < x < 0.001:
        return f"{100 * x:.3g}%"
    if 0.9999 < x < 1:
        return ">99.99%"
    return f"{x:.2%}"


@app.get("/")
def index() -> str:
    data = json.loads((RUNS / "results.json").read_bytes())
    settings = data["settings"]
    schedules = data.pop("schedules")
    base = [
        s
        for s in settings
        if s["direction"] == "original" and s["budget"] == data["budget"]
    ]
    profiles = {
        (p["panel"], p["minimum"])
        for s in settings
        for p in s["profiles"]
        if p["minimum"]
    }
    calendars = {f"{m}/{d}": calendar(m, d, data["deadline"]) for m, d in profiles}
    budgets = sorted({s["budget"] for s in settings})
    cells = {
        (s["group"], s["budget"], s["direction"]): i for i, s in enumerate(settings)
    }
    return render_template(
        "index.html",
        schedules=schedules,
        data=data,
        base=base,
        budgets=budgets,
        cells=cells,
        calendars=calendars,
        css=(ROOT / "static/style.css").read_text(),
        js=(ROOT / "static/report.js").read_text(),
        chart=(CHART / "dist/chart.umd.min.js")
        .read_text()
        .partition("//# sourceMappingURL=")[0],
        license=(CHART / "LICENSE.md").read_text(),
    )


@app.cli.command()
def export() -> None:
    """Write one offline HTML file with no links to raw inputs."""
    path = RUNS / "report.html"
    path.write_text(index())
    print(path)
