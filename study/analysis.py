"""Exact paired comparisons and source-weighted deadline curves."""

from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import accumulate

from benchmarks.counting import Histogram, Profile, ordered_draws
from benchmarks.deadlines import fastest, guaranteed, peak_units, slowest
from sameverdict import Rule, Schedule
from study import DEADLINE

type Curves = dict[str, list[Fraction]]


def curves(rule: Rule, population: Histogram, budget: int) -> Curves:
    """Cumulative probabilities at deadlines 0 through budget, padded after stopping."""
    m, d = rule.size, rule.minimum
    times = (0, *fastest(Schedule((1,) * m), d))
    orders = ordered_draws(rule, population)
    counts = defaultdict[str, list[int]](lambda: [0] * (budget + 1))
    savings = defaultdict[str, list[int]](lambda: [0] * (budget + 1))
    for (t, r, paid, yes), mass in orders.items():
        assert paid == t
        q = rule.cutoffs[m] if yes else m + 1 - rule.cutoffs[m]
        early = bisect_left(times, t)
        late = slowest(q, m + 1 - q, m + 1 - t)
        fixed = t - d + 1 if d else 0
        assert early <= r <= late <= fixed
        for key, stop in (
            ("fixed", fixed),
            ("adaptive", r),
            ("fastest", early),
            ("slowest", late),
        ):
            counts[key][stop] += mass
            counts[key + "_approval"][stop] += mass * yes
            if key != "fixed":
                savings[key + "_saving"][fixed - stop] += mass
    total = orders.total()
    # Sum the right tail directly so small probabilities survive decimal export.
    return {
        **{
            key: [Fraction(x, total) for x in accumulate(hist)]
            for key, hist in counts.items()
        },
        **{
            key: [Fraction(x, total) for x in accumulate(reversed(hist))][::-1]
            for key, hist in savings.items()
        },
    }


def metrics(c: Curves) -> dict:
    """Invert each mixture exactly, before decimal formatting."""
    fixed, adaptive = c["fixed_approval"], c["adaptive_approval"]
    approval = adaptive[-1]
    assert fixed[-1] == approval
    means = {
        name: sum(1 - p for p in c[name])
        for name in ("fixed", "adaptive", "fastest", "slowest")
    }
    saved = means["fixed"] - means["adaptive"]
    for name in ("fastest", "adaptive", "slowest"):
        assert means["fixed"] - means[name] == sum(c[name + "_saving"][1:])
    approving = sum(adaptive) - sum(fixed)
    result = {
        **{f"{name}_rounds": value for name, value in means.items()},
        "rounds_saved": saved,
        "reduction": saved / means["fixed"] if means["fixed"] else None,
        "strict_saving": c["adaptive_saving"][1],
        "approval_contribution": approving,
        "retention_contribution": saved - approving,
        "approval": approval,
        "fixed_approval_by_deadline": fixed[DEADLINE],
        "adaptive_approval_by_deadline": adaptive[DEADLINE],
        "fixed_match": bisect_left(fixed, adaptive[DEADLINE]) if approval else None,
    }
    for name in means:
        for pct in (50, 90):
            result[f"{name}_approval_p{pct}"] = (
                bisect_left(c[name + "_approval"], approval * pct / 100)
                if approval
                else None
            )
    return result


def weights(rows: list[dict]) -> list[Fraction]:
    """Choose a source uniformly, then a comparison uniformly within it."""
    sizes = Counter(row["source"] for row in rows)
    return [Fraction(1, len(sizes) * sizes[row["source"]]) for row in rows]


def averages(rows: list[dict], fields: tuple[str, ...]) -> dict:
    weighted = list(zip(weights(rows), rows, strict=True))
    return {key: sum(w * row[key] for w, row in weighted) for key in fields}


def summarize(group: list[tuple[dict, Curves]]) -> dict:
    """Give each source equal weight and share it among its comparisons."""
    rows = [row for row, _ in group]
    profiles = Counter((row["panel"], row["minimum"]) for row in rows)
    weighted = [(w, c) for w, (_, c) in zip(weights(rows), group, strict=True)]
    first, example = group[0]
    budget = first["budget"]
    mixture = {
        k: [
            sum((w * c[k][r] for w, c in weighted), start=Fraction())
            for r in range(budget + 1)
        ]
        for k in example
    }
    return {
        "group": first["group"],
        "budget": budget,
        "direction": first["direction"],
        "sources": len({row["source"] for row in rows}),
        "cases": len(group),
        "census": sum(row["eligible"] <= budget for row in rows),
        "zero_saving": sum(row["rounds_saved"] == 0 for row in rows),
        **averages(rows, ("panel", "units", "labels", "gain")),
        **metrics(mixture),
        "profiles": [
            {"panel": m, "minimum": d, "cases": n}
            for (m, d), n in profiles.most_common()
        ],
        "peak": [
            max(peak_units(m, d, r) for m, d in profiles) for r in range(budget + 1)
        ],
        "curves": mixture,
    }


def constrained(
    rule: Rule, population: Histogram, schedule: Schedule, price: int
) -> dict:
    """Compare bills and timely approvals when purchases can pass the serial stop."""
    checkpoints = (0, *schedule.checkpoints(rule.minimum))
    early = (0, *fastest(schedule, rule.minimum))
    q, p = rule.gaps(0, 0, 0)
    late = {True: (0, *guaranteed(schedule, q)), False: (0, *guaranteed(schedule, p))}
    room = min(rule.size, DEADLINE * (schedule.capacity or rule.size))
    serial, fixed, adaptive = Profile(), Profile(), Profile()
    approved = fixed_yes = adaptive_yes = lower = upper = ceiling = 0
    earliest_sum = latest_sum = 0
    orders = ordered_draws(rule, population, schedule)
    for (t, r, paid, yes), mass in orders.items():
        f = bisect_left(checkpoints, t)
        first = bisect_left(early, t)
        last = bisect_left(late[yes], t)
        assert first <= r <= last <= f
        earliest_sum += first * mass
        latest_sum += last * mass
        for profile, rounds, units in (
            (serial, t, t),
            (fixed, f, checkpoints[f]),
            (adaptive, r, paid),
        ):
            profile.round_counts[rounds] += mass
            profile.label_sum += mass * units * price
        if yes:
            approved += mass
            fixed_yes += mass * (f <= DEADLINE)
            adaptive_yes += mass * (r <= DEADLINE)
            lower += mass * (last <= DEADLINE)
            upper += mass * (first <= DEADLINE)
            ceiling += mass * (t <= room)
    assert fixed_yes <= lower <= adaptive_yes <= upper <= ceiling <= approved
    total = orders.total()
    row = {
        "capacity": schedule.capacity or "unlimited",
        "extra_units": schedule.extra,
        "approval": Fraction(approved, total),
        "fixed_timely": Fraction(fixed_yes, total),
        "adaptive_timely": Fraction(adaptive_yes, total),
        "log_lower": Fraction(lower, total),
        "log_upper": Fraction(upper, total),
        "fastest_rounds": Fraction(earliest_sum, total),
        "slowest_rounds": Fraction(latest_sum, total),
        "capacity_ceiling": Fraction(ceiling, total),
        "rounds_saved": fixed.rounds - adaptive.rounds,
        "labels_saved": fixed.labels - adaptive.labels,
    }
    for name, profile in (("serial", serial), ("fixed", fixed), ("adaptive", adaptive)):
        row[f"{name}_rounds"] = profile.rounds
        row[f"{name}_labels"] = profile.labels
        row[f"{name}_p99"] = profile.percentile(99)
        row[f"{name}_late"] = Fraction(profile.misses(DEADLINE), total)
    return row
