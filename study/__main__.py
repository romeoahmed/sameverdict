"""Calculate the study from paired counts, independently of training and presentation."""

import json
from collections import defaultdict
from collections.abc import Iterator
from itertools import product

from sameverdict import Rule, Schedule
from study import ALPHA, BUDGET, DEADLINE, GROUPS, RUNS, Comparison
from study.analysis import averages, constrained, curves, metrics, summarize
from study.tables import decimal, populations, write

type Variant = tuple[Rule, Comparison, int, str]


def variants() -> Iterator[Variant]:
    for case in populations():
        for budget in GROUPS[case.group].budgets:
            n = case.eligible
            rule = Rule.sign_test(n, min(n, budget), ALPHA)
            yield rule, case, budget, "original"
            if budget == BUDGET:
                yield rule, case.reverse(), budget, "reversed"


def comparisons(design: list[Variant]) -> list[dict]:
    groups = defaultdict(list)
    rows = []
    for rule, case, budget, direction in design:
        law = curves(rule, case.population, budget)
        stats = metrics(law)
        # With zero allowance F = T - d + 1, unless the decision is constant.
        units = stats["fixed_rounds"] + max(0, rule.minimum - 1)
        row = {
            **case._asdict(),
            "eligible": case.eligible,
            "budget": budget,
            "panel": rule.size,
            "cutoff": rule.cutoffs[-1],
            "minimum": rule.minimum,
            "direction": direction,
            "gain": case.gain,
            "units": units,
            "labels": units * GROUPS[case.group].price,
            **stats,
        }
        rows.append(row)
        groups[case.group, budget, direction].append((row, law))
    write("comparisons", rows)
    return [
        {**summarize(group), "title": GROUPS[name].title, "unit": GROUPS[name].unit}
        for (name, _, _), group in sorted(groups.items())
    ]


def schedules(design: list[Variant]) -> list[dict]:
    """Price the base comparison under each capacity and allowance."""
    rows = []
    summaries = []
    fields = (
        "fixed_rounds",
        "adaptive_rounds",
        "fixed_labels",
        "adaptive_labels",
        "fixed_timely",
        "adaptive_timely",
        "log_lower",
        "log_upper",
        "fastest_rounds",
        "slowest_rounds",
        "capacity_ceiling",
    )
    base = [
        (rule, case)
        for rule, case, budget, direction in design
        if budget == BUDGET and direction == "original"
    ]
    for capacity, extra in product((None, 8), (0, 3)):
        groups = defaultdict(list)
        for rule, case in base:
            schedule = Schedule((1,) * rule.size, extra, capacity)
            costs = constrained(
                rule, case.population, schedule, GROUPS[case.group].price
            )
            row = {
                **case._asdict(),
                "eligible": case.eligible,
                "panel": rule.size,
                **costs,
            }
            rows.append(row)
            groups[case.group].append(row)
        for name, group in groups.items():
            summaries.append(
                {
                    "group": name,
                    "capacity": capacity,
                    "extra": extra,
                    **averages(group, fields),
                }
            )
    write("schedules", rows)
    return summaries


def main() -> None:
    # Adjacent populations with the same rule and alphabet share the prefix count.
    design = sorted(variants(), key=lambda x: (x[0].cutoffs, x[1].ties == 0))
    results = {
        "budget": BUDGET,
        "deadline": DEADLINE,
        "alpha": ALPHA,
        "settings": comparisons(design),
        "schedules": schedules(design),
    }
    path = RUNS / "results.json"
    path.write_text(
        json.dumps(results, default=decimal, allow_nan=False, separators=(",", ":"))
    )
    print(f"{path} · {len(results['settings'])} settings")


if __name__ == "__main__":
    main()
