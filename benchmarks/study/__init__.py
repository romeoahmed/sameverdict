"""Exact retrospective comparisons on frozen populations. No training dependencies."""

from collections.abc import Iterator
from fractions import Fraction
from math import perm

from benchmarks import ALPHA, PANEL_SIZE, Histogram, Profile, profiles
from benchmarks.power import prefix_bounds
from sameverdict import Rule, Schedule

DEADLINE = 6
# Capacity and allowance count whole units. A score pair costs two labels.
SETTINGS = ((None, 0), (None, 3), (8, 0), (8, 3))


def rule_for(n: int) -> Rule:
    return Rule.sign_test(n, min(n, PANEL_SIZE), ALPHA)


def _adaptive(
    rule: Rule, population: Histogram, capacity: int | None, extra: int
) -> tuple[Profile, Fraction]:
    """Count ordered ID samples, including suffixes never seen by the buyer."""
    panels = profiles(rule, capacity=capacity, extra=extra, population=population)
    wins, ties, losses = (
        [perm(n, i) for i in range(rule.size + 1)] for n in population
    )
    total = Profile()
    timely = 0
    for (a, z, b), p in panels.items():
        weight = wins[a] * ties[z] * losses[b]
        total.label_sum += weight * p.label_sum
        for r, count in p.round_counts.items():
            total.round_counts[r] += weight * count
        if a >= rule.cutoffs[a + b]:
            timely += weight * (p.round_counts.total() - p.misses(DEADLINE))
    draws = perm(sum(population), rule.size)
    assert total.round_counts.total() == draws
    return total, Fraction(timely, draws)


def fastest(schedule: Schedule, d: int) -> Iterator[int]:
    """Maximal endpoints with two undecided quotas, before clipping to a stop."""
    m, t = len(schedule.prices), 0
    while d and t < m:
        t = schedule.end(t, min(d, (m + 1 - t) // 2))
        yield t


def comparisons(population: Histogram, price: int) -> Iterator[dict]:
    """Pair fixed and adaptive schedules on the same uniform ordered draw."""
    rule = rule_for(sum(population))
    m = rule.size
    bounds = [prefix_bounds(rule, population, t) for t in range(m + 1)]
    forced = [lo for lo, _ in bounds]
    pending = [hi - lo for lo, hi in bounds]
    serial = sum(pending, Fraction())
    assert pending[m] == 0
    p99 = next(t for t, p in enumerate(pending) if p <= Fraction(1, 100))
    for capacity, extra in SETTINGS:
        adaptive, timely = _adaptive(rule, population, capacity, extra)
        schedule = Schedule((1,) * m, extra, capacity)
        fixed = schedule.checkpoints(rule.minimum)
        fast = (0, *fastest(schedule, rule.minimum))
        floor = sum((pending[t] for t in fast), Fraction())
        starts = (0, *fixed)
        fixed_rounds = sum((pending[t] for t in starts), Fraction())
        fixed_units = sum(
            ((end - t) * pending[t] for t, end in zip(starts, fixed)), Fraction()
        )
        by_deadline = starts[min(DEADLINE, len(fixed))]
        room = min(m, DEADLINE * (capacity or m))
        limit = fast[min(DEADLINE, len(fast) - 1)]
        assert (
            forced[by_deadline] <= timely <= forced[limit] <= forced[room] <= forced[m]
        )
        assert floor <= adaptive.rounds <= fixed_rounds
        assert serial <= adaptive.labels <= serial + extra
        assert serial <= fixed_units <= serial + extra
        yield {
            "capacity": capacity or "unlimited",
            "extra_units": extra,
            "approval": forced[m],
            "capacity_ceiling": forced[room],
            "fixed_timely": forced[by_deadline],
            "timely_bound": forced[limit],
            "adaptive_timely": timely,
            "rescued": timely - forced[by_deadline],
            "capacity_loss": forced[m] - forced[room],
            "allowance_loss": forced[room] - timely,
            "full_rounds": (m + capacity - 1) // capacity if capacity else int(m > 0),
            "serial_rounds": serial,
            "fixed_rounds": fixed_rounds,
            "rounds_floor": floor,
            "adaptive_rounds": adaptive.rounds,
            "rounds_saved": fixed_rounds - adaptive.rounds,
            "serial_p99": p99,
            "fixed_p99": next(r for r, t in enumerate(starts) if t >= p99),
            "adaptive_p99": adaptive.percentile(99),
            "serial_late": pending[min(DEADLINE, m)],
            "fixed_late": pending[by_deadline],
            "adaptive_late": Fraction(
                adaptive.misses(DEADLINE), adaptive.round_counts.total()
            ),
            "full_labels": m * price,
            "serial_labels": serial * price,
            "fixed_labels": fixed_units * price,
            "adaptive_labels": adaptive.labels * price,
            "labels_saved": (fixed_units - adaptive.labels) * price,
        }
