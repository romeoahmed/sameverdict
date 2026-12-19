"""Coverage of serial stops, resource limits and study weights."""

from fractions import Fraction
from itertools import permutations

from benchmarks.deadlines import guaranteed, reservations
from benchmarks.power import prefix_bounds
from sameverdict import Plan, Rule, Schedule, run
from study.analysis import curves, metrics, summarize


def test_prefix_probabilities_match_serial_review_and_funded_deadlines():
    population = (4, 1, 2)
    rule = Rule.sign_test(sum(population), 5, Fraction(1, 5))
    ids = tuple(range(rule.size))
    serial = Plan(rule, ids, capacity=1)
    funded = Plan(rule, ids, capacity=2, extra=rule.size - rule.minimum)
    # Repeated signs stand for different IDs, so keep repeated tuples.
    words = list(permutations((1, 1, 1, 1, 0, -1, -1), rule.size))
    stops, on_time = [], 0
    for word in words:

        def buy(keys: tuple[int, ...], values=word) -> dict[int, int]:
            return {i: values[i] for i in keys}

        receipt = run(serial, buy)
        stops.append((receipt.approved, receipt.labels))
        batched = run(funded, buy)
        on_time += batched.approved and batched.rounds <= 2
    for t in range(rule.size + 1):
        lo, hi = prefix_bounds(rule, population, t)
        assert lo == Fraction(sum(a and s <= t for a, s in stops), len(words))
        assert hi - lo == Fraction(sum(s > t for _, s in stops), len(words))
    assert prefix_bounds(rule, population, 4)[0] == Fraction(on_time, len(words))


def test_slowest_pivot_can_be_interior_with_extra_spending():
    # For approval at 18 the four pivots take 3, 4, 3 and 3 rounds.
    # Checking only the endpoints would predict a round too few.
    schedule = Schedule((1,) * 21, extra=1)
    checkpoints = tuple(guaranteed(schedule, 15))
    assert checkpoints[2] < 18 <= checkpoints[3]


def test_mix_sources_before_inverting_the_approval_curve():
    # One source approves at round one. The other has two pairs, one of
    # which never approves. Averaging pairs directly would change both answers.
    rule = Rule.threshold(3, 2)
    sample = []
    for source, wins in (("a", 3), ("b", 2), ("b", 0)):
        row = {
            "group": "one",
            "source": source,
            "budget": 8,
            "panel": 3,
            "minimum": 2,
            "direction": "original",
            "eligible": 3,
            "units": 2,
            "labels": 2,
            "gain": 0,
        }
        law = curves(rule, (wins, 0, 3 - wins), row["budget"])
        sample.append(({**row, **metrics(law)}, law))
    summary = summarize(sample)
    assert summary["approval"] == Fraction(3, 4)
    assert summary["curves"]["adaptive_approval"][1] == Fraction(7, 12)
    assert summary["adaptive_approval_p50"] == 1
    assert summary["adaptive_approval_p90"] == 2
    assert sample[-1][0]["fixed_match"] is None


def test_least_calendar_for_multiple_deadlines():
    # A panel's minimum certificate is enough to determine the entire calendar.
    m, d = 64, 26
    early, late = reservations(m, d, 6), reservations(m, d, 30)
    both = reservations(m, d, 6, 30)
    assert both == [*early, *late[6:]]
    assert sum(both) == 108
    assert sum(reservations(m, d)[:30]) == 128
    assert sum(late) == 78
