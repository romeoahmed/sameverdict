"""Check the dispatcher against a local census. Share counts, keep receipts private."""

from dataclasses import asdict
from math import isfinite
from random import Random

from benchmarks import Histogram
from benchmarks.study import SETTINGS, rule_for
from benchmarks.study.sources import Case
from sameverdict import Disagreement, Plan, Receipt, run, verify


def _counts(votes: list[int]) -> Histogram:
    return votes.count(1), votes.count(0), votes.count(-1)


def replay(case: Case, price: int) -> tuple[dict, dict]:
    """Use a complete local census as the oracle, never as dispatch feedback."""
    rule = rule_for(len(case.units))
    positions = Random(0).sample(range(len(case.units)), rule.size)
    truth = case.read()
    votes = []
    for u in case.units:
        if isinstance(u, Disagreement):
            label = truth[u.id]
            votes.append(int(label == u.challenger) - int(label == u.incumbent))
        else:
            a, b = float(truth[u.incumbent]), float(truth[u.challenger])
            if not (isfinite(a) and isfinite(b)):
                raise ValueError("Expected finite MQM scores.")
            votes.append(int(b > a) - int(b < a))

    wins, _, losses = _counts([votes[i] for i in positions])
    expected = wins >= rule.cutoffs[wins + losses]

    def review(order: list[int]) -> tuple[list[int], dict]:
        units = tuple(case.units[i] for i in order)
        batches = {}

        def check(
            key: str, capacity: int | None, extra: int, static: bool
        ) -> Receipt[str]:
            plan = Plan(
                rule, units, extra=extra * price, capacity=capacity, static=static
            )
            record = run(plan, lambda ids: {i: truth[i] for i in ids})
            verify(plan, record, truth)
            if record.approved != expected or record.cost != record.labels:
                raise ValueError("Full-panel verdict or bill mismatch.")
            batches[key] = asdict(record)
            return record

        serial = check("serial", 1, 0, False)
        rounds = []
        for capacity, extra in SETTINGS:
            setting = f"{capacity or 'unlimited'}/{extra}"
            adaptive = check(f"adaptive/{setting}", capacity, extra, False)
            fixed = check(f"fixed/{setting}", capacity, extra, True)
            if adaptive.rounds > fixed.rounds:
                raise ValueError("Adaptive review missed a fixed checkpoint.")
            for record in (adaptive, fixed):
                if not serial.cost <= record.cost <= serial.cost + extra * price:
                    raise ValueError("Bill outside the serial allowance.")
            rounds.append(adaptive.rounds)
        return rounds, batches

    result = {
        "incumbent": case.incumbent,
        "challenger": case.challenger,
        "total": case.total,
        "eligible": len(case.units),
        "population": _counts(votes),
    }
    receipts = {"positions": positions}
    for name, order in (("draw", positions), ("source", sorted(positions))):
        result[f"{name}_rounds"], receipts[name] = review(order)
    return result, receipts
