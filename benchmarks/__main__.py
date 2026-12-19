"""Run the mathematical benchmarks. No data files or random draws."""

import csv
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

from benchmarks import ALPHA, DISAGREEMENTS, PANEL_SIZE
from benchmarks.counting import Histogram, profiles
from benchmarks.deadlines import deadlines
from benchmarks.power import report as power_report
from benchmarks.tails import report as tail_report
from sameverdict import Rule, Schedule


class Row(NamedTuple):
    study: str
    wins: int
    ties: int
    losses: int
    extra: int
    serial_labels: Fraction
    static_rounds: Fraction
    static_labels: Fraction
    adaptive_rounds: Fraction
    adaptive_labels: Fraction
    static_p95: int
    adaptive_p95: int
    static_p99: int
    adaptive_p99: int


def compare(study: str, rule: Rule, population: Histogram | None = None) -> list[Row]:
    serial = profiles(rule, capacity=1, population=population)
    rows = []
    for e in (0, 3):
        fixed = profiles(rule, static=True, extra=e, population=population)
        adaptive = profiles(rule, extra=e, population=population)
        for counts, baseline in sorted(serial.items()):
            cost = baseline.labels
            s, a = fixed[counts], adaptive[counts]
            assert a.rounds <= s.rounds
            assert cost <= a.labels <= cost + e
            assert cost <= s.labels <= cost + e
            rows.append(
                Row(
                    study,
                    *counts,
                    e,
                    cost,
                    s.rounds,
                    s.labels,
                    a.rounds,
                    a.labels,
                    s.percentile(95),
                    a.percentile(95),
                    s.percentile(99),
                    a.percentile(99),
                )
            )
    return rows


def majority() -> list[Row]:
    print("Majority by one vote · sharp worst adaptive round tails under uniform order")
    print("                  Labels bought                  Feedback rounds")
    print(
        "   m   e     serial      fixed   adaptive    fixed  adaptive  p95  p99  worst"
    )
    rows = []
    for power in range(4, 11):
        m = 2**power - 1
        q = (m + 1) // 2
        rule = Rule.threshold(m, q)
        for r in compare("majority", rule, (q, 0, m - q)):
            assert r.serial_labels == Fraction(q * (m + 1), q + 1)
            worst = len(Schedule((1,) * m, r.extra).checkpoints(rule.minimum))
            print(
                f"{m:4} {r.extra:3} {r.serial_labels:10.2f} {r.static_labels:10.2f}"
                f" {r.adaptive_labels:10.2f} {r.static_rounds:8.2f} {r.adaptive_rounds:9.2f}"
                f" {r.adaptive_p95:4} {r.adaptive_p99:4} {worst:6}"
            )
            rows.append(r)
    print("e is the extra allowance. p95 and p99 are adaptive round quantiles.")
    return rows


def sign_test() -> list[Row]:
    rule = Rule.sign_test(DISAGREEMENTS, PANEL_SIZE, ALPHA)
    rows = compare("sign", rule)
    print(
        f"\nSign test · N = {DISAGREEMENTS}, m = {rule.size}, alpha = {ALPHA}"
        " · uniform within each histogram"
    )
    for e in sorted({r.extra for r in rows}):
        group = [r for r in rows if r.extra == e]
        peak = max(group, key=lambda r: r.adaptive_rounds)
        faster = sum(r.adaptive_rounds < r.static_rounds for r in group)
        dearer = sum(r.adaptive_labels > r.static_labels for r in group)
        worst = len(Schedule((1,) * rule.size, e).checkpoints(rule.minimum))
        p95 = max(r.adaptive_p95 for r in group)
        p99 = max(r.adaptive_p99 for r in group)
        print(
            f"Extra {e} · maximum adaptive round quantiles: p95 {p95}, p99 {p99} · worst {worst}"
            f"\n  Highest mean {peak.adaptive_rounds:.6f} at {peak.wins} wins, "
            f"{peak.ties} ties, {peak.losses} losses."
            f"\n  Relative to fixed checkpoints across {len(group)} histograms,"
            f"\n  {faster} have fewer mean rounds and {dearer} have more mean labels."
        )
    deadlines(DISAGREEMENTS, rule)
    return rows


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--csv", type=Path, help="write exact conditional means and round quantiles"
    )
    args = parser.parse_args()
    rows = majority() + sign_test()
    tail_report()
    power_report()
    if args.csv:
        args.csv.parent.mkdir(parents=True, exist_ok=True)
        with args.csv.open("w", newline="", encoding="utf-8") as stream:
            writer = csv.writer(stream)
            writer.writerow(Row._fields)
            writer.writerows(rows)


if __name__ == "__main__":
    main()
