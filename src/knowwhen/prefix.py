"""Deployment and simultaneous certification of frozen prefix policies."""

from dataclasses import dataclass
from fractions import Fraction

from knowwhen.allocation import COSTS
from knowwhen.audit import Result
from knowwhen.certificates import (
    Method,
    is_stratified,
    stratified_pass,
)
from knowwhen.diff import Diff
from knowwhen.ledger import STRATA, Event, Ledger, Observe, Stratum, purchase_stream
from knowwhen.validation import DEFAULT_ALPHA, is_natural, validate_bool, validate_level

type Order = tuple[tuple[Stratum, int], ...]


@dataclass(frozen=True, slots=True)
class PrefixResult:
    """A fully observed positive-gain prefix or zero to retain the baseline."""

    length: int
    gain: int
    events: tuple[Event, ...]
    selected_after_observation: bool


def _check_order(diff: Diff, order: Order) -> None:
    if len(set(order)) != len(order):
        raise ValueError("order must contain distinct difference units")
    groups = {"S": diff.singles, "P": diff.pairs}
    for stratum, index in order:
        if (
            stratum not in groups
            or not is_natural(index)
            or index >= len(groups[stratum])
        ):
            raise ValueError(f"unknown prefix unit {(stratum, index)!r}")


def prefix_decision(
    diff: Diff,
    budget: int,
    order: Order,
    best: bool,
    observe: Observe,
) -> tuple[int, int]:
    """Evaluate a fixed or best completed prefix from purchased unit gains."""
    validate_bool(best, "best")
    _check_order(diff, order)
    prices = dict(zip(STRATA, COSTS, strict=True))
    if not best and sum(prices[h] for h, _ in order) > budget:
        raise ValueError("Fixed prefix is unaffordable.")
    total = highest = chosen = 0
    for step, (h, index) in enumerate(order, 1):
        if prices[h] > budget:
            break
        total += observe(STRATA.index(h), index)
        budget -= prices[h]
        if best and total > highest:
            highest, chosen = total, step
    if not best and total > 0:
        return len(order), total
    return chosen, highest


def inspect_prefix(
    diff: Diff,
    ledger: Ledger,
    order: Order,
    *,
    best: bool = False,
) -> PrefixResult:
    """Buy a fixed prefix or deploy the earliest best completed prefix."""
    events: list[Event] = []
    length, gain = prefix_decision(
        diff, ledger.remaining, order, best, purchase_stream(diff, ledger, events)
    )
    return PrefixResult(length, gain, tuple(events), best)


def certified_prefixes(
    diff: Diff,
    result: Result,
    order: Order,
    lengths: tuple[int, ...],
    *,
    alpha: Fraction = DEFAULT_ALPHA,
    method: str = Method.JOINT,
) -> tuple[int, ...]:
    """Certify predeclared prefixes on a verified whole-policy purchase transcript.

    Declare the order, lengths, method and family level before drawing the
    rank. Each projected stratum has uniform within-prefix order. A census of
    a deterministic prefix alone does not provide this randomization.
    """
    _check_order(diff, order)
    if not isinstance(result, Result):
        raise TypeError("prefix certification requires a whole-policy result")
    validate_level(alpha)
    if not is_stratified(method):
        raise ValueError(
            f"partial prefixes require a stratified certificate, got {method!r}"
        )
    if (
        not lengths
        or tuple(sorted(set(lengths))) != lengths
        or any(not is_natural(k) or not 0 < k <= len(order) for k in lengths)
    ):
        raise ValueError(f"invalid prefix lengths {lengths!r}")
    groups = {"S": diff.singles, "P": diff.pairs}
    observed = {
        (e.stratum, e.index): groups[e.stratum][e.index].gain(e.labels)
        for e in result.events
    }
    planned = set(lengths)
    threshold = alpha / len(planned)
    certified = []
    single: list[int] = []
    paired: list[int] = []
    s = 0
    for k, key in enumerate(order[: lengths[-1]], 1):
        is_single = key[0] == "S"
        s += is_single
        if key in observed:
            (single if is_single else paired).append(observed[key])
        if k not in planned:
            continue
        if len(single) + len(paired) == k:
            passed = sum(single) + sum(paired) > 0
        else:
            passed = stratified_pass(
                s, k - s, single, paired, threshold, method=method, binary=diff.binary
            )
        if passed:
            certified.append(k)
    return tuple(certified)
