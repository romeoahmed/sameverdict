"""Decide whether to switch a whole policy using only purchased unit gains."""

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Literal, assert_never

from knowwhen.allocation import COSTS, Allocation, select
from knowwhen.certificates import (
    Method,
    pooled_pass,
    stratified_pass,
)
from knowwhen.diff import Diff
from knowwhen.ledger import STRATA, Event, Ledger
from knowwhen.sampling import memberships, orders
from knowwhen.tails import fixed_pass, shifted_pvalue
from knowwhen.validation import DEFAULT_ALPHA, validate_level

type Reason = Literal["census", "certified", "determined", "budget"]
type Decision = tuple[bool, Reason]


@dataclass(frozen=True, slots=True)
class Result:
    """Whole-policy decision and its ordered purchases."""

    events: tuple[Event, ...]
    approved: bool
    reason: Reason

    @property
    def cost(self) -> int:
        """Count labels in the observed transcript."""
        return sum(len(event.labels) for event in self.events)


@dataclass(slots=True)
class _Draws:
    diff: Diff
    ledger: Ledger
    order: tuple[list[int], list[int]]
    pooled_order: Iterator[int]
    events: list[Event] = field(default_factory=list)
    gains: tuple[list[int], list[int]] = field(default_factory=lambda: ([], []))

    def take(self, h: int, index: int) -> None:
        unit = (self.diff.singles, self.diff.pairs)[h][index]
        labels = self.ledger.buy(unit.ids)
        if self.diff.binary and any(label > 1 for label in labels):
            raise ValueError(f"purchased labels {labels!r} contradict binary=True")
        self.events.append(Event(STRATA[h], index, labels))
        self.gains[h].append(unit.gain(labels))

    def draw(self, h: int) -> None:
        self.take(h, self.order[h][len(self.gains[h])])

    def next_stratum(self, allocation: Allocation) -> int | None:
        if allocation is Allocation.POOLED:
            return (
                next(self.pooled_order) if self.ledger.remaining >= max(COSTS) else None
            )
        available = [
            h
            for h, price in enumerate(COSTS)
            if price <= self.ledger.remaining
            and len(self.gains[h]) < len(self.order[h])
        ]
        return (
            select(allocation, tuple(map(len, self.order)), self.gains, available)
            if available
            else None
        )


def _tail(gains: Sequence[int], size: int, offset: int = 0) -> Fraction:
    return shifted_pvalue(
        gains.count(1),
        gains.count(-1),
        sampled=len(gains),
        population=size,
        null_gain=offset,
    )


def _terminal(draws: _Draws, method: Method, alpha: Fraction) -> Decision:
    s, r = map(len, draws.order)
    single, paired = draws.gains
    if method is Method.POOLED or s > draws.ledger.remaining:
        while draws.ledger.remaining >= max(COSTS):
            draws.draw(next(draws.pooled_order))
        approved = _tail(single + paired, s + r) <= alpha
    else:
        for _ in range(s):
            draws.draw(0)
        gain = sum(single)
        if gain > r or gain <= -r:
            return gain > r, "determined"
        while draws.ledger.remaining >= COSTS[1]:
            draws.draw(1)
        approved = _tail(paired, r, -gain) <= alpha
    return approved, "certified" if approved else "budget"


def run(
    diff: Diff,
    ledger: Ledger,
    *,
    seed: int,
    alpha: Fraction = DEFAULT_ALPHA,
    method: str = Method.TERMINAL,
    allocation: str | None = None,
) -> Result:
    """Buy whole units until the frozen rule stops. An affordable census comes first."""
    validate_level(alpha)
    selected = Method(method)
    design = Allocation(allocation) if allocation is not None else Allocation.VARIANCE
    if allocation is not None and selected not in (Method.DIRECTIONAL, Method.RATE):
        raise ValueError(
            f"{method!r} fixes its sampling design, got allocation={allocation!r}"
        )
    sizes = len(diff.singles), len(diff.pairs)
    order, residual = orders(*sizes, seed)
    draws = _Draws(diff, ledger, order, memberships(*sizes, residual))
    if ledger.remaining >= diff.census_cost:
        for h, size in enumerate(sizes):
            for index in range(size):
                draws.take(h, index)
        return Result(tuple(draws.events), sum(map(sum, draws.gains)) > 0, "census")

    decision: Decision
    match selected:
        case Method.TERMINAL | Method.POOLED:
            decision = _terminal(draws, selected, alpha)
        case Method.FIXED:
            while (h := draws.next_stratum(Allocation.PROPORTIONAL)) is not None:
                draws.draw(h)
            approved = fixed_pass(*sizes, *draws.gains, alpha)
            decision = approved, "certified" if approved else "budget"
        case Method.POOLED_SIGN:
            while (h := draws.next_stratum(Allocation.POOLED)) is not None:
                draws.draw(h)
                if pooled_pass(*sizes, *draws.gains, alpha, binary=diff.binary):
                    return Result(tuple(draws.events), True, "certified")
            decision = False, "budget"
        case Method.DIRECTIONAL | Method.RATE:
            while (h := draws.next_stratum(design)) is not None:
                draws.draw(h)
                if stratified_pass(
                    *sizes, *draws.gains, alpha, method=selected, binary=diff.binary
                ):
                    return Result(tuple(draws.events), True, "certified")
            decision = False, "budget"
        case _:
            assert_never(selected)
    return Result(tuple(draws.events), *decision)
