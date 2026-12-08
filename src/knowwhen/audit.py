"""Decide whether to switch a whole policy using only purchased unit gains."""

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import factorial
from typing import Literal, get_args

from knowwhen.allocation import COSTS, Allocation, select
from knowwhen.certificates import (
    is_stratified,
    pooled_pass,
    stratified_pass,
    validate_level,
)
from knowwhen.diff import Diff
from knowwhen.ledger import Event, Ledger, Observe, purchase_stream
from knowwhen.sampling import memberships, orders
from knowwhen.tails import fixed_pass, shifted_pvalue

type RecommendedMethod = Literal["terminal", "pooled-sign", "directional", "fixed"]
type ComparisonMethod = Literal[
    "scheduled", "doubling", "pooled", "joint", "rate", "robust"
]
type Method = RecommendedMethod | ComparisonMethod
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
    sizes: tuple[int, int]
    order: tuple[list[int], list[int]]
    pooled_order: Iterator[int]
    remaining: int
    observe: Observe
    gains: tuple[list[int], list[int]] = field(default_factory=lambda: ([], []))

    def take(self, h: int) -> None:
        history = self.gains[h]
        index = self.order[h][len(history)]
        history.append(self.observe(h, index))
        self.remaining -= COSTS[h]

    def next_stratum(self, allocation: Allocation) -> int | None:
        if allocation == "pooled":
            return next(self.pooled_order) if self.remaining >= max(COSTS) else None
        available = [
            h
            for h, price in enumerate(COSTS)
            if price <= self.remaining and len(self.gains[h]) < self.sizes[h]
        ]
        return (
            select(allocation, self.sizes, self.gains, available) if available else None
        )


def _looks(limit: int, first: int, method: Method) -> tuple[int, ...]:
    if method in {"terminal", "pooled"}:
        return (limit,) if limit else ()
    looks = tuple(first << i for i in range(limit.bit_length()) if first << i <= limit)
    if method == "doubling" or not limit or limit in looks:
        return looks
    return (*looks, limit)


def _tail(gains: Sequence[int], size: int, offset: int = 0) -> Fraction:
    return shifted_pvalue(
        gains.count(1),
        gains.count(-1),
        sampled=len(gains),
        population=size,
        null_gain=offset,
    )


def _checkpoints(draws: _Draws, method: Method, alpha: Fraction) -> Decision:
    s, r = draws.sizes
    single, paired = draws.gains
    budget = draws.remaining
    if method == "pooled" or s > budget:
        # Test whether another whole unit is affordable before reading its stratum.
        looks = _looks(budget, 16, "pooled" if method == "scheduled" else method)
        for limit in looks:
            while budget - draws.remaining + max(COSTS) <= limit:
                draws.take(next(draws.pooled_order))
            if _tail(single + paired, s + r) <= alpha / len(looks):
                return True, "certified"
    else:
        for _ in range(s):
            draws.take(0)
        gain = sum(single)
        if gain > r or gain <= -r:
            return gain > r, "determined"
        looks = _looks(min(r, draws.remaining // COSTS[1]), 8, method)
        for look in looks:
            while len(paired) < look:
                draws.take(1)
            if _tail(paired, r, -gain) <= alpha / len(looks):
                return True, "certified"
    return False, "budget"


def decide(
    diff: Diff,
    budget: int,
    seed: int,
    alpha: Fraction,
    method: Method,
    allocation: Allocation | None,
    observe: Observe,
) -> Decision:
    """Execute the acquisition and stopping design on a purchased-gain stream."""
    sizes = (len(diff.singles), len(diff.pairs))
    if type(seed) is not int or not 0 <= seed < factorial(sum(sizes)):
        value = hex(seed) if type(seed) is int else repr(seed)
        raise ValueError(f"invalid seed {value} for {sum(sizes)} units")
    validate_level(alpha)
    if method not in get_args(RecommendedMethod.__value__) + get_args(
        ComparisonMethod.__value__
    ):
        raise ValueError(f"unknown method {method!r}")
    if allocation is not None:
        if allocation not in get_args(Allocation.__value__):
            raise ValueError(f"unknown allocation {allocation!r}")
        if not is_stratified(method):
            raise ValueError(
                f"{method!r} fixes its sampling design, got allocation={allocation!r}"
            )
    if diff.census_cost <= budget:
        gain = sum(observe(h, i) for h, size in enumerate(sizes) for i in range(size))
        return gain > 0, "census"

    order, residual = orders(*sizes, seed)
    draws = _Draws(sizes, order, memberships(*sizes, residual), budget, observe)
    if method == "fixed":
        while (h := draws.next_stratum("proportional")) is not None:
            draws.take(h)
        approved = fixed_pass(*sizes, *draws.gains, alpha)
        return approved, "certified" if approved else "budget"
    if is_stratified(method) or method == "pooled-sign":
        design = "pooled" if method == "pooled-sign" else allocation or "variance"
        while (h := draws.next_stratum(design)) is not None:
            draws.take(h)
            if method == "pooled-sign":
                approved = pooled_pass(*sizes, *draws.gains, alpha, binary=diff.binary)
            else:
                approved = stratified_pass(
                    *sizes, *draws.gains, alpha, method=method, binary=diff.binary
                )
            if approved:
                return True, "certified"
        return False, "budget"
    return _checkpoints(draws, method, alpha)


def run(
    diff: Diff,
    ledger: Ledger,
    *,
    seed: int,
    alpha: Fraction,
    method: Method = "terminal",
    allocation: Allocation | None = None,
) -> Result:
    """Buy whole units until the frozen decision rule stops or exhausts its budget.

    Stratified sequential methods default to variance allocation. All other
    methods determine their own sampling order. A census takes precedence when
    affordable, including the empty difference.
    """
    events: list[Event] = []
    decision = decide(
        diff,
        ledger.remaining,
        seed,
        alpha,
        method,
        allocation,
        purchase_stream(diff, ledger, events),
    )
    return Result(tuple(events), *decision)
