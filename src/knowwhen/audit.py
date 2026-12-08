"""Decide whether to switch a whole policy using only purchased unit gains."""

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import factorial
from typing import Literal, assert_never

from knowwhen.allocation import COSTS, Allocation, select
from knowwhen.certificates import (
    Method,
    is_stratified,
    pooled_pass,
    stratified_pass,
)
from knowwhen.diff import Diff
from knowwhen.ledger import Event, Ledger, Observe, purchase_stream
from knowwhen.sampling import memberships, orders
from knowwhen.tails import fixed_pass, shifted_pvalue
from knowwhen.validation import DEFAULT_ALPHA, is_natural, validate_level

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
        if allocation is Allocation.POOLED:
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
    if method in (Method.TERMINAL, Method.POOLED):
        return (limit,) if limit else ()
    looks = tuple(first << i for i in range(limit.bit_length()) if first << i <= limit)
    if method is Method.DOUBLING or not limit or limit in looks:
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
    if method is Method.POOLED or s > budget:
        # Test whether another whole unit is affordable before reading its stratum.
        looks = _looks(
            budget, 16, Method.POOLED if method is Method.SCHEDULED else method
        )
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
    *,
    diff: Diff,
    budget: int,
    seed: int,
    alpha: Fraction,
    method: str,
    allocation: str | None,
    observe: Observe,
) -> Decision:
    """Execute the acquisition and stopping design on a purchased-gain stream."""
    sizes = (len(diff.singles), len(diff.pairs))
    if not is_natural(seed) or seed >= factorial(sum(sizes)):
        value = hex(seed) if isinstance(seed, int) else repr(seed)
        raise ValueError(f"invalid seed {value} for {sum(sizes)} units")
    validate_level(alpha)
    selected = Method(method)
    design = None if allocation is None else Allocation(allocation)
    if design is not None and not is_stratified(selected):
        raise ValueError(
            f"{method!r} fixes its sampling design, got allocation={allocation!r}"
        )
    if diff.census_cost <= budget:
        gain = sum(observe(h, i) for h, size in enumerate(sizes) for i in range(size))
        return gain > 0, "census"

    order, residual = orders(*sizes, seed)
    draws = _Draws(sizes, order, memberships(*sizes, residual), budget, observe)
    match selected:
        case Method.FIXED:
            while (h := draws.next_stratum(Allocation.PROPORTIONAL)) is not None:
                draws.take(h)
            approved = fixed_pass(*sizes, *draws.gains, alpha)
            return approved, "certified" if approved else "budget"
        case Method.POOLED_SIGN:
            while (h := draws.next_stratum(Allocation.POOLED)) is not None:
                draws.take(h)
                if pooled_pass(*sizes, *draws.gains, alpha, binary=diff.binary):
                    return True, "certified"
        case Method.JOINT | Method.DIRECTIONAL | Method.RATE | Method.ROBUST:
            while (h := draws.next_stratum(design or Allocation.VARIANCE)) is not None:
                draws.take(h)
                if stratified_pass(
                    *sizes, *draws.gains, alpha, method=selected, binary=diff.binary
                ):
                    return True, "certified"
        case Method.TERMINAL | Method.SCHEDULED | Method.DOUBLING | Method.POOLED:
            return _checkpoints(draws, selected, alpha)
        case _:
            assert_never(selected)
    return False, "budget"


def run(
    diff: Diff,
    ledger: Ledger,
    *,
    seed: int,
    alpha: Fraction = DEFAULT_ALPHA,
    method: str = Method.TERMINAL,
    allocation: str | None = None,
) -> Result:
    """Buy whole units until the frozen decision rule stops or exhausts its budget.

    Stratified sequential methods default to variance allocation. All other
    methods determine their own sampling order. A census takes precedence when
    affordable, including the empty difference.
    """
    events: list[Event] = []
    decision = decide(
        diff=diff,
        budget=ledger.remaining,
        seed=seed,
        alpha=alpha,
        method=method,
        allocation=allocation,
        observe=purchase_stream(diff, ledger, events),
    )
    return Result(tuple(events), *decision)
