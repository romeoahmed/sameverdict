"""Verify an archived audit against its frozen design and source labels."""

from collections.abc import Mapping
from fractions import Fraction

from knowwhen.audit import Result, decide
from knowwhen.certificates import Method
from knowwhen.diff import Diff, Difficulty, freeze
from knowwhen.ledger import STRATA, Event
from knowwhen.prefix import Order, PrefixResult, certified_prefixes, prefix_decision
from knowwhen.validation import DEFAULT_ALPHA, exactly_equal, is_natural


class _Transcript:
    """Match each design request to one released event and its source IDs."""

    def __init__(
        self,
        diff: Diff,
        events: tuple[Event, ...],
        truth: Mapping[int, int],
        budget: int,
    ) -> None:
        if not is_natural(budget):
            raise ValueError(
                f"budget must be a nonnegative label count, got {budget!r}"
            )
        self.groups = diff.singles, diff.pairs
        self.binary = diff.binary
        self.events = iter(events)
        self.truth = truth
        self.remaining = budget
        self.seen: set[int] = set()

    def observe(self, h: int, index: int) -> int:
        event = next(self.events, None)
        if (
            event is None
            or not is_natural(event.index)
            or (event.stratum, event.index) != (STRATA[h], index)
        ):
            raise ValueError(f"expected purchase {(STRATA[h], index)!r}")
        unit = self.groups[h][index]
        ids = unit.ids
        if len(ids) > self.remaining or self.seen.intersection(ids):
            raise ValueError(f"unaffordable or repeated purchase {ids!r}")
        if any(i not in self.truth for i in ids):
            raise ValueError(f"missing source labels for {ids!r}")
        labels = tuple(self.truth[i] for i in ids)
        if not exactly_equal(event.labels, labels) or any(
            not is_natural(y) or (self.binary and y > 1) for y in labels
        ):
            raise ValueError(
                f"labels differ from the source or class domain for {ids!r}"
            )
        self.remaining -= len(ids)
        self.seen.update(ids)
        return int(unit.old_prediction != labels[0]) - int(
            unit.new_prediction != labels[-1]
        )

    def finish(self) -> None:
        for _ in self.events:
            raise ValueError("unexpected purchases after stopping")


def verify(
    diff: Diff,
    result: Result,
    *,
    truth: Mapping[int, int],
    budget: int,
    seed: int,
    alpha: Fraction = DEFAULT_ALPHA,
    method: str = Method.TERMINAL,
    allocation: str | None = None,
) -> None:
    """Replay a trusted design, checking every purchase, label, cost and stop.

    Only source labels for purchased IDs are required. Sampling and certificate
    primitives are shared with execution and checked by definition in tests.
    """
    stream = _Transcript(diff, result.events, truth, budget)
    approved, reason = decide(
        diff=diff,
        budget=budget,
        seed=seed,
        alpha=alpha,
        method=method,
        allocation=allocation,
        observe=stream.observe,
    )
    stream.finish()
    if result.approved is not approved or result.reason != reason:
        raise ValueError(
            f"decision differs from replay: expected {(approved, reason)!r}"
        )


def verify_prefix(
    diff: Diff,
    result: PrefixResult,
    *,
    truth: Mapping[int, int],
    budget: int,
    order: Order,
    best: bool = False,
) -> None:
    """Verify purchases and the hybrid selected from complete prefix sums."""
    stream = _Transcript(diff, result.events, truth, budget)
    expected = prefix_decision(diff, budget, order, best, stream.observe)
    stream.finish()
    if result.selected_after_observation is not best or not exactly_equal(
        (result.length, result.gain), expected
    ):
        raise ValueError(f"prefix selection differs from replay: expected {expected!r}")


def verify_certified_prefixes(
    diff: Diff,
    result: Result,
    order: Order,
    lengths: tuple[int, ...],
    reported: tuple[int, ...],
    *,
    alpha: Fraction = DEFAULT_ALPHA,
    method: str = Method.JOINT,
) -> None:
    """Check the reported family after verifying the whole-policy transcript."""
    expected = certified_prefixes(
        diff, result, order, lengths, alpha=alpha, method=method
    )
    if not exactly_equal(reported, expected):
        raise ValueError(
            f"certified prefixes differ from replay: expected {expected!r}"
        )


def verify_design(
    diff: Diff,
    old: Mapping[int, int],
    new: Mapping[int, int],
    *,
    binary: bool = False,
    match_by: Difficulty | None = None,
) -> None:
    """Verify ordered difference units against the two independent policy maps."""
    if not exactly_equal(diff, freeze(old, new, binary=binary, match_by=match_by)):
        raise ValueError("frozen difference disagrees with the source policies")
