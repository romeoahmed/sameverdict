"""Verify an archived audit against its frozen design and source labels."""

from collections.abc import Mapping
from fractions import Fraction

from knowwhen.allocation import Allocation
from knowwhen.audit import Method, Result, decide
from knowwhen.certificates import Stratified
from knowwhen.diff import Diff, Difficulty, exclusive_ids
from knowwhen.ledger import STRATA, Event
from knowwhen.prefix import Order, PrefixResult, certified_prefixes, prefix_decision


class _Transcript:
    """Match each design request to one released event and its source IDs."""

    def __init__(
        self,
        diff: Diff,
        events: tuple[Event, ...],
        truth: Mapping[int, int],
        budget: int,
    ) -> None:
        if type(budget) is not int or budget < 0:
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
            or type(event.index) is not int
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
        if (
            event.labels != labels
            or any(type(y) is not int for y in event.labels)
            or any(
                type(y) is not int or y < 0 or (self.binary and y > 1) for y in labels
            )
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
    alpha: Fraction,
    method: Method = "terminal",
    allocation: Allocation | None = None,
) -> None:
    """Replay a trusted design, checking every purchase, label, cost and stop.

    Only source labels for purchased IDs are required. Sampling and certificate
    primitives are shared with execution and checked by definition in tests.
    """
    stream = _Transcript(diff, result.events, truth, budget)
    approved, reason = decide(
        diff, budget, seed, alpha, method, allocation, stream.observe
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
    if (
        result.selected_after_observation is not best
        or type(result.length) is not int
        or type(result.gain) is not int
        or (result.length, result.gain) != expected
    ):
        raise ValueError(f"prefix selection differs from replay: expected {expected!r}")


def verify_certified_prefixes(
    diff: Diff,
    result: Result,
    order: Order,
    lengths: tuple[int, ...],
    reported: tuple[int, ...],
    *,
    alpha: Fraction,
    method: Stratified = "joint",
) -> None:
    """Check the reported family after verifying the whole-policy transcript."""
    expected = certified_prefixes(
        diff, result, order, lengths, alpha=alpha, method=method
    )
    if reported != expected or any(type(k) is not int for k in reported):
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
    if not old or len(old) != len(new) or diff.binary is not binary:
        raise ValueError("frozen coverage or class domain differs")
    for policy in (old, new):
        if any(
            type(i) is not int
            or i < 0
            or type(y) is not int
            or y < 0
            or (binary and y > 1)
            for i, y in policy.items()
        ):
            raise ValueError("invalid source policy")
    shared = [i for i in old if i in new and old[i] != new[i]]
    old_scores, new_scores = (None, None) if match_by is None else match_by
    removed = exclusive_ids(old, new, old_scores)
    added = exclusive_ids(new, old, new_scores)
    for units, ids in (
        (diff.singles, list(zip(shared, shared, strict=True))),
        (diff.pairs, list(zip(removed, added, strict=True))),
    ):
        if len(units) != len(ids) or any(
            (u.old_id, u.new_id, u.old_prediction, u.new_prediction)
            != (i, j, old[i], new[j])
            for u, (i, j) in zip(units, ids, strict=True)
        ):
            raise ValueError("frozen difference disagrees with the source policies")
