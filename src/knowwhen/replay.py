"""Verify an archived audit against its frozen design and source labels."""

from collections.abc import Iterator, Mapping
from fractions import Fraction

from knowwhen.audit import Result, run
from knowwhen.certificates import Method
from knowwhen.diff import Diff, Difficulty, freeze
from knowwhen.ledger import replay_ledger
from knowwhen.validation import DEFAULT_ALPHA, exactly_equal, is_natural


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

    def released() -> Iterator[tuple[int, ...]]:
        for event in result.events:
            group = diff.singles if event.stratum == "S" else diff.pairs
            if (
                event.stratum not in ("S", "P")
                or not is_natural(event.index)
                or event.index >= len(group)
            ):
                raise ValueError("Invalid recorded purchase.")
            yield group[event.index].ids

    expected = run(
        diff,
        replay_ledger(budget, truth, released()),
        seed=seed,
        alpha=alpha,
        method=method,
        allocation=allocation,
    )
    if not exactly_equal(result, expected):
        raise ValueError(
            "Audit transcript differs from its frozen design or source labels."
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
