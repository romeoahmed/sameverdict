"""Audit additive rejection losses by purchasing one changed row at a time."""

from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from enum import StrEnum
from fractions import Fraction
from functools import cache
from math import gcd, lcm
from typing import assert_never

from knowwhen.audit import Reason
from knowwhen.bounded import BoundedAudit
from knowwhen.diff import validate_policy
from knowwhen.endpoint import bounded_pvalue
from knowwhen.ledger import Ledger
from knowwhen.sampling import permutation
from knowwhen.validation import (
    DEFAULT_ALPHA,
    as_fraction,
    exactly_equal,
    is_natural,
    validate_bool,
    validate_level,
)

type Matrix = tuple[tuple[Fraction, ...], ...]


class ChowMethod(StrEnum):
    """Decision times for a uniformly sampled reject-option audit."""

    TERMINAL = "terminal"
    ANYTIME = "anytime"


def _cost(value: int | Fraction) -> Fraction:
    value = as_fraction(value)
    if not 0 <= value <= 1:
        raise ValueError(f"Expected a rational loss in [0, 1], got {value!r}.")
    return value


@dataclass(frozen=True, slots=True)
class Loss:
    """The same rejection price and truth-by-prediction loss for both policies."""

    reject: Fraction
    matrix: Matrix | None
    classes: int | None

    def at(self, prediction: int | None, label: int) -> Fraction:
        """Evaluate a single frozen action on a purchased label."""
        if prediction is None:
            return self.reject
        if self.matrix is None:
            return Fraction(prediction != label)
        return self.matrix[label][prediction]


@dataclass(frozen=True, slots=True)
class Change:
    """One row's actions and attainable gains, computed without its label."""

    id: int
    old: int | None
    new: int | None
    support: tuple[Fraction, ...]

    @property
    def width(self) -> Fraction:
        """Return the frozen range of attainable gains."""
        return self.support[-1] - self.support[0]

    def gain(self, label: int, loss: Loss) -> Fraction:
        """Evaluate old minus new loss on the released label."""
        if not is_natural(label) or (
            loss.classes is not None and label >= loss.classes
        ):
            raise ValueError(f"Label {label!r} is outside the frozen class domain.")
        return loss.at(self.old, label) - loss.at(self.new, label)


@dataclass(frozen=True, slots=True)
class ChowDiff:
    """Label-dependent changes in ID order and their shifted no-improvement cap."""

    units: tuple[Change, ...]
    loss: Loss
    null_total: Fraction
    endpoints_only: bool

    def __len__(self) -> int:
        """Count the labels in a difference census."""
        return len(self.units)


def freeze_chow(
    old: Mapping[int, int],
    new: Mapping[int, int],
    *,
    reject_cost: Fraction,
    loss: Sequence[Sequence[int | Fraction]] | None = None,
    binary: bool = False,
) -> ChowDiff:
    """Freeze two accepted-ID maps at any coverage and their common loss.

    Matrix rows index truth and columns index predictions. With no matrix,
    use zero-one loss. Absent IDs represent rejection under that policy.
    """
    validate_level(reject_cost, name="reject_cost")
    validate_bool(binary, "binary")
    matrix = None if loss is None else tuple(tuple(map(_cost, row)) for row in loss)
    classes = 2 if binary else None
    if matrix is not None:
        if not matrix or any(len(row) != len(matrix) for row in matrix):
            raise ValueError(
                "loss must be a nonempty square truth-by-prediction matrix."
            )
        if binary and len(matrix) != 2:
            raise ValueError("binary=True requires a two-class loss.")
        classes = len(matrix)
    costs = Loss(reject_cost, matrix, classes)
    validate_policy(old, "old", classes)
    validate_policy(new, "new", classes)

    @cache
    def support(a: int | None, b: int | None) -> tuple[Fraction, ...]:
        if classes is None:
            # Under zero-one loss, every other label has the same effect.
            labels = {v for v in (a, b) if v is not None}
            labels.add(max(labels) + 1)
        else:
            labels = range(classes)
        return tuple(sorted({costs.at(a, y) - costs.at(b, y) for y in labels}))

    changes = []
    frequencies: Counter[tuple[Fraction, ...]] = Counter()
    for i in sorted(old.keys() | new.keys()):
        a, b = old.get(i), new.get(i)
        if a != b:
            values = support(a, b)
            frequencies[values] += 1
            if len(values) > 1:
                changes.append(Change(i, a, b, values))
    # Center each row at its attainable minimum. Unknown labels can only add
    # multiples of the common rational spacing to the resulting population sum.
    shifts = {v - support[0] for support in frequencies for v in support}
    threshold = -sum((k * values[0] for values, k in frequencies.items()), Fraction())
    if any(shifts):
        denominator = lcm(*(v.denominator for v in shifts))
        step = Fraction(gcd(*(int(v * denominator) for v in shifts)), denominator)
        threshold = (threshold // step) * step
    return ChowDiff(tuple(changes), costs, threshold, len(shifts) <= 2)


def verify_chow_design(
    diff: ChowDiff,
    old: Mapping[int, int],
    new: Mapping[int, int],
    *,
    reject_cost: Fraction,
    loss: Sequence[Sequence[int | Fraction]] | None = None,
    binary: bool = False,
) -> None:
    """Reconstruct the design from its signed source policies and loss specification."""
    expected = freeze_chow(old, new, reject_cost=reject_cost, loss=loss, binary=binary)
    if not exactly_equal(diff, expected):
        raise ValueError("Frozen Chow design differs from its source policies or loss.")


@dataclass(frozen=True, slots=True)
class ChowResult:
    """Switch decision and the ordered (ID, label) purchases."""

    purchases: tuple[tuple[int, int], ...]
    approved: bool
    reason: Reason

    @property
    def cost(self) -> int:
        """Count the distinct labels bought."""
        return len(self.purchases)


def run_chow(
    diff: ChowDiff,
    ledger: Ledger,
    *,
    seed: int,
    alpha: Fraction = DEFAULT_ALPHA,
    method: str = ChowMethod.TERMINAL,
) -> ChowResult:
    """Audit total Chow gain on one uniform, single-price permutation."""
    validate_level(alpha)
    design = ChowMethod(method)
    order = permutation(len(diff), seed)
    limit = min(ledger.remaining, len(diff))
    purchases: list[tuple[int, int]] = []

    def shifted(index: int) -> Fraction:
        unit = diff.units[index]
        (label,) = ledger.buy((unit.id,))
        purchases.append((unit.id, label))
        return unit.gain(label, diff.loss) - unit.support[0]

    widths = tuple(unit.width for unit in diff.units)
    capacity = sum(widths, Fraction())
    if diff.null_total < 0 or diff.null_total >= capacity:
        return ChowResult((), diff.null_total < 0, "determined")

    if limit == len(diff):
        total = Fraction()
        for i in order:
            total += shifted(i)
            capacity -= widths[i]
            if design is ChowMethod.ANYTIME and (
                total > diff.null_total or total + capacity <= diff.null_total
            ):
                break
        reason = "census" if len(purchases) == len(diff) else "determined"
        return ChowResult(tuple(purchases), total > diff.null_total, reason)

    approved = False
    match design:
        case ChowMethod.TERMINAL:
            sample = order[:limit]
            observed = tuple(shifted(i) for i in sample)
            room = capacity - sum(widths[i] for i in sample)
            if sum(observed) + room <= diff.null_total:
                return ChowResult(tuple(purchases), False, "determined")
            approved = (
                bounded_pvalue(
                    widths,
                    observed,
                    null_total=diff.null_total,
                    binary=diff.endpoints_only,
                )
                <= alpha
            )
        case ChowMethod.ANYTIME:
            audit = BoundedAudit(
                widths, diff.null_total, alpha, binary=diff.endpoints_only
            )
            for i in order[:limit]:
                decision = audit.observe(shifted(i), widths[i])
                if decision is False:
                    return ChowResult(tuple(purchases), False, "determined")
                if decision is True:
                    approved = True
                    break
        case _:
            assert_never(design)
    return ChowResult(tuple(purchases), approved, "certified" if approved else "budget")


def verify_chow(
    diff: ChowDiff,
    result: ChowResult,
    *,
    truth: Mapping[int, int],
    budget: int,
    seed: int,
    alpha: Fraction = DEFAULT_ALPHA,
    method: str = ChowMethod.TERMINAL,
) -> None:
    """Replay the frozen draw and first crossing against evaluator-owned labels."""

    def source(ids: tuple[int, ...]) -> tuple[int, ...]:
        if any(i not in truth for i in ids):
            raise ValueError("Missing source label for a requested row.")
        return tuple(truth[i] for i in ids)

    expected = run_chow(
        diff, Ledger(budget, source), seed=seed, alpha=alpha, method=method
    )
    if not exactly_equal(result, expected):
        raise ValueError(
            "Chow transcript differs from its frozen design or source labels."
        )
