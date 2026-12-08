"""Audit additive rejection losses by purchasing one changed row at a time."""

from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import gcd, lcm
from typing import Literal

from knowwhen.audit import Reason
from knowwhen.bounded import Bet, BoundedAudit, as_fraction
from knowwhen.certificates import validate_level
from knowwhen.diff import validate_policy
from knowwhen.endpoint import bounded_pvalue
from knowwhen.ledger import Ledger
from knowwhen.sampling import permutation

type Matrix = tuple[tuple[Fraction, ...], ...]
type ChowMethod = Bet | Literal["terminal"]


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

    def gain(self, label: int, loss: Loss) -> Fraction:
        """Evaluate old minus new loss on the released label."""
        if (
            type(label) is not int
            or label < 0
            or (loss.classes is not None and label >= loss.classes)
        ):
            raise ValueError(f"Label {label!r} is outside the frozen class domain.")
        return loss.at(self.old, label) - loss.at(self.new, label)


@dataclass(frozen=True, slots=True)
class ChowDiff:
    """All rows with changed actions, ordered by ID on the original batch."""

    units: tuple[Change, ...]
    loss: Loss
    null_total: Fraction
    width: Fraction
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
    if not isinstance(reject_cost, Fraction) or not 0 < reject_cost < 1:
        raise ValueError("reject_cost must be a Fraction strictly between 0 and 1.")
    if type(binary) is not bool:
        raise ValueError("binary must be a boolean.")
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
    for i in sorted(old.keys() | new.keys()):
        a, b = old.get(i), new.get(i)
        if a != b:
            changes.append(Change(i, a, b, support(a, b)))
    frequencies = Counter(u.support for u in changes)
    # Center each row at its attainable minimum. Unknown labels can only add
    # multiples of the common rational spacing to the resulting population sum.
    shifts = {v - support[0] for support in frequencies for v in support}
    width = max(shifts, default=Fraction())
    threshold = -sum((k * values[0] for values, k in frequencies.items()), Fraction())
    if width:
        denominator = lcm(*(v.denominator for v in shifts))
        step = Fraction(gcd(*(int(v * denominator) for v in shifts)), denominator)
        threshold = (threshold // step) * step
    return ChowDiff(tuple(changes), costs, threshold, width, len(shifts) <= 2)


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
    alpha: Fraction,
    method: ChowMethod = "terminal",
) -> ChowResult:
    """Audit total Chow gain on one uniform, single-price permutation."""
    validate_level(alpha)
    if method not in ("terminal", "kelly", "ons", "mixture"):
        raise ValueError(f"unknown Chow method {method!r}")
    order = permutation(len(diff), seed)
    limit = min(ledger.remaining, len(diff))
    purchases: list[tuple[int, int]] = []

    def purchase(index: int) -> Fraction:
        unit = diff.units[index]
        (label,) = ledger.buy((unit.id,))
        purchases.append((unit.id, label))
        return unit.gain(label, diff.loss)

    if limit == len(diff):
        gain = sum(purchase(i) for i in order)
        return ChowResult(tuple(purchases), gain > 0, "census")

    if diff.null_total < 0 or diff.null_total >= len(diff) * diff.width:
        return ChowResult((), diff.null_total < 0, "determined")
    observed = (purchase(i) - diff.units[i].support[0] for i in order[:limit])
    if method == "terminal":
        approved = (
            bounded_pvalue(
                len(diff),
                tuple(observed),
                lower=Fraction(),
                upper=diff.width,
                null_total=diff.null_total,
                binary=diff.endpoints_only,
            )
            <= alpha
        )
    else:
        audit = BoundedAudit(
            len(diff),
            alpha,
            method=method,
            lower=Fraction(),
            upper=diff.width,
            null_total=diff.null_total,
        )
        approved = any(audit.observe(y) for y in observed)
    return ChowResult(tuple(purchases), approved, "certified" if approved else "budget")


def verify_chow(
    diff: ChowDiff,
    result: ChowResult,
    *,
    truth: Mapping[int, int],
    budget: int,
    seed: int,
    alpha: Fraction,
    method: ChowMethod = "terminal",
) -> None:
    """Replay the frozen draw and first crossing against evaluator-owned labels."""

    def source(ids: tuple[int, ...]) -> tuple[int, ...]:
        if any(i not in truth for i in ids):
            raise ValueError("Missing source label for a requested row.")
        return tuple(truth[i] for i in ids)

    expected = run_chow(
        diff, Ledger(budget, source), seed=seed, alpha=alpha, method=method
    )
    if (
        result != expected
        or type(result.approved) is not bool
        or any(type(i) is not int or type(y) is not int for i, y in result.purchases)
    ):
        raise ValueError(
            "Chow transcript differs from its frozen design or source labels."
        )
