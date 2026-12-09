"""Budgeted purchases through a label provider owned by the evaluator."""

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from threading import Lock
from typing import Literal

from knowwhen.validation import is_natural

type Stratum = Literal["S", "P"]

STRATA: tuple[Stratum, Stratum] = ("S", "P")


@dataclass(frozen=True, slots=True)
class Event:
    """Labels purchased for one indexed difference unit."""

    stratum: Stratum
    index: int
    labels: tuple[int, ...]


class Ledger:
    """Buy complete disjoint units; the provider can live in another process.

    The provider must supply the requested labels in order, atomically, or raise.
    The audit receives only the purchase capability and its balance.
    """

    def __init__(
        self, budget: int, fetch: Callable[[tuple[int, ...]], tuple[int, ...]]
    ) -> None:
        if not is_natural(budget):
            raise ValueError(f"budget must be a nonnegative integer, got {budget!r}.")
        self._budget = budget
        self._fetch = fetch
        self._seen: set[int] = set()
        self._lock = Lock()

    @property
    def remaining(self) -> int:
        """Return unspent labels."""
        return self._budget - len(self._seen)

    def buy(self, ids: tuple[int, ...]) -> tuple[int, ...]:
        """Commit a validated one- or two-label purchase as a unit."""
        with self._lock:
            if not isinstance(ids, tuple) or len(ids) not in (1, 2):
                raise ValueError(f"Expected one or two frozen IDs, got {ids!r}.")
            if any(not is_natural(i) for i in ids):
                raise ValueError(f"Invalid sample IDs {ids!r}.")
            if len(set(ids)) != len(ids) or self._seen.intersection(ids):
                raise ValueError(f"Purchase repeats an ID in {ids!r}.")
            if len(ids) > self.remaining:
                raise ValueError(f"Purchase {ids!r} exceeds balance {self.remaining}.")
            labels = self._fetch(ids)
            if (
                not isinstance(labels, tuple)
                or len(labels) != len(ids)
                or any(not is_natural(y) for y in labels)
            ):
                raise ValueError(f"Invalid provider labels {labels!r} for IDs {ids!r}.")
            self._seen.update(ids)
            return labels


def replay_ledger(
    budget: int, truth: Mapping[int, int], purchases: Iterable[tuple[int, ...]]
) -> Ledger:
    """Release source labels only for the next archived purchase in replay."""
    released = iter(purchases)

    def fetch(ids: tuple[int, ...]) -> tuple[int, ...]:
        recorded = next(released, ())
        if ids != recorded or any(type(i) is not int for i in recorded):
            raise ValueError("Requested IDs differ from the purchase transcript.")
        if any(i not in truth for i in ids):
            raise ValueError(f"Missing source label for purchase {ids!r}.")
        return tuple(truth[i] for i in ids)

    return Ledger(budget, fetch)
