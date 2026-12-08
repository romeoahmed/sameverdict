"""Budgeted purchases through a label provider owned by the evaluator."""

from collections.abc import Callable
from threading import Lock


class Ledger:
    """Buy complete disjoint units; the provider can live in another process.

    The provider must supply the requested labels in order, atomically, or raise.
    The audit receives only the purchase capability and its balance.
    """

    def __init__(
        self, budget: int, fetch: Callable[[tuple[int, ...]], tuple[int, ...]]
    ):
        if type(budget) is not int or budget < 0:
            raise ValueError("Expected a nonnegative integer budget.")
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
            if (
                type(ids) is not tuple
                or len(ids) not in (1, 2)
                or any(type(i) is not int or i < 0 for i in ids)
                or len(set(ids)) != len(ids)
                or self._seen.intersection(ids)
                or len(ids) > self.remaining
            ):
                raise ValueError("Unaffordable, invalid or repeated purchase.")
            labels = self._fetch(ids)
            if (
                type(labels) is not tuple
                or len(labels) != len(ids)
                or any(type(y) is not int or y < 0 for y in labels)
            ):
                raise ValueError("Provider returned invalid labels.")
            self._seen.update(ids)
            return labels
