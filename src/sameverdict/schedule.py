"""Round boundaries in a fixed purchase order."""

from bisect import bisect_right
from collections.abc import Iterator
from dataclasses import dataclass, field
from itertools import accumulate, islice


@dataclass(frozen=True, slots=True)
class Schedule:
    """Extra is a price allowance for the whole run. Capacity counts units per round."""

    prices: tuple[int, ...]
    extra: int = 0
    capacity: int | None = None
    cumulative: tuple[int, ...] = field(init=False, repr=False)

    def __post_init__(self) -> None:
        if not isinstance(self.prices, tuple) or any(
            type(p) is not int or p <= 0 for p in self.prices
        ):
            raise ValueError("Use a tuple of positive integer prices.")
        if type(self.extra) is not int or self.extra < 0:
            raise ValueError("Extra cost must be a nonnegative integer.")
        if self.capacity is not None and (
            type(self.capacity) is not int or self.capacity <= 0
        ):
            raise ValueError("Capacity must be a positive number of units.")
        object.__setattr__(
            self, "cumulative", tuple(accumulate(self.prices, initial=0))
        )

    def end(self, paid: int, distance: int) -> int:
        """Farthest safe exclusive endpoint, given the nearest possible decision."""
        return self._end(paid, paid + distance, self.extra)

    def _end(self, paid: int, first: int, extra: int) -> int:
        if not 0 <= paid < first <= len(self.prices):
            raise ValueError(
                "The next possible stop must be ahead and inside the panel."
            )
        last = len(self.prices)
        if self.capacity is not None:
            last = min(last, paid + self.capacity)
        if first >= last or extra == 0:
            return min(first, last)
        limit = self.cumulative[first] + extra
        return bisect_right(self.cumulative, limit, first + 1, last + 1) - 1

    def _check_minimum(self, minimum: int) -> None:
        if type(minimum) is not int or not 0 <= minimum <= len(self.prices):
            raise ValueError("The minimum certificate size must fit the panel.")

    def checkpoints(self, minimum: int) -> tuple[int, ...]:
        """Static endpoints for a symmetric rule with this minimum certificate size."""
        self._check_minimum(minimum)
        return tuple(self._checkpoints(minimum, self.extra))

    def _checkpoints(self, minimum: int, extra: int) -> Iterator[int]:
        if minimum == 0:
            return
        t = 0
        while t < len(self.prices):
            t = self._end(t, max(t + 1, minimum), extra)
            yield t

    def extra_for(self, minimum: int, *, rounds: int) -> int:
        """Least total allowance guaranteeing a prefix decision within this deadline."""
        self._check_minimum(minimum)
        if type(rounds) is not int or rounds < 0:
            raise ValueError("Use a nonnegative integer round limit.")
        size = len(self.prices)
        if minimum == 0 or rounds >= size:
            return 0
        if rounds * (self.capacity or size) < size:
            raise ValueError("Capacity alone makes this deadline impossible.")

        # Larger allowances can only move the static checkpoints forward.
        low, high = 0, self.cumulative[-1] - self.cumulative[minimum]
        while low < high:
            trial = (low + high) // 2
            ends = self._checkpoints(minimum, trial)
            # Is there a checkpoint beyond the allowed rounds?
            if next(islice(ends, rounds, None), None) is None:
                high = trial
            else:
                low = trial + 1
        return low
