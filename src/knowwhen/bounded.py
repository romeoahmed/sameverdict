"""Exact rational betting on uniformly sampled gains and a two-stratum comparator."""

from collections.abc import Sequence
from fractions import Fraction
from math import ceil, floor
from typing import Literal, get_args

from knowwhen.certificates import validate_level

type Bet = Literal["mixture", "kelly", "ons"]

_GRID = 256
_FRACTIONS = tuple(Fraction(j, 4) for j in range(1, 5))


def as_fraction(value: Fraction | int) -> Fraction:
    """Accept exact numeric inputs and reject floating-point approximations."""
    if type(value) not in (Fraction, int):
        raise ValueError(f"expected an exact rational value, got {value!r}")
    return Fraction(value)


class BoundedAudit:
    """Test a finite population total against a frozen upper bound.

    Supply gains in uniform order without replacement. All gains must lie in
    the declared closed interval. Stop at the first affirmative observation.
    """

    def __init__(
        self,
        size: int,
        alpha: Fraction,
        *,
        method: Bet = "mixture",
        lower: Fraction = Fraction(-1),
        upper: Fraction = Fraction(1),
        null_total: Fraction = Fraction(0),
    ) -> None:
        validate_level(alpha)
        if type(size) is not int or size < 0:
            raise ValueError(f"invalid finite population size {size!r}")
        if method not in get_args(Bet.__value__):
            raise ValueError(f"unknown betting method {method!r}")
        self.lower, self.upper = as_fraction(lower), as_fraction(upper)
        if self.lower > self.upper:
            raise ValueError("lower must be at most upper")
        self.null_total = as_fraction(null_total)
        self.size, self.alpha, self.method = size, alpha, method
        self.count = 0
        self.total = Fraction(0)
        self._wealth = [Fraction(1)] * (len(_FRACTIONS) if method == "mixture" else 1)
        self._stake = Fraction(1, 2)
        self._curvature = Fraction(1)

    def observe(self, value: Fraction | int) -> bool:
        """Add one paid observation and check support and the wealth threshold."""
        value = as_fraction(value)
        if not self.lower <= value <= self.upper:
            raise ValueError(f"gain {value!r} is outside the frozen interval")
        remaining = self.size - self.count
        if not remaining:
            raise ValueError("population is exhausted")
        bound = min(self.upper, (self.null_total - self.total) / remaining)
        past_sum = self.total
        self.total += value
        self.count += 1
        unseen = remaining - 1
        if self.total + unseen * self.lower > self.null_total:
            return True
        if self.total + unseen * self.upper <= self.null_total:
            return False
        if bound == self.lower:
            # A compatible urn at this boundary has only lower endpoints left.
            return False
        residual = (value - bound) / (bound - self.lower)
        if self.method == "mixture":
            for j, stake in enumerate(_FRACTIONS):
                self._wealth[j] *= 1 + stake * residual
        elif self.method == "kelly":
            # Two pseudo-observations, the frozen null mean and the upper endpoint.
            fitted = (past_sum + self.null_total / self.size + self.upper) / (
                self.count + 1
            )
            stake = (
                max(
                    Fraction(0),
                    min(Fraction(1), (fitted - bound) / (self.upper - bound)),
                )
                if bound < self.upper
                else Fraction(0)
            )
            self._wealth[0] *= 1 + stake * residual
        else:
            factor = 1 + self._stake * residual
            self._wealth[0] *= factor
            gradient = residual / factor
            # Round curvature up and the next stake down on a predictable grid.
            self._curvature += Fraction(ceil(gradient**2 * _GRID), _GRID)
            update = self._stake + gradient / self._curvature
            self._stake = min(
                Fraction(3, 4), max(Fraction(0), Fraction(floor(update * _GRID), _GRID))
            )
        return self.alpha * sum(self._wealth) >= len(self._wealth)


def _upper_capital(
    size: int, observed: Sequence[Fraction], total: Fraction, adaptive: bool
) -> Fraction | None:
    """One-sided betting capital for a stratum with total at most total."""
    if total < -size:
        return None
    capital = Fraction(1)
    seen = Fraction(0)
    score, variation = Fraction(1), Fraction(4)
    for t, value in enumerate(observed):
        mean = min(Fraction(1), (total - seen) / (size - t))
        residual = value - mean
        bet = (
            min(Fraction(1, 2), max(Fraction(0), score / variation))
            if adaptive
            else Fraction(1, 4)
        )
        capital *= 1 + bet * residual
        score += residual
        variation += residual**2
        seen += value
        if seen - (size - t - 1) > total:
            return None
    return capital


def bounded_pass(
    s: int,
    r: int,
    single: Sequence[Fraction],
    paired: Sequence[Fraction],
    alpha: Fraction,
    *,
    boxes: int = 8,
    adaptive: bool = False,
) -> bool:
    """Certify bounded rational gains using a finite cover of the composite null."""
    validate_level(alpha)
    if type(boxes) is not int or boxes < 1:
        raise ValueError(f"boxes must be a positive integer, got {boxes!r}.")
    for size, observed in ((s, single), (r, paired)):
        if (
            type(size) is not int
            or size < len(observed)
            or any(type(z) not in (int, Fraction) or not -1 <= z <= 1 for z in observed)
        ):
            raise ValueError("Invalid bounded sample or population size.")
    if len(single) == s and len(paired) == r:
        return sum(single) + sum(paired) > 0
    for j in range(boxes):
        low = Fraction(s * (2 * j - boxes), boxes)
        high = Fraction(s * (2 * (j + 1) - boxes), boxes)
        e1 = _upper_capital(s, single, high, adaptive)
        e2 = _upper_capital(r, paired, -low, adaptive)
        if e1 is not None and e2 is not None and alpha * e1 * e2 < 1:
            return False
    return True
