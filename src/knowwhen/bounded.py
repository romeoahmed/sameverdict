"""Rational, one-sided betting for uniform sampling without replacement."""

from collections import Counter
from collections.abc import Sequence
from fractions import Fraction
from math import comb

from knowwhen.validation import as_fraction, validate_bool, validate_level

_STAKES = tuple(Fraction(k, 16) for k in (1, 2, 4, 8, 12))


def _laplace(size: int, cap: int, draws: int, hits: int) -> Fraction:
    """Uniform alternative count likelihood divided by the boundary likelihood."""
    misses = draws - hits
    denominator = (size - cap) * comb(cap, hits) * comb(size - cap, misses)
    if not denominator:
        # Excess hits disprove the null; excess misses rule out every alternative.
        return Fraction(0)
    # Count (draws+1)-subsets of {0,...,size} with their (hits+1)-st order
    # statistic above cap. Summing instead over its location gives the mixture.
    numerator = sum(
        comb(cap + 1, j) * comb(size - cap, draws + 1 - j)
        for j in range(max(0, draws + 1 - size + cap), min(hits, cap + 1) + 1)
    )
    return Fraction(numerator, denominator)


class BoundedAudit:
    """Test a cap on the total of a shifted population with frozen row widths."""

    def __init__(
        self,
        widths: Sequence[int | Fraction],
        null_total: Fraction,
        alpha: Fraction,
        *,
        binary: bool = False,
    ) -> None:
        validate_level(alpha)
        validate_bool(binary, "binary")
        self._widths = Counter(map(as_fraction, widths))
        if any(w < 0 for w in self._widths):
            raise ValueError("Row widths must be nonnegative.")
        self._endpoint = max(self._widths, default=Fraction(0)) if binary else None
        if binary and any(w and w != self._endpoint for w in self._widths):
            raise ValueError("Binary rows must share a common nonzero endpoint.")
        self._cap = as_fraction(null_total)
        if self._endpoint:
            self._cap = (self._cap // self._endpoint) * self._endpoint
        self._remaining = self._size = len(widths)
        self._room = sum((w * n for w, n in self._widths.items()), Fraction())
        self._alpha = alpha
        self._total = Fraction(0)
        self._accounts = [Fraction(1)] * len(_STAKES)
        self.capital = Fraction(1)

    @property
    def decision(self) -> bool | None:
        """Return the forced decision or threshold crossing, otherwise continue."""
        if self._total + self._room <= self._cap:
            return False
        if self._total > self._cap or self.capital * self._alpha >= 1:
            return True
        return None

    def observe(self, value: int | Fraction, width: int | Fraction) -> bool | None:
        """Update on one paid row, then retire its width from the remaining urn."""
        value, width = as_fraction(value), as_fraction(width)
        if self.decision is not None:
            raise ValueError("The audit has already stopped.")
        if not self._widths[width] or not 0 <= value <= width:
            raise ValueError(
                f"Width {width} or gain {value} is outside the remaining support."
            )
        if self._endpoint is not None:
            if value not in (0, self._endpoint):
                raise ValueError("Binary observations must be endpoints.")
            self.capital = _laplace(
                self._size,
                self._cap // self._endpoint,
                self._size - self._remaining + 1,
                (self._total + value) // self._endpoint,
            )
        else:
            # A uniform draw can hit *any* remaining width. Only past IDs and
            # labels inform the next stake and its conditional mean bound.
            bound = min(max(self._widths), (self._cap - self._total) / self._remaining)
            if bound > 0:
                residual = value / bound - 1
                for i, stake in enumerate(_STAKES):
                    self._accounts[i] *= 1 + stake * residual
                self.capital = sum(self._accounts, Fraction()) / len(_STAKES)
        self._total += value
        self._remaining -= 1
        self._room -= width
        self._widths[width] -= 1
        if not self._widths[width]:
            del self._widths[width]
        return self.decision
