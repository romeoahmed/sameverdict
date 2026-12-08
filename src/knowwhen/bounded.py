"""Optional betting certificate for losses on a bounded rational scale."""

from collections.abc import Sequence
from fractions import Fraction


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
    if not isinstance(alpha, Fraction) or not 0 < alpha < 1:
        raise ValueError(f"alpha must be a fraction in (0, 1), got {alpha!r}.")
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
