"""Fixed decisions on wins, ties and losses. No sampling or label access."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from math import comb

DEFAULT_ALPHA = Fraction(1, 20)


@dataclass(frozen=True, slots=True)
class Rule:
    """With h non-ties in the final panel, approve at cutoffs[h] wins."""

    cutoffs: tuple[int, ...]

    def __post_init__(self) -> None:
        c = self.cutoffs
        if not isinstance(c, tuple) or not c or any(type(x) is not int for x in c):
            raise ValueError("Supply a nonempty tuple of integer cutoffs.")
        if c[0] not in (0, 1) or any(y - x not in (0, 1) for x, y in pairwise(c)):
            raise ValueError("Cutoffs start at 0 or 1 and increase by at most one.")

    @property
    def size(self) -> int:
        return len(self.cutoffs) - 1

    @property
    def minimum(self) -> int:
        """Fewest units that can force either verdict, including zero."""
        return min(self.gaps(0, 0, 0))

    def gaps(self, wins: int, ties: int, losses: int) -> tuple[int, int]:
        """Distances to approval and retention. A nonpositive gap decides."""
        if min(wins, ties, losses) < 0 or wins + ties + losses > self.size:
            raise ValueError("Observed counts must fit the panel.")
        h = self.size - ties
        q = self.cutoffs[h]
        return q - wins, h + 1 - q - losses

    @classmethod
    def threshold(cls, size: int, required: int) -> Rule:
        """Approve on at least required wins. Ties count as misses."""
        if type(size) is not int or type(required) is not int:
            raise TypeError("Size and required wins must be integers.")
        if size < 0 or not 0 <= required <= size + 1:
            raise ValueError(
                "Expected a nonnegative size and a cutoff in [0, size + 1]."
            )
        return cls(tuple(min(required, h + 1) for h in range(size + 1)))

    @classmethod
    def lead(cls, size: int, required: int) -> Rule:
        """Approve when wins minus losses reach required. Ties contribute zero."""
        if type(size) is not int or type(required) is not int:
            raise TypeError("Size and required lead must be integers.")
        if size < 0 or not -size <= required <= size + 1:
            raise ValueError(
                "Expected a nonnegative size and a lead in [-size, size + 1]."
            )
        return cls(
            tuple(min(h + 1, max(0, (h + required + 1) // 2)) for h in range(size + 1))
        )

    @classmethod
    def sign_test(
        cls,
        population: int,
        size: int,
        alpha: Fraction = DEFAULT_ALPHA,
        *,
        margin: int = 0,
    ) -> Rule:
        """Test wins <= losses + margin on a uniform panel without replacement."""
        if type(population) is not int or type(size) is not int:
            raise TypeError("Population and panel sizes must be integers.")
        if not 0 <= size <= population:
            raise ValueError("Panel size must be between zero and the population size.")
        if not isinstance(alpha, Fraction) or not 0 < alpha < 1:
            raise ValueError("Use a Fraction strictly between zero and one.")
        if type(margin) is not int or margin < 0:
            raise ValueError("The net-win margin must be a nonnegative integer.")
        if size == population:
            return cls.lead(size, min(margin, size) + 1)
        return cls(_sign_cutoffs(population - size, size, alpha, margin))


def _tail(wins: int, losses: int, draws: int, start: int) -> int:
    """Upper-tail count starting at an atom on the support."""
    mass = total = comb(wins, start) * comb(losses, draws - start)
    for i in range(start, min(wins, draws)):
        mass = mass * (wins - i) * (draws - i) // ((i + 1) * (losses + i + 1 - draws))
        total += mass
    return total


def _sign_cutoffs(outside: int, size: int, alpha: Fraction, k: int) -> tuple[int, ...]:
    """Track the largest boundary urn. Only an interior peak needs a fresh tail."""
    # Through h=k even a sweep fits the null. At h=k the last failing
    # count is a=k, with no subsets above it in the largest urn.
    if size <= k:
        return tuple(range(1, size + 2))
    cutoffs = list(range(1, k + 2))
    a, tail = k, 0
    atom = comb(outside // 2 + k, k)
    total = comb(2 * (outside // 2) + k, k)
    for h in range(k, size):
        r, grow = divmod(h + outside - k, 2)
        w = r + k
        n = w + r
        b = h - a

        # Count (h+1)-subsets above a. When a win and a loss enter
        # the urn, split by taking neither, exactly one or both.
        above = ((n - h) * tail + (w - a) * atom) // (h + 1)
        if grow:
            both = (h * tail + b * atom) // outside
            above += 2 * tail + atom + both
            total = total * (n + 2) * (n + 1) // ((h + 1) * outside)
        else:
            total = total * (n - h) // (h + 1)

        # Try a+1 wins at h+1 draws. A null census or the largest
        # boundary urn may already force the cutoff to rise.
        rise = a < b + k or above * alpha.denominator > total * alpha.numerator
        denominator = h + 2 * k - 2 * a
        if not rise and denominator > 0:
            peak = k * (a + 1 - k) // denominator
            if peak < r + grow:
                count = _tail(peak + k, peak, h + 1, a + 1)
                rise = (
                    count * alpha.denominator
                    > comb(2 * peak + k, h + 1) * alpha.numerator
                )

        # The last failing cell gains a win if the cutoff rises, a loss otherwise.
        x, y, p, q = (a, b, w, r) if rise else (b, a, r, w)
        if grow:
            atom = atom * (p + 1) * (q + 1) // ((x + 1) * (q + 1 - y))
        else:
            atom = atom * (p - x) // (x + 1)
        if rise:
            a += 1
            above -= atom
        tail = above
        cutoffs.append(a + 1)
    return tuple(cutoffs)
