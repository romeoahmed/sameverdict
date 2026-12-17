"""Fixed decisions on wins, ties and losses. No sampling or label access."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise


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
        q = self.cutoffs[-1]
        return min(q, self.size + 1 - q)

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
    def sign_test(
        cls, population: int, size: int, alpha: Fraction = Fraction(1, 20)
    ) -> Rule:
        """Test total wins <= losses on a uniform panel without replacement."""
        if type(population) is not int or type(size) is not int:
            raise TypeError("Population and panel sizes must be integers.")
        if not 0 <= size <= population:
            raise ValueError("Panel size must be between zero and the population size.")
        if not isinstance(alpha, Fraction) or not 0 < alpha < 1:
            raise ValueError("Use a Fraction strictly between zero and one.")
        if size == population:
            return cls(tuple(h // 2 + 1 for h in range(size + 1)))
        return cls(_sign_cutoffs(population - size, size, alpha))


def _sign_cutoffs(outside: int, size: int, alpha: Fraction) -> tuple[int, ...]:
    """Follow the first passing count through the balanced urns in docs/sign-test.md."""
    # At h draws, a is the last failing count. Track subsets above a,
    # exactly at a, and in total. The next cutoff can only stay or rise by one.
    a = tail = 0
    boundary = total = 1
    cutoffs = [1]
    for h in range(size):
        r, grow = divmod(h + outside, 2)
        b = h - a

        # Count (h+1)-subsets above a in the current r-win, r-loss urn.
        above = ((2 * r - h) * tail + (r - a) * boundary) // (h + 1)
        if grow:
            # Insert one win and one loss. Split by taking neither, one, or both.
            both = (h * tail + b * boundary) // outside
            above += 2 * tail + boundary + both
            total = total * (2 * r + 2) * (2 * r + 1) // ((h + 1) * outside)
        else:
            total = total * (2 * r - h) // (h + 1)

        # a < b means the candidate a+1 is at or below half of h+1.
        # Its null envelope is then one. Equality at alpha passes.
        rise = a < b or above * alpha.denominator > total * alpha.numerator
        # Extend the boundary by a win if it moves, otherwise by a loss.
        x, y = (a, b) if rise else (b, a)
        if grow:
            boundary = boundary * (r + 1) ** 2 // ((x + 1) * (r + 1 - y))
        else:
            boundary = boundary * (r - x) // (x + 1)
        if rise:
            a += 1
            above -= boundary
        tail = above
        cutoffs.append(a + 1)
    return tuple(cutoffs)
