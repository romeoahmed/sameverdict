"""Integer certificates for finite round bounds on odd majorities."""

from bisect import bisect_left
from collections.abc import Callable, Iterator
from fractions import Fraction
from functools import cache
from math import comb, factorial, sqrt


def suffix_counter(
    extra: int, *, excess: bool = False, lower: bool = False
) -> Callable[[int, int, int], int]:
    """Bound a sum over binary words with a fixed number of marks.

    Each word scores one for missing the deadline, or the number of
    rounds past it. Only the optional early return for a very uneven
    tally introduces slack. All other transitions are exact.
    """
    choose = cache(comb)

    @cache
    def count(u: int, x: int, r: int) -> int:
        if not x or r * (extra + 1) >= u:
            return 0
        if not r and not excess:
            return choose(u, x)

        # A work limit, independent of the proof. Every word is charged
        # between zero and ceil(u / (extra + 1)) remaining rounds.
        if (2 * x - u) ** 2 > 25 * u:
            if lower:
                return 0
            last = (u + extra) // (extra + 1)
            return choose(u, x) * (last - r if excess else 1)

        step = min(u, min(x, u + 1 - x) + extra)
        v = u - step
        remaining = max(0, r - 1)
        # At r = 0 the excess includes the current round on every word.
        current = 0 if r else choose(u, x)
        return current + sum(
            choose(step, x - z) * count(v, z, remaining)
            for z in range(max(1, x - step), min(x, v) + 1)
        )

    return count


def fair_bound(
    count: Callable[[int, int, int], int], length: int, rounds: int
) -> Fraction:
    """Average a count bound over all equally likely bit strings."""
    return Fraction(
        sum(count(length, x, rounds) for x in range(1, length + 1)), 1 << length
    )


def cases(extra: int) -> Iterator[tuple[int, int, Fraction]]:
    """Suffix length, log offset and squared likelihood bound from finite-rounds.md."""
    if not extra:
        for b in range(3, 11):
            yield 2**b, b, Fraction(2)
        yield 1225, 10, Fraction(3, 2)
        yield 1428, 10, Fraction(9, 8)
        return

    for b in range(1, 7):
        if extra == 64 // 2**b:
            yield 292, b, Fraction(2)
        length = 2**b * (extra + 1)
        if b >= 3 and length <= 64:
            yield length, b, Fraction(2)


def budget_bounds(
    m: int,
    rounds: int,
    *,
    early: Fraction | int,
    late: Fraction | int,
) -> tuple[int, int]:
    """Bracket the allowance for an odd majority at a positive deadline.

    The tests in rates.md use the same squared error at different
    exponents and scales.
    """

    def error_sq(z: Fraction | int) -> Fraction:
        root = Fraction(99, 70)  # Upper bound on √2.
        return (1 + root) ** 2 * (z + 1 + root) / 2

    upper = error_sq(late)
    lower = 4 * error_sq(early + 1)

    def center_sq(extra: int) -> Fraction:
        return Fraction(m + 2 * extra, 2**rounds)

    def clears(x: Fraction | int, y: Fraction | int, error: Fraction) -> bool:
        # √x > √y + √error. Both squarings require a positive left side.
        gap = x - y - error
        return gap > 0 and gap**2 > 4 * y * error

    # Search only below the deterministic guarantee. For a majority Z = 2z.
    candidates = range((m - 1) // (2 * rounds))
    lo = bisect_left(
        candidates,
        True,
        key=lambda e: not clears(center_sq(e + 1), 2 * (e + 1 + early), lower),
    )
    hi = bisect_left(candidates, True, key=lambda e: clears(2 * e, center_sq(e), upper))
    return lo, hi


def _risk(z: Fraction | int) -> Fraction:
    """Upper bound on κ exp(-z) from positive Taylor sums for exp(1) and exp(z)."""

    def lower(x: Fraction | int) -> Fraction:
        return sum((Fraction(x**i, factorial(i)) for i in range(64)), Fraction())

    return 2 / (1 - 1 / lower(1)) / lower(z)


def report_budget() -> None:
    """Price seven rounds and locate a simultaneous window on the critical tally."""
    m, rounds, extra = 1_000_001, 7, 5000
    early, late = Fraction("1.17"), Fraction("5.76")
    assert _risk(early) < Fraction("0.982") and _risk(late) < Fraction("0.00997")
    lo, hi = budget_bounds(m, rounds, early=early, late=late)

    # The endpoint tests refer to the same orders. Monotonicity covers the interval.
    z = 40
    _, start = budget_bounds(m, rounds, early=z, late=z)
    stop, _ = budget_bounds(m, rounds - 1, early=z, late=z)
    assert lo <= hi <= start <= extra < stop
    assert 2 * _risk(z) < Fraction("3e-17")

    hard = (m - 1) // (2 * rounds)
    worst = 1 + (m - 1) // (2 * (extra + 1))
    print(
        f"{m:,} votes · minimum allowance for {rounds} rounds at 99% lies in "
        f"[{lo:,}, {hi:,}]."
        f"\nEvery allowance in [{start:,}, {stop - 1:,}] · exactly {rounds} rounds"
        "\nexcept on a fraction below 3e-17 of central orders."
        f"\nGuaranteeing {rounds} rounds on every order requires {hard:,} extra votes."
        f" The worst order takes {worst} rounds at {extra:,} extra votes."
    )


def report() -> None:
    # Compare squared bounds as fractions. Square roots are for display only.
    risk = Fraction()
    overhead = {1: Fraction(), 2: Fraction()}
    for extra in range(33):
        tail = suffix_counter(extra)
        excess = suffix_counter(extra, excess=True)
        offset = 1 if not extra else 2
        for length, b, ratio in cases(extra):
            risk = max(risk, ratio * fair_bound(tail, length, b + 7) ** 2)
            mean = ratio * fair_bound(excess, length, b + offset) ** 2
            overhead[offset] = max(overhead[offset], mean)

    assert risk < Fraction(93, 10000) ** 2
    assert all(d < (Fraction(49, 20) - a) ** 2 for a, d in overhead.items())

    # A lower bound on the actual central tally rules out an offset of six.
    late = suffix_counter(0, lower=True)(1023, 512, 16)
    witness = Fraction(late, comb(1023, 512))
    assert witness > Fraction(1, 100)

    print(
        "Odd majorities · likelihood-corrected suffix bounds (rounded)"
        f"\nMiss bound {sqrt(risk):.6%}, mean offset bound "
        f"{max(a + sqrt(d) for a, d in overhead.items()):.6f} before first-stage error."
        f"\n512–511 · lower bound on missing round 16 is {witness:.6%}."
    )
    report_budget()


if __name__ == "__main__":
    report()
