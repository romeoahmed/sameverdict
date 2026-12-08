"""Independent finite-urn decision references for signed audit transcripts."""

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb


@lru_cache(maxsize=8192)
def _sign_mass(a: int, b: int) -> Fraction:
    # Substitute p=(1+x)/2 in the positive-half beta integral and expand (1+x)^a.
    integral = sum(
        (Fraction(comb(a, j), (j + b + 1) * comb(j + b, b)) for j in range(a + 1)),
        Fraction(),
    )
    return integral * Fraction(comb(a + b, a), 2 ** (a + b))


@dataclass(frozen=True, slots=True)
class _Urn:
    size: int
    a: int
    b: int
    z: int
    binary: bool

    @property
    def low(self):
        return 2 * self.a + self.z - self.size

    @property
    def high(self):
        return self.size - 2 * self.b - self.z

    def predictive(self, directional):
        if directional:
            return _sign_mass(self.a, self.b)
        k = 2 if self.binary else 3
        return Fraction(1, comb(self.a + self.b + self.z + k - 1, k - 1))

    def mass(self, p, n, directional):
        ways = comb(p, self.a) * comb(n, self.b)
        if directional:
            return Fraction(ways, comb(p + n, self.a + self.b))
        ways *= comb(self.size - p - n, self.z)
        return Fraction(ways, comb(self.size, self.a + self.b + self.z))

    def all(self, directional):
        for p in range(self.a, self.size - self.b - self.z + 1):
            upper = self.size - self.z - p
            for n in range(upper if self.binary else self.b, upper + 1):
                yield p - n, self.mass(p, n, directional)


@lru_cache(maxsize=16384)
def _constrained(urn, lo, hi, directional, quick=False):
    # For a fixed positive population p, find the modal negative count n
    # in the strip lo <= p-n <= hi. This parameterization never fixes T.
    a, b, z = urn.a, urn.b, urn.z
    limit = urn.size - z
    first = max(a, b + lo)
    last = min(limit - b, (limit + hi) // 2)
    if first > last:
        return Fraction(0), lo
    if quick:
        m = a + b + z
        guess = urn.size * a // max(1, m)
        positives = {first, last, (first + last) // 2, max(first, min(last, guess))}
    else:
        positives = range(first, last + 1)
    best = Fraction(0)
    gain = lo
    for p in positives:
        upper = min(limit - p, p - lo)
        lower = max(b, p - hi, limit - p if urn.binary else 0)
        if lower > upper:
            continue
        if directional:
            mode = b * p // a if a else upper
        else:
            mode = b * (urn.size - p + 1) // (b + z) if b + z else upper
        n = max(lower, min(upper, mode))
        mass = urn.mass(p, n, directional)
        if mass > best:
            best, gain = mass, p - n
    return best, gain


@lru_cache(maxsize=32768)
def _reference(first, second, alpha, directional, exhaustive):
    threshold = first.predictive(directional) * second.predictive(directional) * alpha
    if exhaustive:
        return all(
            p * q <= threshold
            for (d, p), (e, q) in product(
                first.all(directional), second.all(directional)
            )
            if d + e <= 0
        )
    # Bound the first gain by compatibility; the second gain must be <= -first.
    low, high = first.low, min(first.high, -second.low)
    if low > high:
        return True
    for d in {low, high, (low + high) // 2, max(low, min(high, 0))}:
        p, _ = _constrained(first, low, d, directional, True)
        q, _ = _constrained(second, second.low, -d, directional, True)
        if p * q > threshold:
            return False
    stack = [(low, high)]
    while stack:
        lo, hi = stack.pop()
        p, d = _constrained(first, lo, hi, directional)
        q, e = _constrained(second, second.low, -lo, directional)
        if p * q <= threshold:
            continue
        if d + e <= 0:
            return False
        cut = (d - e) // 2
        stack.extend(((lo, cut), (cut + 1, hi)))
    return True


def reference_pass(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    *,
    binary: bool = False,
    directional: bool = False,
    exhaustive: bool = False,
) -> bool:
    """Replay verified signs by exhaustive enumeration or exact constrained modes."""

    def urn(size, sample, two):
        return _Urn(size, sample.count(1), sample.count(-1), sample.count(0), two)

    return _reference(
        urn(s, single, binary), urn(r, paired, False), alpha, directional, exhaustive
    )
