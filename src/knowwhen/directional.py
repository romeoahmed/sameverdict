"""Exact finite-urn bets on signs and the frequency of discordance."""

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import cache, lru_cache
from itertools import accumulate
from math import comb
from typing import Literal

type _Predictor = Literal["neutral", "symmetric", "guarded"]


@lru_cache(maxsize=512)
def _predictive(positive: int, negative: int) -> Fraction:
    """Sign histogram mass under a uniform positive-rate prior on [1/2, 1]."""
    count = positive + negative
    partial = sum(comb(count + 1, j) for j in range(positive + 1))
    return Fraction(partial, (count + 1) * 2**count)


@dataclass(frozen=True, slots=True)
class _Sample:
    size: int
    positive: int
    negative: int
    zeros: int
    min_nonzero: int

    @property
    def signs(self) -> int:
        return self.positive + self.negative

    @property
    def max_nonzero(self) -> int:
        return self.size - self.zeros

    @property
    def min_gain(self) -> int:
        return 2 * self.positive - self.max_nonzero

    @property
    def max_gain(self) -> int:
        return self.max_nonzero - 2 * self.negative

    @classmethod
    def observe(cls, size: int, gains: Sequence[int], binary: bool) -> _Sample:
        positive, negative = gains.count(1), gains.count(-1)
        zeros = len(gains) - positive - negative
        if size < len(gains) or zeros != gains.count(0):
            raise ValueError(f"Invalid signed sample for population size {size}.")
        if binary and zeros:
            raise ValueError("Binary prediction disagreements cannot yield zero gain.")
        return cls(
            size, positive, negative, zeros, size if binary else positive + negative
        )

    def predictive(self, predictor: _Predictor, binary: bool) -> Fraction:
        if predictor == "symmetric":
            categories = 2 if binary else 3
            return Fraction(
                1, comb(self.signs + self.zeros + categories - 1, categories - 1)
            )
        one_sided = _predictive(self.positive, self.negative)
        if predictor == "neutral":
            return one_sided
        guarded = (3 * one_sided + Fraction(1, self.signs + 1)) / 4
        return guarded if binary else guarded / (self.signs + self.zeros + 1)

    def envelope(self, cap: int, rate: bool, *, witness: bool = False) -> Fraction:
        """Largest histogram mass at gain <= cap, or a feasible lower bound."""
        low = max(self.min_nonzero, 2 * self.positive - cap)
        high = self.max_nonzero
        if low > high:
            return Fraction(0)
        signs = self.signs
        sample_size = signs + self.zeros
        if not rate and (signs == 0 or low == signs):
            return Fraction(1)
        totals: Sequence[int] | set[int] = range(low, high + 1)
        if witness:
            fit = self.size * signs // max(1, sample_size)
            totals = {low, high, (low + high) // 2, max(low, min(high, fit))}
        # For fixed T the upper mode is floor(a(T+1)/h), clipped to the null.
        best = Fraction(0)
        constant = comb(self.size, sample_size) if rate else 1
        for total in totals:
            pos = min(
                self.positive * (total + 1) // max(1, signs),
                (total + cap) // 2,
                total - self.negative,
            )
            ways = comb(pos, self.positive) * comb(total - pos, self.negative)
            if rate:
                ways *= comb(self.size - total, self.zeros)
                denominator = constant
            else:
                denominator = comb(total, signs)
            if ways * best.denominator > denominator * best.numerator:
                best = Fraction(ways, denominator)
        return best

    def full_profile(self) -> list[int]:
        """Maximum full-histogram numerator for each exact gain in increasing order."""
        result = []
        for gain in range(self.min_gain, self.max_gain + 1):
            low = max(
                self.negative, self.positive - gain, (self.min_nonzero - gain + 1) // 2
            )
            high = (self.max_nonzero - gain) // 2
            if low > high:  # A fixed binary total rules out the opposite parity.
                result.append(0)
                continue
            # At fixed gain the mass is log-concave in the population negative count.
            while low < high:
                mid = (low + high) // 2
                pos = mid + gain
                zeros = self.size - mid - pos
                rise = (
                    (mid + 1)
                    * (pos + 1)
                    * (zeros - self.zeros)
                    * (zeros - self.zeros - 1)
                )
                fall = (
                    (mid + 1 - self.negative)
                    * (pos + 1 - self.positive)
                    * zeros
                    * (zeros - 1)
                )
                if rise > fall:
                    low = mid + 1
                else:
                    high = mid
            result.append(
                comb(low, self.negative)
                * comb(low + gain, self.positive)
                * comb(self.size - 2 * low - gain, self.zeros)
            )
        return result


def _joint_max(first: _Sample, second: _Sample, rate: bool, quick: bool) -> Fraction:
    """Maximum product of compatible null masses over all gain splits."""
    low, high = first.min_gain, min(first.max_gain, -second.min_gain)
    if quick:
        split = (low, high, max(low, min(high, 0)), (low + high) // 2)
        return max(
            first.envelope(d, rate, witness=True)
            * second.envelope(-d, rate, witness=True)
            for d in split
        )

    if rate:
        first_profile = first.full_profile()
        second_prefix = list(accumulate(second.full_profile(), max))
        maximum = max(
            first_profile[d - low]
            * second_prefix[min(-d, second.max_gain) - second.min_gain]
            for d in range(low, high + 1)
        )
        denominator = comb(first.size, first.signs + first.zeros) * comb(
            second.size, second.signs + second.zeros
        )
        return Fraction(maximum, denominator)

    @cache
    def left(cap: int) -> Fraction:
        return first.envelope(cap, rate)

    @cache
    def right(cap: int) -> Fraction:
        return second.envelope(cap, rate)

    best = Fraction(0)
    intervals = [(low, high)]
    while intervals:
        lo, hi = intervals.pop()
        if left(hi) * right(-lo) <= best:
            continue
        mid = (lo + hi) // 2
        best = max(best, left(mid) * right(-mid))
        if lo < mid:
            intervals.append((lo, mid - 1))
        if mid < hi:
            intervals.append((mid + 1, hi))
    return best


def _test(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    binary: bool,
    components: tuple[_Predictor, ...],
) -> bool:
    first = _Sample.observe(s, single, binary)
    second = _Sample.observe(r, paired, False)
    if first.min_gain + second.min_gain > 0:
        return True
    predictors = [
        first.predictive(predictor, binary) * second.predictive(predictor, False)
        for predictor in components
    ]
    for quick in (True, False):
        # A feasible urn in each component bounds its infimal capital from above.
        capital = sum(
            predicted / _joint_max(first, second, predictor != "neutral", quick)
            for predictor, predicted in zip(components, predictors, strict=True)
        )
        if alpha * capital < len(components):
            return False
    return True


def joint_pass(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    *,
    binary: bool = False,
) -> bool:
    """Predict the full histogram using a symmetric Dirichlet prior in each stratum."""
    return _test(s, r, single, paired, alpha, binary, ("symmetric",))


def directional_pass(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    *,
    binary: bool = False,
) -> bool:
    """Bet on each stratum's discordant signs and leave zero frequency neutral."""
    return _test(s, r, single, paired, alpha, binary, ("neutral",))


def rate_pass(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    *,
    binary: bool = False,
) -> bool:
    """Predict both discordance frequency and signs, with a two-sided sign tail."""
    return _test(s, r, single, paired, alpha, binary, ("guarded",))


def robust_pass(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    *,
    binary: bool = False,
) -> bool:
    """Average the infimal capitals of the neutral and rate-aware predictors."""
    return _test(s, r, single, paired, alpha, binary, ("neutral", "guarded"))


def pooled_pass(
    s: int,
    r: int,
    single: Sequence[int],
    paired: Sequence[int],
    alpha: Fraction,
    *,
    binary: bool = False,
) -> bool:
    """Test a uniform permutation, excluding urns inconsistent with purchased units."""
    first = _Sample.observe(s, single, binary)
    second = _Sample.observe(r, paired, False)
    pooled = _Sample(
        s + r,
        first.positive + second.positive,
        first.negative + second.negative,
        first.zeros + second.zeros,
        first.min_nonzero + second.min_nonzero,
    )
    cutoff = alpha * pooled.predictive("neutral", False)
    return (
        pooled.envelope(0, False, witness=True) <= cutoff
        and pooled.envelope(0, False) <= cutoff
    )
