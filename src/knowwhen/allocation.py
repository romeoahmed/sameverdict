"""Predictable, cost-aware acquisition rules for two finite strata."""

from fractions import Fraction


def priority(size: int, gains: list[int], cost: int) -> Fraction:
    """Estimate variance reduction per next label with two pseudo-observations."""
    m = len(gains)
    numerator = (sum(z * z for z in gains) + 2) * (m + 2) - sum(gains) ** 2
    return Fraction(size**2 * numerator, cost * (m + 1) * (m + 2) ** 3)


def information(sizes, gains):
    """Score a one-step log-growth bound at a constrained quadratic null fit."""
    remaining = [n - len(z) for n, z in zip(sizes, gains, strict=True)]
    totals = [sum(z) for z in gains]
    # A weakly favorable prior supplies finite variance on constant streams.
    mean = [Fraction(g + 1, len(z) + 3) for g, z in zip(totals, gains, strict=True)]
    var = [
        Fraction(sum(v * v for v in z) + 3, len(z) + 3) - p * p
        for z, p in zip(gains, mean, strict=True)
    ]
    excess = sum(totals) + sum(n * p for n, p in zip(remaining, mean, strict=True))
    if excess <= 0:
        return [
            priority(n, z, i + 1)
            for i, (n, z) in enumerate(zip(sizes, gains, strict=True))
        ]
    slopes = [
        n * v / (len(z) + 1) for n, v, z in zip(remaining, var, gains, strict=True)
    ]
    active = {i for i in range(2) if remaining[i]}
    displacement = [Fraction(0), Fraction(0)]
    while active:
        scale = excess / sum(remaining[i] * slopes[i] for i in active)
        clipped = {i for i in active if scale * slopes[i] > 1 + mean[i]}
        for i in active:
            displacement[i] = min(1 + mean[i], scale * slopes[i])
        if not clipped:
            break
        excess -= sum(remaining[i] * displacement[i] for i in clipped)
        active -= clipped
    values = []
    for i, (d, v) in enumerate(zip(displacement, var, strict=True)):
        second = v + d * d
        bet = min(Fraction(1, 4), d / (2 * second))
        values.append((bet * d - bet * bet * second) / (i + 1))
    return values


def select(allocation, sizes, gains, available):
    """Return the next affordable stratum using only earlier purchases."""
    if len(available) == 1 or allocation == "single":
        return available[0]
    if allocation == "proportional":
        scores = [Fraction(n, len(z) + 1) for n, z in zip(sizes, gains, strict=True)]
    elif allocation == "variance":
        scores = [
            priority(n, z, i + 1)
            for i, (n, z) in enumerate(zip(sizes, gains, strict=True))
        ]
    else:
        scores = information(sizes, gains)
    return max(available, key=scores.__getitem__)
