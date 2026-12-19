"""Exact power, panel design and certificates of optimality on fixed populations."""

from bisect import bisect_left
from collections.abc import Iterator
from fractions import Fraction
from functools import cache
from itertools import islice, pairwise
from math import comb

from benchmarks import ALPHA, DISAGREEMENTS, PANEL_SIZE
from benchmarks.counting import Histogram, Profile, ordered_probability, profiles
from sameverdict import Rule, Schedule


def _count(rule: Rule, population: Histogram) -> int:
    """Update the approving tail by one boundary mass per non-tie row."""
    w, z, l = population
    m = rule.size
    tail = int(rule.cutoffs[0] == 0)
    count = tail * comb(z, m)
    for h, (a, b) in enumerate(pairwise(rule.cutoffs), 1):
        if h > w + l:
            break
        # Extend every approving (h-1)-subset. Only h-subsets with exactly
        # a wins need a correction. See Cutoff.panelCount_eq.
        mass = comb(w, a) * comb(l, h - a)
        correction = a if a == b else a - h
        tail = ((w + l + 1 - h) * tail + correction * mass) // h
        count += tail * comb(z, m - h)
    return count


def approval(rule: Rule, population: Histogram) -> Fraction:
    """Uniform subset probability. The order and schedule have dropped out."""
    return Fraction(_count(rule, population), comb(sum(population), rule.size))


def prefix_bounds(
    rule: Rule, population: Histogram, seen: int
) -> tuple[Fraction, Fraction]:
    """Probabilities of forced and still possible approval after a uniform prefix."""
    if not 0 <= seen <= rule.size:
        raise ValueError("Prefix length must fit the panel.")
    unread = rule.size - seen
    cutoffs = rule.cutoffs[unread:]
    # Both completions have h + unread non-ties. A cutoff above h rejects the row.
    losses = Rule(tuple(min(h + 1, q) for h, q in enumerate(cutoffs)))
    wins = Rule(tuple(max(0, q - unread) for q in cutoffs))
    return approval(losses, population), approval(wins, population)


def boundary(n: int, gain: int) -> Iterator[Histogram]:
    """Every population with this net gain. Try fewest ties first."""
    for l in range((n - gain) // 2, -1, -1):
        yield l + gain, n - 2 * l - gain, l


def design(
    n: int,
    gain: int,
    power: Fraction,
    *,
    margin: int = 0,
    alpha: Fraction = ALPHA,
) -> Rule:
    """Smallest conditional panel attaining the target at or above the planned gain."""
    if not 0 <= margin < gain <= n or not 0 < power <= 1:
        raise ValueError("Require 0 <= margin < gain <= n and power in (0, 1].")
    # Cutoffs jump. A binary search can miss the first feasible size.
    # One witness eliminates a size. At a census every alternative passes.
    for m in range(margin + 1, n):
        rule = Rule.sign_test(n, m, alpha, margin=margin)
        if all(approval(rule, pop) >= power for pop in boundary(n, gain)):
            return rule
    return Rule.sign_test(n, n, alpha, margin=margin)


def enlarge(n: int, m: int, *, margin: int = 0, alpha: Fraction = ALPHA) -> Rule:
    """A separate test controlling unconditional size. Specify it before sampling."""
    rule = Rule.sign_test(n, m, alpha, margin=margin)
    if margin >= n:
        return rule
    nulls = list(boundary(n, margin))
    cap = int(alpha * comb(n, m))
    slack = [cap - _count(rule, pop) for pop in nulls]
    c = list(rule.cutoffs)
    # Visit larger net gains first, breaking ties by fewer losses. Both
    # immediate improvements of a cell have already had their turn.
    for net in range(m, -m - 1, -1):
        for b in range(max(0, -net), (m - net) // 2 + 1):
            a = net + b
            h = a + b
            if c[h] != a + 1 or (b and c[h - 1] > a) or (h < m and c[h + 1] > a + 1):
                continue
            cost = [comb(w, a) * comb(l, b) * comb(z, m - h) for w, z, l in nulls]
            if all(x <= y for x, y in zip(cost, slack)):
                c[h] = a
                slack = [y - x for x, y in zip(cost, slack)]
    return Rule(tuple(c))


def no_tie_cutoff(n: int, m: int, margin: int, alpha: Fraction) -> int:
    """Sharp lower bound on the no-tie cutoff of any unconditional level test."""
    wins = min(n, (n + margin) // 2)
    cap = int(alpha * comb(n, m))
    for a in range(min(m, wins), -1, -1):
        cap -= comb(wins, a) * comb(n - wins, m - a)
        if cap < 0:
            return a + 1
    raise AssertionError("A cutoff of zero would approve every panel.")


def binary_ceiling(n: int, m: int, gain: int, q: int) -> Fraction:
    """Optimal minimum power when alternatives have no ties and q is the cutoff floor."""
    wins = (n + gain + 1) // 2
    return approval(Rule.threshold(m, q), (wins, 0, n - wins))


def _one_tie_limits(
    n: int, m: int, gain: int, margin: int, q: int
) -> tuple[Fraction, Fraction]:
    """Test q-1 wins and one tie against populations with two ties."""
    u = (n - 2 + margin) // 2
    v = (n - 2 + gain + 1) // 2
    # Only rows m, m-1 and m-2 can occur. On those rows these adjacent
    # leads give the smallest accepting and largest rejecting regions.
    d = 2 * q - m - 1
    return approval(Rule.lead(m, d), (u, 2, n - 2 - u)), approval(
        Rule.lead(m, d + 1), (v, 2, n - 2 - v)
    )


def power_bound(n: int, m: int, gain: int, margin: int, alpha: Fraction) -> Fraction:
    """Upper bound on minimum power for any deterministic monotone level test."""
    q = no_tie_cutoff(n, m, margin, alpha)
    bound = binary_ceiling(n, m, gain, q)
    if q > m or gain + 2 > n:
        return bound

    size, ceiling = _one_tie_limits(n, m, gain, margin, q)
    return min(bound, ceiling) if size > alpha else bound


def timely_counts(
    rule: Rule, panels: dict[Histogram, Profile], deadline: int
) -> dict[Histogram, int]:
    """Successful orders for each approving histogram, including zero successes."""
    return {
        h: row.round_counts.total() - row.misses(deadline)
        for h, row in panels.items()
        if h[0] >= rule.cutoffs[rule.size - h[1]]
    }


def timely_power(
    n: int, gain: int, rule: Rule, panels: dict[Histogram, Profile], deadline: int
) -> tuple[Fraction, Histogram, Fraction, int]:
    """Minimum timely approval, witness, conditional coverage and last gain counted."""
    m = rule.size
    good = timely_counts(rule, panels, deadline)
    coverage = min(
        (Fraction(k, panels[h].round_counts.total()) for h, k in good.items()),
        default=Fraction(),
    )

    def joint(pop: Histogram) -> Fraction:
        return ordered_probability(m, pop, good)

    best = min((joint(h), h) for h in boundary(n, gain))
    for g in range(gain + 1, n + 1):
        # Timely approval can be nonmonotone. Ordinary approval still
        # gives a lower bound on all remaining gains at once.
        if all(coverage * approval(rule, h) >= best[0] for h in boundary(n, g)):
            return *best, coverage, g - 1
        best = min(best, min((joint(h), h) for h in boundary(n, g)))
    return *best, coverage, n


def _binary_deadline(
    n: int,
    gain: int,
    target: Fraction,
    deadline: int,
    m: int,
    q: int,
    capacity: int | None,
) -> None:
    """Price timely approval when ordinary power forces the no-tie cutoff."""
    assert binary_ceiling(n, m, gain, q + 1) < target <= binary_ceiling(n, m, gain, q)
    rule = Rule.threshold(m, q)
    wins = (n + gain + 1) // 2
    population = (wins, 0, n - wins)
    hard = Schedule((1,) * m, capacity=capacity).extra_for(
        rule.minimum, rounds=deadline
    )

    @cache
    def power_at(extra: int) -> Fraction:
        panels = profiles(rule, extra=extra, capacity=capacity, population=population)
        return ordered_probability(m, population, timely_counts(rule, panels, deadline))

    # On every order, increasing the allowance can only advance the deadline.
    e = bisect_left(range(hard + 1), target, key=power_at)
    assert 0 < e <= hard and power_at(e - 1) < target <= power_at(e)
    print(
        f"{m:4} {q:4} {capacity or '-':>6} {e:6} {power_at(e - 1):15.6%} {power_at(e):15.6%} {hard:6}"
    )


def report() -> None:
    n, alpha = DISAGREEMENTS, ALPHA
    gain, target, deadline = 64, Fraction(4, 5), 6
    print(f"\nUniform panels · N = {n}, net gain >= {gain}, target power {target:.0%}")
    binary_panels: dict[int, list[tuple[int, int]]] = {}
    for k in (0, 16):
        first = design(n, gain, target, margin=k, alpha=alpha)
        sizes = ((m, no_tie_cutoff(n, m, k, alpha)) for m in range(n + 1))
        feasible = ((m, q) for m, q in sizes if binary_ceiling(n, m, gain, q) >= target)
        choices = list(islice(feasible, 2))
        binary_first = choices[0][0]
        binary_panels[k] = choices
        # A matching construction certifies the first attainable size.
        lower = next(
            m
            for m in range(binary_first, n + 1)
            if power_bound(n, m, gain, k, alpha) >= target
        )
        print(
            f"\nMargin {k} · no-tie alternatives first reach the target at m = {binary_first}."
        )
        print(
            "   m  test           q       size  min power    worst (W, Z, L)    ceiling  no losses  extra"
        )
        for m in sorted({PANEL_SIZE, lower, first.size, first.size + 1}):
            ceiling = power_bound(n, m, gain, k, alpha)
            rule = Rule.sign_test(n, m, alpha, margin=k)
            cases = {"conditional": rule}
            if m == PANEL_SIZE:
                cases["overall"] = enlarge(n, m, margin=k, alpha=alpha)
            elif m in (lower, first.size):
                # The no-tie row leaves two possible leads. The one-tie
                # cell decides which candidate to check on all populations.
                q = no_tie_cutoff(n, m, k, alpha)
                cost, _ = _one_tie_limits(n, m, gain, k, q)
                d = 2 * q - m - 1 if cost <= alpha else 2 * q - m
                net = Rule.lead(m, d)
                if m == first.size:
                    assert all(a <= b for a, b in zip(rule.cutoffs, net.cutoffs))
                cases[f"lead {d}"] = net
            for name, test in cases.items():
                size = max(approval(test, h) for h in boundary(n, k))
                power, witness = min((approval(test, h), h) for h in boundary(n, gain))
                assert size <= alpha and power <= ceiling
                if m == first.size or name != "conditional":
                    assert power == ceiling
                    if m != PANEL_SIZE:
                        assert power >= target
                    assert test.cutoffs[-1] == no_tie_cutoff(n, m, k, alpha)
                no_losses = approval(test, (gain, n - gain, 0))
                extra = Schedule((1,) * m).extra_for(test.minimum, rounds=deadline)
                print(
                    f"{m:4}  {name:11} {test.cutoffs[-1]:3} {size:10.5%}"
                    f" {power:10.4%} {witness!s:>18}"
                    f" {ceiling:10.4%} {no_losses:10.4%} {extra:6}"
                )

        print(f"\nMargin {k} · one panel tie, two population ties")
        print(
            "   m    q   binary cap   null if accepted   given one tie   power if rejected"
        )
        u = (n - 2 + k) // 2
        for m in range(binary_first, first.size + 1):
            q = no_tie_cutoff(n, m, k, alpha)
            binary = binary_ceiling(n, m, gain, q)
            if binary < target:
                continue
            risk, cap = _one_tie_limits(n, m, gain, k, q)
            row = approval(Rule.threshold(m - 1, q - 1), (u, 0, n - 2 - u))
            if m < lower:
                assert risk > alpha and cap < target
            if m < first.size:
                assert row > alpha and cap < target
            print(f"{m:4} {q:4} {binary:12.4%} {risk:18.6%} {row:15.4%} {cap:19.4%}")

        minima = (binary_first, lower, first.size)
        capacities = tuple((m + deadline - 1) // deadline for m in minima)
        print(
            f"Minimum capacity over {deadline} rounds with free allowance"
            f" (binary, overall, conditional): {capacities}"
        )

    print(f"The no-loss population has {gain} wins and {n - gain} ties.")
    print(f"Extra is the least allowance guaranteeing a verdict in {deadline} rounds.")

    print(
        f"\nNo-tie alternatives · first two feasible sizes · approve by round {deadline}"
    )
    for k, choices in binary_panels.items():
        print(f"Margin {k}")
        print("   m    q    cap      e      power(e-1)        power(e)   hard")
        for m, q in choices:
            _binary_deadline(n, gain, target, deadline, m, q, None)
            if k == 0:
                _binary_deadline(n, gain, target, deadline, m, q, 64)

    m, q = binary_panels[0][0]  # First feasible panel at zero margin.
    cap = (m - 1) // deadline
    wins = (n + gain + 1) // 2
    ceiling, _ = prefix_bounds(
        Rule.threshold(m, q), (wins, 0, n - wins), cap * deadline
    )
    print(
        f"At m = {m}, q = {q} and capacity {cap}, even a free allowance gives {ceiling:.6%}."
    )

    extra = 2
    rule = Rule.sign_test(n, PANEL_SIZE, alpha)
    power, witness, coverage, last = timely_power(
        n, gain, rule, profiles(rule, extra=extra), deadline
    )
    print(
        f"\nMargin 0 · {rule.size} labels · extra {extra} · approve by round {deadline}"
        f"\nMinimum {power:.6%} at {witness}. Coverage on approving panels >= {coverage:.6%}."
        f"\nCounted gains {gain} through {last}. The coverage bound excludes higher gains."
    )


if __name__ == "__main__":
    report()
