"""Reconstruct decisions from trusted design inputs and the released labels.

Small joint audits enumerate compatible histograms. The fast mode verifies
the same threshold via independent constrained urn likelihoods. Both modes
reconstruct all allocations, source purchases and stops from the design.
"""

from collections.abc import Mapping
from fractions import Fraction
from math import comb, factorial

from knowwhen.audit import Event, PrefixResult, Result
from knowwhen.diff import Diff
from knowwhen.reference import reference_pass


def _null_histograms(size, observations, binary):
    """Enumerate all compatible complete sign histograms and sampling probabilities."""
    plus = observations.count(1)
    minus = observations.count(-1)
    zero = len(observations) - plus - minus
    missing = size - len(observations)
    denominator = comb(size, len(observations))
    for unseen_plus in range(missing + 1):
        remaining = missing - unseen_plus
        for unseen_minus in range(remaining + 1) if not binary else (remaining,):
            p = plus + unseen_plus
            n = minus + unseen_minus
            ways = comb(p, plus) * comb(n, minus) * comb(size - p - n, zero)
            yield p - n, Fraction(ways, denominator)


def _joint(s, r, singles, pairs, alpha, binary):
    # Under a uniform Dirichlet predictive distribution each *unordered* sample
    # histogram has the same probability. Check every compatible joint null.
    k = 2 if binary else 3
    mixture = Fraction(1, comb(len(singles) + k - 1, k - 1) * comb(len(pairs) + 2, 2))
    p_hist = tuple(_null_histograms(r, pairs, False))
    return all(
        ps * pp <= alpha * mixture
        for ds, ps in _null_histograms(s, singles, binary)
        for dp, pp in p_hist
        if ds + dp <= 0
    )


def _null_tails(z, size, bound):
    # Independent reference: enumerate all feasible discordant totals and sum
    # exact masses. Start at the largest total to find common witnesses early.
    a = z.count(1)
    h = a + z.count(-1)
    for total in range(h + size - len(z), h - 1, -1):
        k = min(total, (total + bound) // 2)
        if k < 0:
            continue
        lower = max(a, h - total + k)
        upper = min(k, h)
        if lower > upper:
            yield Fraction(0)
            continue
        if a <= max(0, h - total + k):
            yield Fraction(1)
            continue
        mass = comb(k, lower) * comb(total - k, h - lower)
        ways = mass
        for j in range(lower, upper):
            mass = mass * (k - j) * (h - j) // ((j + 1) * (total - k - h + j + 1))
            ways += mass
        yield Fraction(ways, comb(total, h))


def _scheduled(pairs, r, c, threshold):
    return all(p <= threshold for p in _null_tails(pairs, r, -c))


def _verified_gain(diff, event, layer, index, truth):
    if (
        not isinstance(event, Event)
        or event.stratum != layer
        or type(event.index) is not int
        or event.index != index
    ):
        raise ValueError("Event differs from frozen order.")
    unit = (diff.singles if layer == "S" else diff.pairs)[index]
    ids = (unit.old_id,) if layer == "S" else (unit.old_id, unit.new_id)
    if (
        type(event.labels) is not tuple
        or len(event.labels) != len(ids)
        or any(type(x) is not int or x < 0 for x in event.labels)
        or (diff.binary and any(x > 1 for x in event.labels))
        or any(key not in truth or type(truth[key]) is not int for key in ids)
        or event.labels != tuple(truth[key] for key in ids)
    ):
        raise ValueError("Purchase differs from design or source labels.")
    gain = (event.labels[0] != unit.old_prediction) - (
        event.labels[-1] != unit.new_prediction
    )
    return gain, len(ids)


def _allocate(policy, sizes, histories, available):
    if policy == "single" or len(available) == 1:
        return available[0]
    n = [len(v) for v in histories]
    if policy == "proportional":
        return min(available, key=lambda h: Fraction(n[h] + 1, sizes[h]))
    weights = []
    for h, z in enumerate(histories):
        sample = [-1, 1, *z]
        mean = Fraction(sum(sample), len(sample))
        variance = sum((v - mean) ** 2 for v in sample) / len(sample)
        weights.append(sizes[h] ** 2 * variance / ((h + 1) * (n[h] + 1) * (n[h] + 2)))
    if policy == "information":
        laws = [[1, 1, -1, *z] for z in histories]
        mu = [Fraction(sum(law), len(law)) for law in laws]
        var = [
            sum((x - p) ** 2 for x in law) / len(law)
            for p, law in zip(mu, laws, strict=True)
        ]
        rest = [total - taken for total, taken in zip(sizes, n, strict=True)]
        target = sum(map(sum, histories)) + sum(
            a * b for a, b in zip(mu, rest, strict=True)
        )
        if target > 0:
            # Solve the two-dimensional clipped projection directly, including
            # the amount this coordinate must absorb if the other saturates.
            coeff = [rest[h] * var[h] / (n[h] + 1) for h in range(2)]
            common = target / sum(rest[h] * coeff[h] for h in range(2))
            for h in available:
                j = 1 - h
                gap = min(
                    1 + mu[h],
                    max(common * coeff[h], (target - rest[j] * (1 + mu[j])) / rest[h]),
                )
                square = var[h] + gap**2
                stake = min(Fraction(1, 4), gap / (2 * square))
                weights[h] = stake * (gap - stake * square) / (h + 1)
    return max(available, key=weights.__getitem__)


def _fixed_reference(s, r, singles, pairs, alpha):
    if len(singles) == s:
        return _scheduled(pairs, r, sum(singles), alpha)
    if len(pairs) == r:
        return _scheduled(singles, s, sum(pairs), alpha)
    t = alpha / 4

    def weakest(size, z, moderate):
        # Invert each p-value independently. A compatible nonrejection
        # rectangle exists iff the two smallest acceptable gains sum to <= 0.
        def accepts(d):
            for p in _null_tails(z, size, d):
                if p > t and (not moderate or (p - t) ** 2 > alpha - 2 * t + t * t):
                    return True
            return False

        low, high = -size, size + 1
        while low < high:
            mid = (low + high) // 2
            if accepts(mid):
                high = mid
            else:
                low = mid + 1
        return low

    for first, second in ((True, False), (False, True)):
        ds = weakest(s, singles, first)
        dp = weakest(r, pairs, second)
        if ds <= s and dp <= r and ds + dp <= 0:
            return False
    return True


def verify(
    diff: Diff,
    result: Result,
    *,
    truth: Mapping[int, int],
    budget: int,
    seed: int,
    alpha: Fraction,
    method: str = "joint",
    allocation: str = "variance",
    fast: bool = False,
) -> None:
    """Rebuild all acquisitions and decisions; optionally use scalable null searches."""
    s, r = sizes = (len(diff.singles), len(diff.pairs))
    sequential = method in {"joint", "directional"}
    if (
        type(budget) is not int
        or budget < 0
        or type(seed) is not int
        or not 0 <= seed < factorial(s + r)
        or not isinstance(alpha, Fraction)
        or not 0 < alpha < 1
        or method
        not in {
            "joint",
            "directional",
            "scheduled",
            "terminal",
            "pooled",
            "doubling",
            "fixed",
        }
        or allocation
        not in {"single", "proportional", "variance", "information", "pooled"}
        or (not sequential and allocation != "variance")
        or type(result.events) is not tuple
        or type(result.approved) is not bool
    ):
        raise ValueError("Invalid design or transcript fields.")
    census = budget >= s + 2 * r
    order = [list(range(s)), list(range(r))]
    rank = seed
    if not census:
        for permutation in order:
            for stop in range(len(permutation), 1, -1):
                rank, i = divmod(rank, stop)
                permutation[i], permutation[stop - 1] = (
                    permutation[stop - 1],
                    permutation[i],
                )
    pooled = (
        method == "pooled"
        or (sequential and allocation == "pooled")
        or (method in {"scheduled", "doubling", "terminal"} and budget < s)
    )
    strata = []
    if pooled and not census:
        left = s
        for remaining in range(s + r - 1, -1, -1):
            branch = comb(remaining, left - 1) if left else 0
            if rank < branch:
                strata.append(0)
                left -= 1
            else:
                strata.append(1)
                rank -= branch

    histories: tuple[list[int], list[int]] = ([], [])
    spent = steps = 0
    approved = False
    reason = "census" if census else "budget"

    def consume(h):
        nonlocal spent, steps
        if steps >= len(result.events):
            raise ValueError("Missing purchase.")
        index = order[h][len(histories[h])]
        g, price = _verified_gain(
            diff, result.events[steps], ("S", "P")[h], index, truth
        )
        spent += price
        if spent > budget:
            raise ValueError("Overspent budget.")
        histories[h].append(g)
        steps += 1

    if census:
        for h in range(2):
            for _ in order[h]:
                consume(h)
        approved = sum(map(sum, histories)) > 0
    elif sequential or method == "fixed":
        while possible := [
            h
            for h in range(2)
            if len(histories[h]) < sizes[h] and spent + h + 1 <= budget
        ]:
            if pooled:
                if budget - spent < 2:
                    break
                h = strata[steps]
            else:
                policy = allocation if sequential else "proportional"
                h = _allocate(policy, sizes, histories, possible)
            consume(h)
            if sequential:
                if method == "joint" and not fast:
                    approved = _joint(s, r, *histories, alpha, diff.binary)
                else:
                    approved = reference_pass(
                        s,
                        r,
                        *histories,
                        alpha,
                        binary=diff.binary,
                        directional=method == "directional",
                        exhaustive=not fast,
                    )
                if approved:
                    break
        if method == "fixed":
            approved = _fixed_reference(s, r, *histories, alpha)
    else:
        if not pooled:
            for _ in order[0]:
                consume(0)
            c = sum(histories[0])
            if c - r > 0 or c + r <= 0:
                approved, reason = c - r > 0, "determined"
        if reason == "budget":
            limit = budget if pooled else min(r, (budget - s) // 2)
            look = 16 if pooled else 8
            looks = set()
            if method == "doubling" or (not pooled and method == "scheduled"):
                while look <= limit:
                    looks.add(look)
                    look *= 2
            if limit and method != "doubling":
                looks.add(limit)
            for k in sorted(looks):
                if pooled:
                    while k - spent >= 2:
                        consume(strata[steps])
                    approved = _scheduled(
                        histories[0] + histories[1], s + r, 0, alpha / len(looks)
                    )
                else:
                    while len(histories[1]) < k:
                        consume(1)
                    approved = _scheduled(
                        histories[1], r, sum(histories[0]), alpha / len(looks)
                    )
                if approved:
                    break
    if approved and reason == "budget":
        reason = "certified"
    if steps != len(result.events) or (result.approved, result.reason) != (
        approved,
        reason,
    ):
        raise ValueError("Stopping decision or transcript length differs from replay.")


def verify_prefix(
    diff: Diff,
    result: PrefixResult,
    *,
    truth: Mapping[int, int],
    budget: int,
    order: tuple[tuple[str, int], ...],
    best: bool = False,
) -> None:
    """Check the frozen prefix schedule, actual purchases and selected hybrid."""
    sizes = {"S": len(diff.singles), "P": len(diff.pairs)}
    if (
        type(budget) is not int
        or budget < 0
        or type(order) is not tuple
        or any(
            h not in sizes or type(i) is not int or not 0 <= i < sizes[h]
            for h, i in order
        )
        or len(set(order)) != len(order)
        or type(best) is not bool
        or result.selected_after_observation is not best
        or type(result.events) is not tuple
        or type(result.length) is not int
        or type(result.gain) is not int
    ):
        raise ValueError("Invalid prefix design or transcript.")
    sums = [0]
    spent = 0
    for step, (h, index) in enumerate(order):
        if spent + (1 if h == "S" else 2) > budget:
            if not best:
                raise ValueError("Unaffordable fixed prefix.")
            break
        if step >= len(result.events):
            raise ValueError("Missing prefix purchase.")
        gain, cost = _verified_gain(diff, result.events[step], h, index, truth)
        spent += cost
        sums.append(sums[-1] + gain)
    if best:
        length = sums.index(max(sums))
    else:
        length = len(sums) - 1 if sums[-1] > 0 else 0
    if (len(result.events), result.length, result.gain) != (
        len(sums) - 1,
        length,
        sums[length],
    ):
        raise ValueError("Prefix purchases or choice differ from census.")


def verify_certified_prefixes(
    diff: Diff,
    result: Result,
    order: tuple[tuple[str, int], ...],
    lengths: tuple[int, ...],
    reported: tuple[int, ...],
    *,
    alpha: Fraction,
) -> None:
    """Verify eligibility after verify() accepts the source audit and its purchases.

    The declared order, lengths and family level are trusted protocol inputs.
    They must be fixed before drawing the audit rank.
    """
    if type(reported) is not tuple or any(type(k) is not int for k in reported):
        raise ValueError("Invalid certified length list.")
    observed = {}
    for event in result.events:
        h, i = event.stratum, event.index
        unit = (diff.singles if h == "S" else diff.pairs)[i]
        observed[h, i] = (event.labels[0] != unit.old_prediction) - (
            event.labels[-1] != unit.new_prediction
        )
    expected = []
    singles, pairs = [], []
    s = 0
    for k, key in enumerate(order, 1):
        h, _ = key
        s += h == "S"
        if key in observed:
            (singles if h == "S" else pairs).append(observed[key])
        if k in lengths:
            if len(singles) + len(pairs) == k:
                passes = sum(singles) + sum(pairs) > 0
            else:
                passes = _joint(
                    s, k - s, singles, pairs, alpha / len(lengths), diff.binary
                )
            if passes:
                expected.append(k)
    if tuple(expected) != reported:
        raise ValueError("Certified prefixes differ from independent replay.")


def verify_design(
    diff: Diff, old: Mapping[int, int], new: Mapping[int, int], *, binary: bool = False
) -> None:
    """Compare archived difference units to both ordered accepted-prediction maps."""
    if not old or len(old) != len(new) or diff.binary is not binary:
        raise ValueError("Frozen coverage or class domain differs.")
    for policy in (old, new):
        if any(
            type(i) is not int
            or i < 0
            or type(y) is not int
            or y < 0
            or (binary and y > 1)
            for i, y in policy.items()
        ):
            raise ValueError("Invalid source policy.")
    shared = [i for i in old if i in new and old[i] != new[i]]
    removed = [i for i in old if i not in new]
    added = [i for i in new if i not in old]
    for units, ids in (
        (diff.singles, list(zip(shared, shared, strict=True))),
        (diff.pairs, list(zip(removed, added, strict=True))),
    ):
        if len(units) != len(ids) or any(
            (u.old_id, u.new_id, u.old_prediction, u.new_prediction)
            != (i, j, old[i], new[j])
            for u, (i, j) in zip(units, ids, strict=True)
        ):
            raise ValueError("Frozen difference disagrees with the source policies.")
