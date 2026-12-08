"""Reconstruct decisions from trusted design inputs and the released labels.

The joint reference enumerates compatible histograms in both strata. Its
worst-case cost per look is O((s + 1)^2 (r + 1)^2) exact comparisons. It is
intended for small audit verification and does not drive sampling.
"""

from collections.abc import Mapping
from fractions import Fraction
from math import comb

from knowwhen.audit import Event, PrefixResult, Result
from knowwhen.diff import Diff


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


def _scheduled(pairs, r, c, threshold):
    # Sum the upper tail for every compatible population under D_P <= -c.
    plus = pairs.count(1)
    h = plus + pairs.count(-1)
    for t in range(h, h + r - len(pairs) + 1):
        k = min(t, (t - c) // 2)
        if k < 0:
            continue
        numerator = sum(
            comb(k, j) * comb(t - k, h - j)
            for j in range(max(plus, h - (t - k)), min(k, h) + 1)
        )
        if Fraction(numerator, comb(t, h)) > threshold:
            return False
    return True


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


def verify(
    diff: Diff,
    result: Result,
    *,
    truth: Mapping[int, int],
    budget: int,
    seed: int,
    alpha: Fraction,
    method: str = "joint",
) -> None:
    """Check a complete transcript against its design and source labels."""
    if (
        type(budget) is not int
        or budget < 0
        or type(seed) is not int
        or seed < 0
        or not isinstance(alpha, Fraction)
        or not 0 < alpha < 1
        or method not in {"joint", "scheduled"}
    ):
        raise ValueError("Invalid audit design.")
    s, r = len(diff.singles), len(diff.pairs)
    census = budget >= s + 2 * r
    if method == "scheduled" and s > budget:
        raise ValueError("Scheduled test requires a census of the singletons.")
    if type(result.events) is not tuple or type(result.approved) is not bool:
        raise ValueError("Invalid transcript fields.")
    order = {"S": list(range(s)), "P": list(range(r))}
    if not census:
        rank = seed
        for permutation in order.values():
            for stop in range(len(permutation), 1, -1):
                rank, i = divmod(rank, stop)
                permutation[i], permutation[stop - 1] = (
                    permutation[stop - 1],
                    permutation[i],
                )
    cap = min(r, max(0, (budget - s) // 2))
    looks = {cap} if cap else set()
    look = 8
    while look < cap:
        looks.add(look)
        look *= 2
    scores: dict[str, list[int]] = {"S": [], "P": []}
    spent = steps = 0
    approved = False
    reason = "census" if census else "budget"

    def priority(layer):
        zs = [-1, 1, *scores[layer]]
        mean = Fraction(sum(zs), len(zs))
        variance = sum((x - mean) ** 2 for x in zs) / len(zs)
        cost = 1 if layer == "S" else 2
        return len(order[layer]) ** 2 * variance / (cost * (len(zs) - 1) * len(zs))

    while True:
        candidates = [
            layer
            for layer, cost in (("S", 1), ("P", 2))
            if len(scores[layer]) < len(order[layer]) and spent + cost <= budget
        ]
        if not candidates:
            break
        if method == "joint" and not census:
            layer = max(candidates, key=priority)
        else:
            layer = candidates[0]
        index = order[layer][len(scores[layer])]
        if steps >= len(result.events):
            raise ValueError("Missing purchase.")
        gain, cost = _verified_gain(diff, result.events[steps], layer, index, truth)
        scores[layer].append(gain)
        spent += cost
        steps += 1
        if census:
            continue
        if method == "scheduled" and layer == "S" and len(scores["S"]) == s:
            c = sum(scores["S"])
            if c - r > 0 or c + r <= 0:
                approved, reason = c - r > 0, "determined"
                break
        if method == "joint":
            approved = _joint(s, r, scores["S"], scores["P"], alpha, diff.binary)
        elif layer == "P" and len(scores["P"]) in looks:
            approved = _scheduled(scores["P"], r, sum(scores["S"]), alpha / len(looks))
        if approved:
            reason = "certified"
            break
    if census:
        approved = sum(scores["S"]) + sum(scores["P"]) > 0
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
