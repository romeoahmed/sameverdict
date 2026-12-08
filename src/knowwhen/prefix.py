"""Simultaneous certification of several frozen prefix policies."""

from fractions import Fraction

from knowwhen.audit import Result
from knowwhen.certificates import joint_pass
from knowwhen.diff import Diff


def certified_prefixes(
    diff: Diff,
    result: Result,
    order: tuple[tuple[str, int], ...],
    lengths: tuple[int, ...],
    *,
    alpha: Fraction,
) -> tuple[int, ...]:
    """Check predeclared prefixes on a genuine whole-policy audit transcript.

    Freeze the order, lengths and level before drawing the audit rank. For saved
    purchases, first replay against trusted design inputs. A transcript from an
    ordered prefix census has a different sampling design.
    """
    if (
        not isinstance(result, Result)
        or not isinstance(alpha, Fraction)
        or not 0 < alpha < 1
    ):
        raise ValueError("Expected a whole-policy transcript and an exact test level.")
    groups = {"S": diff.singles, "P": diff.pairs}
    if (
        len(set(order)) != len(order)
        or any(
            h not in groups or type(i) is not int or not 0 <= i < len(groups[h])
            for h, i in order
        )
        or not lengths
        or tuple(sorted(set(lengths))) != lengths
        or any(type(k) is not int or not 0 < k <= len(order) for k in lengths)
    ):
        raise ValueError("Invalid prefix family.")
    observed = {
        (e.stratum, e.index): groups[e.stratum][e.index].gain(e.labels)
        for e in result.events
    }
    certified = []
    for k in lengths:
        selected = order[:k]
        s = sum(h == "S" for h, _ in selected)
        singles = [
            observed[key] for key in selected if key[0] == "S" and key in observed
        ]
        pairs = [observed[key] for key in selected if key[0] == "P" and key in observed]
        if len(singles) + len(pairs) == k:
            passed = sum(singles) + sum(pairs) > 0
        else:
            passed = joint_pass(
                s, k - s, singles, pairs, alpha / len(lengths), binary=diff.binary
            )
        if passed:
            certified.append(k)
    return tuple(certified)
