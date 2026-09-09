"""Coverage-preserving replacements and finite-population paired certificates.

The target is a fixed deployment batch, not an unknown future population. A
replacement and its pairing must be frozen before any batch labels are queried.
Uniform sampling without replacement of pairs is an explicit caller boundary.
"""

from dataclasses import dataclass

import numpy as np
from scipy.special import xlogy
from scipy.stats import binom, hypergeom

from knowwhen.protocol import (
    ALPHA,
    CAPS,
    CERTIFICATES,
    COVERAGES,
    PAIR_LOOKS,
    proposal_specs,
)


@dataclass(frozen=True, slots=True)
class Replacement:
    """A baseline acceptance mask and disjoint outgoing/incoming sample pairs."""

    baseline: np.ndarray
    outgoing: np.ndarray
    incoming: np.ndarray

    @property
    def proposed(self):
        """Return the proposed mask without changing the baseline array."""
        accepted = self.baseline.copy()
        accepted[self.outgoing] = False
        accepted[self.incoming] = True
        return accepted


def accept_count(scores, *, count, tie_order):
    """Accept exactly count items, resolving ties by a label-independent order."""
    scores = np.asarray(scores, dtype=float)
    tie_order = np.asarray(tie_order)
    if (
        scores.ndim != 1
        or not np.isfinite(scores).all()
        or tie_order.shape != scores.shape
        or not np.issubdtype(tie_order.dtype, np.integer)
        or len(np.unique(tie_order)) != len(scores)
        or not isinstance(count, (int, np.integer))
        or not 0 <= count <= len(scores)
    ):
        raise ValueError("Expected finite scores, unique integer tie keys, and count.")
    accepted = np.zeros(len(scores), dtype=bool)
    accepted[np.lexsort((tie_order, scores))[:count]] = True
    return accepted


def replacement(baseline_scores, proposal_scores, *, count, tie_order, limit=None):
    """Construct a bounded replacement and pair by ascending proposal score.

    If capped, keep the lowest-scored entrants and remove the highest-scored
    outgoing items. Pairing then sorts each side in the same direction; it
    changes sampling variance but never changes the proposed acceptance set.
    """
    baseline = accept_count(baseline_scores, count=count, tie_order=tie_order)
    proposed = accept_count(proposal_scores, count=count, tie_order=tie_order)
    if baseline.shape != proposed.shape:
        raise ValueError("Baseline and proposal scores must have the same shape.")
    scores, ties = np.asarray(proposal_scores), np.asarray(tie_order)
    outgoing = np.flatnonzero(baseline & ~proposed)
    incoming = np.flatnonzero(~baseline & proposed)
    outgoing = outgoing[np.lexsort((ties[outgoing], scores[outgoing]))]
    incoming = incoming[np.lexsort((ties[incoming], scores[incoming]))]
    if limit is not None:
        if not isinstance(limit, (int, np.integer)) or limit < 0:
            raise ValueError("Replacement limit must be a nonnegative integer.")
        size = min(limit, len(outgoing))
        outgoing = outgoing[len(outgoing) - size :]
        incoming = incoming[:size]
    return Replacement(baseline, outgoing, incoming)


def paired_pvalue(positive, negative, *, sampled, population):
    """Test that a finite population's total paired error reduction is nonpositive.

    A positive pair has an outgoing error and an incoming correct prediction;
    a negative pair has the reverse. Other sampled pairs have difference zero.
    Among h observed nonzero pairs, the positive count is hypergeometric given
    the unknown population nonzero count t. Under the null, at most floor(t/2)
    are positive. Maximize its upper tail over every feasible t, accounting for
    the sampled zeros. The resulting p-value is finite-sample valid conditional
    on h, for each fixed sample size. Repeated looks require error allocation.
    """
    counts = (positive, negative, sampled, population)
    if (
        any(not isinstance(value, (int, np.integer)) for value in counts)
        or min(counts) < 0
        or positive + negative > sampled
        or sampled > population
    ):
        raise ValueError("Expected feasible integer paired sample counts.")
    if positive <= negative:
        return 1.0
    nonzero = positive + negative
    upper = population - sampled + nonzero
    total = upper - upper % 2
    # Balanced even populations have increasing upper tails as their size grows;
    # adding one failure can only decrease the following odd population's tail.
    # If no feasible even total exists, the sole total is an odd census.
    return (
        float(hypergeom.sf(positive - 1, total, total // 2, nonzero))
        if total >= nonzero
        else 0.0
    )


def conditional_pvalue(positive, negative):
    """Return a classical conditional Chernoff bound, ignoring sampling fraction.

    Conditional on observed discordance, sampling without replacement has an
    exponential moment no larger than binomial sampling. Under a nonpositive
    population gain, its success probability is at most one half. This gives
    exp(-h * KL(a/h || 1/2)); it does not use the finite-population correction.
    """
    if (
        any(not isinstance(value, (int, np.integer)) for value in (positive, negative))
        or min(positive, negative) < 0
    ):
        raise ValueError("Expected nonnegative integer discordant counts.")
    if positive <= negative:
        return 1.0
    total = positive + negative
    exponent = xlogy(positive, 2 * positive / total) + xlogy(
        negative, 2 * negative / total
    )
    return float(np.exp(-exponent))


def binomial_pvalue(positive, negative):
    """Bound the conditional sign tail by its infinite-population limit.

    For a strict positive imbalance, symmetric hypergeometric upper tails grow
    with even population size to Binomial(h, 1/2). This bound removes the finite
    sampling correction without substituting an exponential tail inequality.
    """
    if (
        any(not isinstance(value, (int, np.integer)) for value in (positive, negative))
        or min(positive, negative) < 0
    ):
        raise ValueError("Expected nonnegative integer discordant counts.")
    return (
        float(binom.sf(positive - 1, positive + negative, 0.5))
        if positive > negative
        else 1.0
    )


def population_bounds(successes, *, sampled, population, alpha):
    """Invert hypergeometric tails for a finite binary population's total.

    Each endpoint has error probability at most alpha/2. This comparator uses
    separate error totals; paired_pvalue instead conditions on discordance.
    Empty observations give the full feasible interval and a census is exact.
    """
    counts = (successes, sampled, population)
    if (
        any(not isinstance(value, (int, np.integer)) for value in counts)
        or not 0 <= successes <= sampled <= population
        or not 0 < alpha < 1
    ):
        raise ValueError("Expected feasible binary counts and alpha in (0, 1).")
    if sampled == 0:
        return 0, population
    lower, upper = successes, population - sampled + successes
    left, right = lower, upper
    while left < right:
        middle = (left + right) // 2
        if hypergeom.sf(successes - 1, population, middle, sampled) > alpha / 2:
            right = middle
        else:
            left = middle + 1
    lower = left
    left, right = lower, upper
    while left < right:
        middle = (left + right + 1) // 2
        if hypergeom.cdf(successes, population, middle, sampled) > alpha / 2:
            left = middle
        else:
            right = middle - 1
    return lower, left


def certify_pairs(outgoing_errors, incoming_errors, *, population, alpha):
    """Compare three certificates on the same uniformly sampled replacement pairs.

    All labels passed here must have been acquired through the predeclared
    uniform pair sample. The separate-total comparator splits alpha across its
    two one-sided endpoints. The range comparator applies Hoeffding--Serfling to paired
    differences in [-1, 1]. A complete census needs no statistical bound.
    """
    outgoing = np.asarray(outgoing_errors)
    incoming = np.asarray(incoming_errors)
    if (
        outgoing.ndim != 1
        or outgoing.shape != incoming.shape
        or not np.isin(outgoing, [0, 1]).all()
        or not np.isin(incoming, [0, 1]).all()
        or not isinstance(population, (int, np.integer))
        or not len(outgoing) <= population
        or not 0 < alpha < 1
    ):
        raise ValueError("Expected aligned binary observations and a valid audit size.")
    sampled = len(outgoing)
    positive = int(np.sum((outgoing == 1) & (incoming == 0)))
    negative = int(np.sum((outgoing == 0) & (incoming == 1)))
    paired = paired_pvalue(positive, negative, sampled=sampled, population=population)
    if sampled == population:
        separate, serfling = positive > negative, paired
    elif sampled == 0 or positive <= negative:
        separate, serfling = False, 1.0
    else:
        outgoing_lower, _ = population_bounds(
            int(outgoing.sum()), sampled=sampled, population=population, alpha=alpha
        )
        _, incoming_upper = population_bounds(
            int(incoming.sum()), sampled=sampled, population=population, alpha=alpha
        )
        separate = outgoing_lower > incoming_upper
        correction = 1 - (sampled - 1) / population
        serfling = float(
            np.exp(-((positive - negative) ** 2) / (2 * sampled * correction))
        )
    return {
        "sampled_pairs": sampled,
        "positive": positive,
        "negative": negative,
        "paired_pvalue": paired,
        "serfling_pvalue": serfling,
        "paired": paired <= alpha,
        "separate": bool(separate),
        "serfling": serfling <= alpha,
    }


def choose_replacement(validation_scores, validation_errors, *, coverage, tie_order):
    """Select a baseline, challenger, and cap using only Validation observations."""
    scores, errors = np.asarray(validation_scores), np.asarray(validation_errors)
    if (
        scores.ndim != 2
        or scores.shape[0] != len(proposal_specs())
        or errors.shape != (scores.shape[1],)
        or not np.isin(errors, [0, 1]).all()
        or not 0 < coverage <= 1
    ):
        raise ValueError("Expected all proposal scores and aligned Validation errors.")
    count = max(1, int(len(errors) * coverage))
    base_errors = [
        int(errors[accept_count(score, count=count, tie_order=tie_order)].sum())
        for score in scores[:5]
    ]
    baseline = int(np.argmin(base_errors))
    chosen = {
        "baseline": baseline,
        "proposal": baseline,
        "cap": 0.0,
        "validation_errors": base_errors[baseline],
        "validation_replacements": 0,
        "validation_accepted": count,
    }
    best = (base_errors[baseline], 0)
    for index, score in enumerate(scores):
        full = replacement(scores[baseline], score, count=count, tie_order=tie_order)
        for cap in CAPS:
            size = min(int(cap * len(errors)), len(full.outgoing))
            change = Replacement(
                full.baseline,
                full.outgoing[len(full.outgoing) - size :],
                full.incoming[:size],
            )
            quality = (int(errors[change.proposed].sum()), len(change.outgoing))
            if quality < best:
                best = quality
                chosen |= {
                    "proposal": index,
                    "cap": cap,
                    "validation_errors": quality[0],
                    "validation_replacements": quality[1],
                }
    return chosen


def audit_orders(size, *, repetitions, seed):
    """Draw reproducible pair samples and independent random-matching controls."""
    rng = np.random.default_rng(seed)
    return (
        np.asarray([rng.permutation(size) for _ in range(repetitions)]),
        np.asarray([rng.permutation(size) for _ in range(repetitions)]),
    )


def audit_replacement(change, batch_errors, orders, random_matches):
    """Simulate label acquisition; each decision sees only its sampled pair prefix.

    The caller supplies the hidden population for evaluation. This routine
    indexes labels only at the two queried pair endpoints before certification.
    Error is allocated across both coverage settings and all possible looks.
    Each certificate/matching variant is a separate deployment algorithm.
    """
    size = len(change.outgoing)
    looks = sorted({min(size, count) for count in PAIR_LOOKS})
    alpha = ALPHA / (len(COVERAGES) * len(looks))
    records, cache = [], {}
    for repetition, (order, matching) in enumerate(
        zip(orders, random_matches, strict=True)
    ):
        for name, incoming in (
            ("matched", change.incoming),
            ("random", change.incoming[matching]),
        ):
            decisions = {}
            for count in looks:
                queried = order[:count]
                outgoing_e = batch_errors[change.outgoing[queried]]
                incoming_e = batch_errors[incoming[queried]]
                key = (
                    count,
                    int(outgoing_e.sum()),
                    int(incoming_e.sum()),
                    int(np.sum((outgoing_e == 1) & (incoming_e == 0))),
                )
                if key not in cache:
                    cache[key] = certify_pairs(
                        outgoing_e, incoming_e, population=size, alpha=alpha
                    )
                certificate = cache[key]
                for method in CERTIFICATES:
                    if method not in decisions and certificate[method]:
                        decisions[method] = {"approved": True, "pairs": count}
                if len(decisions) == len(CERTIFICATES):
                    break
            for method in CERTIFICATES:
                decisions.setdefault(method, {"approved": False, "pairs": looks[-1]})
            records.append(
                {"repetition": repetition, "matching": name, "decisions": decisions}
            )
    return {"alpha_per_look": alpha, "looks": looks, "records": records}
