"""Coverage-preserving replacements and finite-population paired certificates.

Freeze the replacement and matching before drawing whole pairs uniformly
without replacement from the fixed deployment batch.
"""

from collections.abc import Sequence, Sized
from dataclasses import dataclass
from functools import cache
from itertools import pairwise

import numpy as np
from scipy.special import xlogy
from scipy.stats import binom, hypergeom

from knowwhen.protocol import (
    ALPHA,
    CAPS,
    CERTIFICATES,
    COVERAGES,
    PAIR_LOOKS,
    REPAIR_BASELINES,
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

    def capped(self, limit):
        """Keep the highest-scored removals and lowest-scored entrants."""
        if not isinstance(limit, (int, np.integer)) or limit < 0:
            raise ValueError("Replacement limit must be a nonnegative integer.")
        start = max(0, len(self.outgoing) - int(limit))
        return Replacement(self.baseline, self.outgoing[start:], self.incoming[:limit])


def _score_order(scores, tie_order):
    """Rank each score row using the same label-independent tie keys."""
    ties = np.asarray(tie_order)
    if (
        ties.shape != (scores.shape[-1],)
        or not np.issubdtype(ties.dtype, np.integer)
        or len(np.unique(ties)) != len(ties)
        or not np.isfinite(scores).all()
    ):
        raise ValueError("Expected finite scores and aligned, unique integer tie keys.")
    return np.lexsort((np.broadcast_to(ties, scores.shape), scores))


def _accept_order(order, count):
    if not isinstance(count, (int, np.integer)) or not 0 <= count <= len(order):
        raise ValueError("Accepted count must be an integer within the batch.")
    accepted = np.zeros(len(order), dtype=bool)
    accepted[order[:count]] = True
    return accepted


def accept_count(scores, *, count, tie_order):
    """Accept exactly count items, resolving ties by a label-independent order."""
    scores = np.asarray(scores, dtype=float)
    if scores.ndim != 1:
        raise ValueError("Expected a score vector.")
    return _accept_order(_score_order(scores, tie_order), count)


def replacement(baseline_scores, proposal_scores, *, count, tie_order, limit=None):
    """Construct a bounded replacement and pair by ascending proposal score.

    If capped, keep the lowest-scored entrants and remove the highest-scored
    outgoing items. Sorting the two sides in the same direction can affect
    sampling variance while preserving the proposed acceptance set.
    """
    baseline = accept_count(baseline_scores, count=count, tie_order=tie_order)
    scores = np.asarray(proposal_scores, dtype=float)
    if scores.shape != baseline.shape:
        raise ValueError("Expected aligned baseline and proposal scores.")
    full = _ordered_replacement(baseline, _score_order(scores, tie_order), count)
    return full if limit is None else full.capped(limit)


def _ordered_replacement(baseline, order, count):
    accepted, rejected = order[:count], order[count:]
    return Replacement(
        baseline, rejected[baseline[rejected]], accepted[~baseline[accepted]]
    )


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


CONDITIONAL_TAILS = {"conditional": conditional_pvalue, "binomial": binomial_pvalue}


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


def _binary_errors(values, *, shape=None):
    errors = np.asarray(values)
    if errors.ndim != 1 or (shape is not None and errors.shape != shape):
        raise ValueError("Expected an aligned vector of binary errors.")
    if errors.dtype != bool and not ((errors == 0) | (errors == 1)).all():
        raise ValueError("Expected binary errors.")
    return errors.astype(bool, copy=False)


def _pair_counts(outgoing, incoming):
    """Count positive pairs, negative pairs, and pairs with two errors."""
    return (
        int(np.count_nonzero(outgoing & ~incoming)),
        int(np.count_nonzero(incoming & ~outgoing)),
        int(np.count_nonzero(outgoing & incoming)),
    )


def certify_pairs(outgoing_errors, incoming_errors, *, population, alpha):
    """Compare three certificates on the same uniformly sampled replacement pairs.

    All labels passed here must have been acquired through the predeclared
    uniform pair sample. The separate-total comparator splits alpha across its
    two one-sided endpoints. The range comparator applies Hoeffding--Serfling to paired
    differences in [-1, 1]. A complete census needs no statistical bound.
    """
    outgoing = _binary_errors(outgoing_errors)
    incoming = _binary_errors(incoming_errors, shape=outgoing.shape)
    return certify_counts(
        len(outgoing),
        *_pair_counts(outgoing, incoming),
        population=population,
        alpha=alpha,
    )


def certify_counts(sampled, positive, negative, both_wrong, *, population, alpha):
    """Evaluate the three frozen certificates from the purchased prefix counts."""
    if (
        not isinstance(both_wrong, (int, np.integer))
        or not 0 <= both_wrong <= sampled - positive - negative
        or not 0 < alpha < 1
    ):
        raise ValueError("Expected feasible joint error counts and alpha in (0, 1).")
    paired = paired_pvalue(positive, negative, sampled=sampled, population=population)
    if sampled == population:
        separate, serfling = positive > negative, paired
    elif positive <= negative:
        separate, serfling = False, 1.0
    else:
        outgoing_lower, _ = population_bounds(
            positive + both_wrong, sampled=sampled, population=population, alpha=alpha
        )
        _, incoming_upper = population_bounds(
            negative + both_wrong, sampled=sampled, population=population, alpha=alpha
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


def choose_replacements(validation_scores, validation_errors, *, tie_order):
    """Rank each Validation proposal once and choose a policy for each coverage."""
    scores = np.asarray(validation_scores, dtype=float)
    if scores.ndim != 2 or scores.shape[0] != len(proposal_specs()):
        raise ValueError("Expected one Validation score row per proposal.")
    errors = _binary_errors(validation_errors, shape=(scores.shape[1],))
    orders = _score_order(scores, tie_order)
    choices = {
        str(coverage): _choose_at_count(
            orders, errors, max(1, int(len(errors) * coverage))
        )
        for coverage in COVERAGES
    }
    selected = sorted(
        {choice[key] for choice in choices.values() for key in ("baseline", "proposal")}
    )
    return choices, selected


def _choose_at_count(orders, errors, count):
    mistakes = np.count_nonzero(errors[orders[: len(REPAIR_BASELINES), :count]], axis=1)
    baseline = int(np.argmin(mistakes))
    baseline_errors = int(mistakes[baseline])
    mask = _accept_order(orders[baseline], count)
    chosen = {
        "baseline": baseline,
        "proposal": baseline,
        "cap": 0.0,
        "validation_errors": baseline_errors,
        "validation_replacements": 0,
        "validation_accepted": count,
    }
    best = (baseline_errors, 0)
    for index, order in enumerate(orders):
        full = _ordered_replacement(mask, order, count)
        for cap in CAPS:
            change = full.capped(int(cap * len(errors)))
            removed = int(np.count_nonzero(errors[change.outgoing]))
            added = int(np.count_nonzero(errors[change.incoming]))
            quality = (baseline_errors - removed + added, len(change.outgoing))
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


def _validate_endpoints(change, batch_shape):
    baseline = change.baseline
    if baseline.ndim != 1 or baseline.dtype != bool or baseline.shape != batch_shape:
        raise ValueError(
            "Expected a boolean acceptance mask aligned with batch errors."
        )
    outgoing, incoming = change.outgoing, change.incoming
    if outgoing.shape != incoming.shape:
        raise ValueError("Each outgoing item needs one incoming item.")
    for indices, accepted in ((outgoing, True), (incoming, False)):
        if (
            indices.ndim != 1
            or not np.issubdtype(indices.dtype, np.integer)
            or np.any(indices < 0)
            or np.any(indices >= len(baseline))
            or len(np.unique(indices)) != len(indices)
            or not (baseline[indices] == accepted).all()
        ):
            raise ValueError(
                "Pair endpoints must be distinct and on the correct baseline sides."
            )


def audit_replacement(change, batch_errors, orders, random_matches):
    """Simulate label acquisition; each decision sees only its sampled pair prefix.

    Supply a sequence or a one-dimensional source with shape and integer-array
    indexing. Each matching reads both endpoints of newly sampled pairs once
    per repetition and shares the observed prefix across its certificates.
    Error is allocated across both coverage settings and all possible looks.
    Each certificate/matching variant is a separate deployment algorithm.
    """
    batch_shape = getattr(batch_errors, "shape", None)
    sequence = batch_shape is None or isinstance(batch_errors, Sequence)
    if batch_shape is None and isinstance(batch_errors, Sized):
        batch_shape = (len(batch_errors),)
    _validate_endpoints(change, batch_shape)

    def read_errors(indices):
        values = (
            [batch_errors[int(i)] for i in indices]
            if sequence
            else batch_errors[indices]
        )
        return _binary_errors(values, shape=indices.shape)

    size = len(change.outgoing)
    orders, random_matches = np.asarray(orders), np.asarray(random_matches)
    expected = np.arange(size)
    if (
        orders.ndim != 2
        or orders.shape != random_matches.shape
        or orders.shape[1] != size
        or not len(orders)
        or any(
            not np.issubdtype(rows.dtype, np.integer)
            or not (np.sort(rows, axis=1) == expected).all()
            for rows in (orders, random_matches)
        )
    ):
        raise ValueError("Each audit order and matching must permute every pair.")
    looks = sorted({min(size, count) for count in PAIR_LOOKS})
    alpha = ALPHA / (len(COVERAGES) * len(looks))
    intervals = tuple(pairwise((0, *looks)))
    certify = cache(certify_counts)
    records = []
    for repetition, (order, matching) in enumerate(
        zip(orders, random_matches, strict=True)
    ):
        for name, incoming in (
            ("matched", change.incoming),
            ("random", change.incoming[matching]),
        ):
            decisions = {}
            positive = negative = both_wrong = 0
            for start, count in intervals:
                if start < count:
                    queried = order[start:count]
                    gains, losses, shared = _pair_counts(
                        read_errors(change.outgoing[queried]),
                        read_errors(incoming[queried]),
                    )
                    positive += gains
                    negative += losses
                    both_wrong += shared
                certificate = certify(
                    count, positive, negative, both_wrong, population=size, alpha=alpha
                )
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
