"""Select an equal-count policy and audit its frozen exchanges using purchased pairs."""

import numpy as np
from scipy.spatial.distance import cdist

from knowwhen.budget_protocol import (
    AUDIT_DIVISOR,
    CANDIDATES,
    COVERAGE,
    HISTORY_NEIGHBORS,
    allocation,
)
from knowwhen.protocol import ALPHA, PAIR_LOOKS
from knowwhen.repair import accept_count, paired_pvalue, replacement


def _scores(candidate, base, local):
    method = candidate["method"]
    if method == "maximum_probability":
        return base
    if method == "local_error":
        return local
    if method == "blend":
        weight = candidate["weight"]
        return (1 - weight) * (1 + base) + weight * local
    raise ValueError(f"Unknown budget candidate: {method}.")


def _local_errors(inputs, partition, k):
    # Column order is the purchased history order and resolves exact distance ties.
    distances = cdist(
        inputs[f"{partition}_geometry"], inputs["history_geometry"], "sqeuclidean"
    )
    if not 1 <= k <= distances.shape[1]:
        raise ValueError("Neighbor count exceeds the purchased history.")
    neighbors = np.argsort(distances, axis=1, kind="stable")[:, :k]
    return inputs["history_errors"][neighbors].mean(axis=1)


def deployment_scores(inputs, candidate):
    """Score the selected policy in deployment order, without batch outcomes."""
    base = -inputs["deployment_probabilities"].max(axis=1)
    if candidate["method"] == "maximum_probability":
        return base
    return _scores(candidate, base, _local_errors(inputs, "deployment", candidate["k"]))


def select(inputs):
    """Minimize accepted validation errors, resolving ties by frozen candidate order."""
    base = -inputs["validation_probabilities"].max(axis=1)
    local = _local_errors(inputs, "validation", HISTORY_NEIGHBORS)
    count = max(1, int(COVERAGE * len(base)))
    errors = inputs["validation_errors"]
    counts = []
    for candidate in CANDIDATES:
        mask = accept_count(
            _scores(candidate, base, local),
            count=count,
            tie_order=inputs["validation_tie_keys"],
        )
        counts.append(int(errors[mask].sum()))

    chosen = CANDIDATES[counts.index(min(counts))]
    ids = inputs["deployment_ids"]
    change = replacement(
        -inputs["deployment_probabilities"].max(axis=1),
        deployment_scores(inputs, chosen),
        count=max(1, int(COVERAGE * len(ids))),
        tie_order=inputs["deployment_tie_keys"],
    )
    return {
        "baseline_ids": ids[change.baseline].tolist(),
        "outgoing_ids": ids[change.outgoing].tolist(),
        "incoming_ids": ids[change.incoming].tolist(),
        "history_ids": inputs["history_ids"].tolist(),
        "validation_ids": inputs["validation_ids"].tolist(),
        "selected_candidate": chosen.copy(),
        "validation_errors": counts,
        "outgoing_predictions": inputs["deployment_predictions"][
            change.outgoing
        ].tolist(),
        "incoming_predictions": inputs["deployment_predictions"][
            change.incoming
        ].tolist(),
    }


def audit(plan, query_pair, config):
    """Query only up to the next affordable look, stopping at the first adoption."""
    size = len(plan["outgoing_ids"])
    predictions = list(
        zip(plan["outgoing_predictions"], plan["incoming_predictions"], strict=True)
    )
    limit = allocation(config)["audit"]
    looks = sorted({min(size, k) for k in PAIR_LOOKS}) if size else []
    order = np.random.default_rng(config["split_seed"] + 3).permutation(size)
    sampled = positive = negative = 0
    approved = False
    checks = []
    reason = "budget_exhausted" if size else "no_exchange"
    for look in looks:
        if 2 * look > limit:
            break
        for position in order[sampled:look]:
            outgoing, incoming = query_pair(int(position))
            pred_out, pred_in = predictions[position]
            gain = int(outgoing != pred_out) - int(incoming != pred_in)
            positive += gain == 1
            negative += gain == -1
        sampled = look
        alpha = ALPHA / (AUDIT_DIVISOR * len(looks))
        pvalue = paired_pvalue(positive, negative, sampled=sampled, population=size)
        approved = pvalue <= alpha
        checks.append(
            {
                "sampled_pairs": sampled,
                "positive": positive,
                "negative": negative,
                "alpha": alpha,
                "pvalue": pvalue,
                "approved": approved,
            }
        )
        if sampled == size:
            reason = "full_census"
            break
        if approved:
            reason = "early_pass"
            break
    return {
        "approved": approved,
        "audit_labels": 2 * sampled,
        "stop_reason": reason,
        "checks": checks,
    }
