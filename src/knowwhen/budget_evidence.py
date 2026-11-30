"""Reconstruct budgeted fixed-model outcomes after the decision is frozen."""

import math

import numpy as np
from scipy.stats import hypergeom

from knowwhen.budget_protocol import (
    AUDIT_DIVISOR,
    COVERAGE,
    acceptance_sets,
    allocation,
    sample_ids,
)
from knowwhen.protocol import ALPHA, PAIR_LOOKS


def _null_tail(positive, negative, sampled, population):
    """Independently enumerate feasible discordant population totals."""
    if positive <= negative:
        return 1.0
    discordant = positive + negative
    totals = np.arange(discordant, discordant + population - sampled + 1)
    return float(hypergeom.sf(positive - 1, totals, totals // 2, discordant).max())


def _replay(plan, decision, events, config, labels, predictions, limits):
    outgoing = plan["outgoing_ids"]
    incoming = plan["incoming_ids"]
    for side in ("outgoing", "incoming"):
        if plan[f"{side}_predictions"] != [
            predictions[item] for item in plan[f"{side}_ids"]
        ]:
            raise ValueError(
                "Frozen endpoint predictions disagree with the fitted model."
            )
    size = len(outgoing)
    order = np.random.default_rng(config["split_seed"] + 3).permutation(size).tolist()
    scheduled = sorted({min(k, size) for k in PAIR_LOOKS}) if size else []
    sampled = positive = negative = 0
    approved = False
    reason = "budget_exhausted" if size else "no_exchange"
    checks = decision["checks"]
    checked = 0
    for look in scheduled:
        if 2 * look > limits["audit"]:
            break
        alpha = ALPHA / (len(scheduled) * AUDIT_DIVISOR)
        for step in range(sampled, look):
            index = order[step]
            ids = [outgoing[index], incoming[index]]
            known = [labels[item] for item in ids]
            if (
                step >= len(events)
                or type(events[step]["pair_index"]) is not int
                or events[step]["pair_index"] != index
                or any(type(value) is not int for value in events[step]["labels"])
                or events[step]["labels"] != known
            ):
                raise ValueError("Query event differs from the frozen order or labels.")
            gain = (predictions[ids[0]] != known[0]) - (predictions[ids[1]] != known[1])
            positive += gain == 1
            negative += gain == -1
        sampled = look
        pvalue = _null_tail(positive, negative, sampled, size)
        approved = pvalue <= alpha
        if checked >= len(checks):
            raise ValueError("Missing audit check.")
        check = checks[checked]
        if (
            check["sampled_pairs"] != sampled
            or check["positive"] != positive
            or check["negative"] != negative
            or check["alpha"] != alpha
            or not math.isclose(check["pvalue"], pvalue, rel_tol=1e-12)
            or check["approved"] is not approved
        ):
            raise ValueError("Audit check disagrees with the independent replay.")
        checked += 1
        if approved or look == size:
            reason = "full_census" if look == size else "early_pass"
            break

    if (
        len(events) != sampled
        or len(checks) != checked
        or decision["approved"] is not approved
        or decision["stop_reason"] != reason
        or decision["audit_labels"] != 2 * sampled
    ):
        raise ValueError("Stopping decision or query count disagrees with the replay.")
    return approved


def evaluate(plan, decision, evaluation_data, ledger, config):
    """Check the frozen exchange, replay labels and tests, and count realized errors."""
    ids, labels, predictions = (
        np.asarray(evaluation_data[key]) for key in ("ids", "labels", "predictions")
    )
    if (
        ids.ndim != 1
        or not len(ids)
        or len(np.unique(ids)) != len(ids)
        or labels.shape != ids.shape
        or predictions.shape != ids.shape
    ):
        raise ValueError("Expected aligned deployment IDs, labels and predictions.")
    truth = dict(zip(ids.tolist(), labels.tolist(), strict=True))
    predicted = dict(zip(ids.tolist(), predictions.tolist(), strict=True))
    baseline, proposed = acceptance_sets(plan)
    count = max(1, int(len(ids) * COVERAGE))
    if len(baseline) != count or not (baseline | proposed) <= truth.keys():
        raise ValueError("Invalid fixed-count exchange.")
    limits = allocation(config)
    history, validation = (
        sample_ids(plan["history_ids"]),
        sample_ids(plan["validation_ids"]),
    )
    if (
        len(history) != limits["history"]
        or len(validation) != limits["validation"]
        or history & validation
        or (history | validation) & truth.keys()
    ):
        raise ValueError("Inconsistent history or validation label purchases.")
    approved = _replay(plan, decision, ledger, config, truth, predicted, limits)
    final = proposed if approved else baseline
    errors = set(ids[labels != predictions].tolist())

    return {
        "accepted": count,
        "baseline_errors": len(errors & baseline),
        "proposed_errors": len(errors & proposed),
        "final_errors": len(errors & final),
        "batch_errors": len(errors),
        "batch_size": len(ids),
    }
