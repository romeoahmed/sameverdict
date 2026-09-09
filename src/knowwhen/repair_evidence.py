"""Replay frozen repair policies and sampled-label decisions without fitting."""

import numpy as np

from knowwhen.artifacts import audit_partitions
from knowwhen.protocol import COVERAGES
from knowwhen.repair import (
    audit_orders,
    audit_replacement,
    choose_replacement,
    replacement,
)


def audit_repair_trial(path, result, manifest):
    """Rebuild Validation choices and every certificate from persisted observations."""
    with np.load(path.with_name("predictions.npz"), allow_pickle=False) as arrays:
        audit_partitions(arrays, result, final="batch")
        for name in ("reference", "validation", "batch"):
            if int(arrays[f"{name}_errors"].sum()) != result[f"{name}_errors"]:
                raise ValueError("Repair error totals do not replay.")
        if result["delta_knn_available"] != (
            len(np.unique(arrays["reference_errors"])) == 2
        ):
            raise ValueError("Repair Delta-KNN availability does not replay.")
        rng = np.random.default_rng(result["seed"] + 71000)
        for name in ("validation", "batch"):
            if not np.array_equal(
                arrays[f"{name}_ties"], rng.permutation(len(arrays[name]))
            ):
                raise ValueError("Repair tie orders do not replay.")
        if set(result["policies"]) != {str(c) for c in COVERAGES}:
            raise ValueError("Repair policy coverages are incomplete.")
        choices = {
            str(c): choose_replacement(
                arrays["validation_scores"],
                arrays["validation_errors"],
                coverage=c,
                tie_order=arrays["validation_ties"],
            )
            for c in COVERAGES
        }
        selected = sorted(
            {
                choice[key]
                for choice in choices.values()
                for key in ("baseline", "proposal")
            }
        )
        if selected != result["selected_specs"] or arrays["batch_scores"].shape != (
            len(selected),
            len(arrays["batch"]),
        ):
            raise ValueError(
                "Repair selected scores do not match Validation selection."
            )
        for key, policy in result["policies"].items():
            choice = choices[key]
            if choice != policy["choice"]:
                raise ValueError("Repair proposal selection does not replay.")
            count = max(1, int(float(key) * len(arrays["batch"])))
            change = replacement(
                arrays["batch_scores"][selected.index(choice["baseline"])],
                arrays["batch_scores"][selected.index(choice["proposal"])],
                count=count,
                tie_order=arrays["batch_ties"],
                limit=int(choice["cap"] * len(arrays["batch"])),
            )
            expected_orders = audit_orders(
                len(change.outgoing),
                repetitions=manifest["repetitions"],
                seed=result["seed"] + int(float(key) * 1000),
            )
            stored_orders = arrays[f"orders_{key}"], arrays[f"matches_{key}"]
            if any(
                not np.array_equal(expected, observed)
                for expected, observed in zip(
                    expected_orders, stored_orders, strict=True
                )
            ):
                raise ValueError("Repair sampling or matching orders do not replay.")
            errors = arrays["batch_errors"]
            rebuilt = {
                "choice": choice,
                "accepted": count,
                "replacement_pairs": len(change.outgoing),
                "baseline_errors": int(errors[change.baseline].sum()),
                "proposal_errors": int(errors[change.proposed].sum()),
                "audit": audit_replacement(change, errors, *stored_orders),
            }
            if policy != rebuilt:
                raise ValueError("Repair certificate or batch outcomes do not replay.")
