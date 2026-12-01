"""Freeze a budget proposal, purchase pair labels, and record the observed outcome."""

from dataclasses import dataclass

import numpy as np
from threadpoolctl import threadpool_limits

from knowwhen.artifacts import write_json
from knowwhen.budget import audit, select
from knowwhen.budget_protocol import EXCHANGE_SIZE, MODEL, allocation
from knowwhen.data import Dataset, Split, load_dataset, split_indices
from knowwhen.fitting import fit_predictor


@dataclass(frozen=True, slots=True)
class FittedSplit:
    """Share one Train fit across the allocation grid for a dataset and seed."""

    dataset: Dataset
    seed: int
    split: Split
    arrays: dict

    def inputs(self, config):
        """Release only the purchased prefixes and unlabeled deployment features."""
        if (config["dataset"], config["split_seed"]) != (self.dataset.name, self.seed):
            raise ValueError("Condition and fitted split disagree.")
        limits = allocation(config)
        inputs = {}
        for name in ("history", "validation", "deployment"):
            ids = self.arrays[f"{name}_ids"]
            count = limits.get(name, len(ids))
            if count > len(ids):
                raise ValueError("Purchase exceeds the available pool.")
            ids = ids[:count]
            inputs[f"{name}_ids"] = ids
            inputs[f"{name}_features"] = self.dataset.features[ids]
            inputs[f"{name}_geometry"] = self.arrays[f"{name}_geometry"][:count]
            prob = self.arrays[f"{name}_probabilities"][:count]
            if name != "history":
                inputs[f"{name}_probabilities"] = prob
                inputs[f"{name}_tie_keys"] = self.arrays[f"{name}_tie_keys"][:count]
            if name == "deployment":
                inputs["deployment_predictions"] = prob.argmax(axis=1)
            else:
                labels = self.dataset.labels[ids]
                inputs[f"{name}_labels"] = labels
                inputs[f"{name}_errors"] = labels != prob.argmax(axis=1)
        return inputs


def fit_split(name, seed):
    """Fit once and order both labeled pools before observing purchase outcomes."""
    dataset = load_dataset(name)
    split = split_indices(dataset.labels, seed=seed)
    pools, ties = np.random.default_rng(seed + 1), np.random.default_rng(seed + 2)
    arrays = {}
    with threadpool_limits(limits=1):
        model, geometry = fit_predictor(dataset, split, MODEL, seed)
        for pool, ids in (
            ("history", split.reference),
            ("validation", split.validation),
            ("deployment", split.test),
        ):
            order = slice(None) if pool == "deployment" else pools.permutation(len(ids))
            features = dataset.features[ids]
            arrays[f"{pool}_ids"] = ids[order]
            arrays[f"{pool}_geometry"] = geometry.transform(features)[order]
            arrays[f"{pool}_probabilities"] = model.predict_proba(features)[order]
            if pool != "history":
                arrays[f"{pool}_tie_keys"] = ties.permutation(len(ids))[order]
    return FittedSplit(dataset, seed, split, arrays)


class LabelAccess:
    """Provide atomic, deduplicated access to fixed pair labels within a quota.

    The audit receives only the query callback. The simulator retains the ledger.
    """

    def __init__(self, ids, labels, outgoing, incoming, limit):
        """Bind the private label bank to a frozen list of disjoint pairs."""
        self._labels = dict(zip(ids, labels, strict=True))
        self._pairs = list(zip(outgoing, incoming, strict=True))
        endpoints = set(outgoing) | set(incoming)
        if (
            type(limit) is not int
            or limit < 0
            or len(self._labels) != len(ids)
            or len(endpoints) != 2 * len(self._pairs)
            or not endpoints <= self._labels.keys()
        ):
            raise ValueError("Invalid private label source, pair IDs, or quota.")
        self._limit = limit
        self._purchases = {}

    @property
    def spent(self):
        """Return the number of distinct labels released to the caller."""
        return 2 * len(self._purchases)

    @property
    def events(self):
        """Return a defensive copy of the actual access ledger."""
        return [
            {"pair_index": index, "labels": list(labels)}
            for index, labels in self._purchases.items()
        ]

    def query_pair(self, pair_index):
        """Release a pair atomically and charge it once."""
        if type(pair_index) is not int or not 0 <= pair_index < len(self._pairs):
            raise ValueError("Invalid frozen pair index.")
        if pair_index not in self._purchases:
            if self.spent + 2 > self._limit:
                raise ValueError("Audit label quota exceeded.")
            outgoing, incoming = self._pairs[pair_index]
            self._purchases[pair_index] = (
                int(self._labels[outgoing]),
                int(self._labels[incoming]),
            )
        return self._purchases[pair_index]


def frozen_plans(config, inputs, destination):
    """Derive each audit's endpoint IDs and predictions before releasing labels."""
    chosen, counts, change = select(inputs)
    exchanges = {destination: change}
    if config["protocol"] == EXCHANGE_SIZE:
        exchanges[destination / "capped"] = change.capped(
            allocation(config)["audit"] // 2
        )
    ids = inputs["deployment_ids"]
    predictions = inputs["deployment_predictions"]
    common = {
        "baseline_ids": ids[change.baseline].tolist(),
        "history_ids": inputs["history_ids"].tolist(),
        "validation_ids": inputs["validation_ids"].tolist(),
        "selected_candidate": chosen,
        "validation_errors": counts,
    }
    return {
        path: common
        | {
            "outgoing_ids": ids[exchange.outgoing].tolist(),
            "incoming_ids": ids[exchange.incoming].tolist(),
            "outgoing_predictions": predictions[exchange.outgoing].tolist(),
            "incoming_predictions": predictions[exchange.incoming].tolist(),
        }
        for path, exchange in exchanges.items()
    }


def record_audit(config, inputs, deployment_labels, plan, destination):
    """Record the decision and preserve actual purchases on interruption."""
    access = LabelAccess(
        inputs["deployment_ids"],
        deployment_labels,
        plan["outgoing_ids"],
        plan["incoming_ids"],
        allocation(config)["audit"],
    )
    try:
        decision = audit(plan, access.query_pair, config)
    finally:
        write_json(destination / "queries.json", access.events)
    write_json(destination / "decision.json", decision)
