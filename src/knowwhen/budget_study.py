"""Freeze a budget proposal, purchase pair labels, and record the observed outcome."""

from pathlib import Path

from knowwhen.artifacts import write_json
from knowwhen.budget import audit, select
from knowwhen.budget_cache import build_inputs, validate_cache, write_packet
from knowwhen.budget_evidence import deployment_outcomes, evaluate
from knowwhen.budget_protocol import allocation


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


def run_study(config, cache, destination, *, packet=None):
    """Record a fixed-model trial and retain actual charges if a stage fails."""
    limits = allocation(config)
    destination = Path(destination)
    destination.mkdir(parents=True, exist_ok=False)
    write_json(destination / "config.json", config)
    _, public, private = validate_cache(cache, config)
    inputs = build_inputs(public, private, config)
    if packet is not None:
        write_packet(packet, inputs, config)
    plan = select(inputs)
    write_json(destination / "plan.json", plan)
    access = LabelAccess(
        public["deployment_ids"],
        private["deployment_labels"],
        plan["outgoing_ids"],
        plan["incoming_ids"],
        limits["audit"],
    )
    try:
        decision = audit(plan, access.query_pair, config)
    finally:
        events = access.events
        write_json(destination / "queries.json", events)
    write_json(destination / "decision.json", decision)
    result = evaluate(
        plan, decision, deployment_outcomes(public, private), events, config
    )
    write_json(destination / "evaluation.json", result)
