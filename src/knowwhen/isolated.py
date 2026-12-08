"""Isolate the audit from source labels and charge purchases in the evaluator."""

from collections.abc import Mapping
from fractions import Fraction
from multiprocessing import get_context
from multiprocessing.connection import Connection

from knowwhen.audit import PrefixResult, Result, inspect_prefix, run
from knowwhen.diff import Diff
from knowwhen.ledger import Ledger


def _worker(channel: Connection, diff: Diff):
    def fetch(ids):
        channel.send(("buy", ids))
        kind, payload = channel.recv()
        if kind != "labels":
            raise ValueError(payload)
        return payload

    with channel:
        while command := channel.recv():
            method, budget, design = command
            try:
                ledger = Ledger(budget, fetch)
                if method == "prefix":
                    result = inspect_prefix(diff, ledger, **design)
                else:
                    result = run(diff, ledger, **design)
            except ValueError as error:
                channel.send(("error", str(error)))
            else:
                channel.send(("result", result))
                del result


class AuditWorker:
    """Reuse one spawned process for trials on the same frozen difference.

    Enter the context in the evaluator. Each command gets fresh ledgers on
    both sides of the pipe. Only responses to paid requests contain labels.
    """

    def __init__(self, diff: Diff, truth: Mapping[int, int]):
        self._diff = diff
        self._truth = truth

    def __enter__(self):
        """Start the auditor with the frozen difference as its only research input."""
        context = get_context("spawn")
        self._channel, client = context.Pipe()
        self._process = context.Process(target=_worker, args=(client, self._diff))
        self._process.start()
        client.close()
        return self

    def __exit__(self, exc_type, exc, tb):
        """Close the channel and wait for the auditor."""
        try:
            if exc_type:
                self._process.terminate()
            else:
                self._channel.send(None)
        finally:
            self._channel.close()
            self._process.join()

    def _trial(self, method, budget, design):
        authority = Ledger(budget, lambda ids: tuple(self._truth[i] for i in ids))
        self._channel.send((method, budget, design))
        while True:
            kind, payload = self._channel.recv()
            if kind == "result":
                return payload
            if kind == "error":
                raise ValueError(payload)
            if kind != "buy":
                raise ValueError("Unexpected label-provider request.")
            try:
                labels = authority.buy(payload)
            except (KeyError, ValueError) as error:
                self._channel.send(("error", str(error)))
            else:
                self._channel.send(("labels", labels))

    def run(
        self,
        budget: int,
        *,
        seed: int,
        alpha: Fraction,
        method: str = "joint",
        allocation: str = "variance",
    ) -> Result:
        """Run a whole-policy audit with a new balance and permutation rank."""
        return self._trial(
            "whole",
            budget,
            {"seed": seed, "alpha": alpha, "method": method, "allocation": allocation},
        )

    def prefix(
        self, budget: int, order: tuple[tuple[str, int], ...], *, best: bool = False
    ) -> PrefixResult:
        """Purchase a frozen prefix in a fresh standalone trial."""
        return self._trial("prefix", budget, {"order": order, "best": best})


def isolated_run(
    diff: Diff,
    truth: Mapping[int, int],
    budget: int,
    *,
    seed: int,
    alpha: Fraction,
    method: str = "joint",
    allocation: str = "variance",
) -> Result:
    """Start a one-trial auditor with a separate evaluator-owned label source."""
    with AuditWorker(diff, truth) as worker:
        return worker.run(
            budget, seed=seed, alpha=alpha, method=method, allocation=allocation
        )
