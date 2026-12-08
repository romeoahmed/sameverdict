"""Isolate the audit from source labels and charge purchases in the evaluator."""

from collections.abc import Mapping
from fractions import Fraction
from multiprocessing import get_context
from multiprocessing.connection import Connection
from types import TracebackType
from typing import Self

from knowwhen.allocation import Allocation
from knowwhen.audit import Method, Result, run
from knowwhen.diff import Diff
from knowwhen.ledger import Ledger
from knowwhen.prefix import Order, PrefixResult, inspect_prefix


def _worker(channel: Connection, diff: Diff) -> None:
    def fetch(ids: tuple[int, ...]) -> tuple[int, ...]:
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


class AuditWorker:
    """Reuse one spawned process for trials on the same frozen difference.

    Enter the context in the evaluator. Each command gets fresh ledgers on
    both sides of the pipe. Only responses to paid requests contain labels.
    """

    def __init__(self, diff: Diff, truth: Mapping[int, int]) -> None:
        self._diff = diff
        self._truth = truth

    def __enter__(self) -> Self:
        """Start the auditor with the frozen difference as its only research input."""
        context = get_context("spawn")
        self._channel, client = context.Pipe()
        self._process = context.Process(target=_worker, args=(client, self._diff))
        self._process.start()
        client.close()
        return self

    def __exit__(
        self,
        exc_type: type[BaseException] | None,
        exc: BaseException | None,
        tb: TracebackType | None,
    ) -> None:
        """Close the channel and wait for the auditor."""
        try:
            if exc_type:
                self._process.terminate()
            else:
                self._channel.send(None)
        finally:
            self._channel.close()
            self._process.join()

    def _trial[R](
        self, command: str, budget: int, design: dict[str, object], result_type: type[R]
    ) -> R:
        authority = Ledger(budget, lambda ids: tuple(self._truth[i] for i in ids))
        self._channel.send((command, budget, design))
        while True:
            kind, payload = self._channel.recv()
            if kind == "result" and isinstance(payload, result_type):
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
        method: Method = "terminal",
        allocation: Allocation | None = None,
    ) -> Result:
        """Run a whole-policy audit with a new balance and permutation rank."""
        return self._trial(
            "whole",
            budget,
            {"seed": seed, "alpha": alpha, "method": method, "allocation": allocation},
            Result,
        )

    def prefix(self, budget: int, order: Order, *, best: bool = False) -> PrefixResult:
        """Purchase a frozen prefix in a fresh standalone trial."""
        return self._trial(
            "prefix", budget, {"order": order, "best": best}, PrefixResult
        )
