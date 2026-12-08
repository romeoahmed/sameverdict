"""Run the decision procedure in a fresh process with purchase-only label access."""

from collections.abc import Mapping
from fractions import Fraction
from multiprocessing import get_context
from multiprocessing.connection import Connection

from knowwhen.audit import Result, run
from knowwhen.diff import Diff
from knowwhen.ledger import Ledger


def _worker(channel: Connection, diff: Diff, budget: int, design: dict):
    def fetch(ids):
        channel.send(("buy", ids))
        return channel.recv()

    with channel:
        try:
            result = run(diff, Ledger(budget, fetch), **design)
        except ValueError as error:
            channel.send(("error", str(error)))
        else:
            channel.send(("result", result))


def isolated_run(
    diff: Diff,
    truth: Mapping[int, int],
    budget: int,
    *,
    seed: int,
    alpha: Fraction,
    method: str = "joint",
) -> Result:
    """Spawn an auditor; hold source labels and enforce the budget in the evaluator."""

    def fetch(ids):
        return tuple(truth[i] for i in ids)

    authority = Ledger(budget, fetch)
    context = get_context("spawn")
    server, client = context.Pipe()
    worker = context.Process(
        target=_worker,
        args=(client, diff, budget, {"seed": seed, "alpha": alpha, "method": method}),
    )
    worker.start()
    client.close()
    try:
        with server:
            while True:
                message, data = server.recv()
                if message == "result":
                    return data
                if message == "error":
                    raise ValueError(data)
                if message != "buy":
                    raise ValueError("Unexpected label-provider request.")
                server.send(authority.buy(data))
    finally:
        worker.join()
