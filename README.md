# KnowWhen

Should you switch from one prediction policy to another on the batch in front
of you? Both policies can predict a class or decline to answer. Freeze their
decisions, set a label budget, and buy labels only where the answer could
affect the comparison. Keep the incumbent unless the audit approves.

At the default 5% level, a challenger that ties or increases loss on this
batch has at most a 5% chance of approval under the specified random draw.
The guarantee covers one frozen switch. It makes no prediction about the next
batch. The core uses only the Python 3.15 standard library.

| What matters on this batch? | Freeze and run | Which method? |
| --- | --- | --- |
| Total loss, including the cost of declining. The policies can accept different numbers of rows. | `freeze_chow` → `run_chow`. Set the rejection cost and optionally a truth-by-prediction loss matrix. Each informative row costs one label. | Default `terminal` for one fixed-budget decision. Use `anytime` to stop buying when the evidence suffices or improvement becomes impossible. |
| Errors among accepted predictions. Both policies accept the same positive number of rows. | `freeze` → `run`. Buy one label for a shared disagreement or two for an exchange of accepted IDs. | Default `terminal` for one decision. Use `pooled-sign` for early stopping on uniform draws, `directional` for adaptive choice of stratum, or `fixed` for prespecified stratum counts. |

Both designs give an exact decision when the budget covers the informative
differences. The general audit can also settle a switch from the loss alone.

## Two runnable examples

From the checkout, run `uv sync --locked`, then use `uv run python`.
Each policy maps accepted row IDs to class predictions. The evaluator owns
the labels and releases only the IDs the ledger buys.

**Different coverage.** Rejecting two previously accepted rows avoids one
error and costs two rejection fees of 1/4. The switch reduces total loss by 1/2.

```python
from fractions import Fraction
from knowwhen import Ledger, draw_seed, freeze_chow, run_chow

change = freeze_chow({0: 0, 1: 0}, {}, reject_cost=Fraction(1, 4))
labels = {0: 1, 1: 0}
ledger = Ledger(2, lambda ids: tuple(labels[i] for i in ids))
audit = run_chow(change, ledger, seed=draw_seed(change))
assert audit.approved and audit.cost == 2
```

**Equal coverage.** Both policies accept two rows. They disagree on row 10,
and row 30 replaces row 20. Three labels settle the switch.

```python
from knowwhen import Ledger, draw_seed, freeze, run

change = freeze({10: 0, 20: 1}, {10: 1, 30: 0}, binary=True)
labels = {10: 1, 20: 0, 30: 0}
ledger = Ledger(3, lambda ids: tuple(labels[i] for i in ids))
audit = run(change, ledger, seed=draw_seed(change))
assert audit.approved and audit.cost == 3
```

For a replay, save the frozen maps, loss or matching, budget, level, method,
draw rank (`rank_hex` / `read_rank`) and purchases. Check the design against
its inputs with `verify_chow_design` or `verify_design`, then replay purchases
and the decision with `verify_chow` or `verify`. Use `AuditWorker` when the
evaluator and auditor need separate processes.

## Study records

- **v0.3, any coverage.** [Loss, matching, proofs and synthetic evidence](docs/policy-loss.md). The [registered protocol](docs/protocol-v0.3.md) and [prospective results](docs/prospective.md) cover income across four states and sensor drift across five periods.
- **v0.2.0, equal coverage.** [Frozen protocol](docs/protocol.md), [proofs](docs/theory.md) and [study results and reproduction commands](docs/studies.md). The results identify comparisons added after the Covertype outcomes were revealed.
- **Earlier studies.** [Ranking, repair and retraining at the `v1-studies` tag](docs/v1-archive.md).
- **Development.** [Engineering rules and verification commands](AGENTS.md).
