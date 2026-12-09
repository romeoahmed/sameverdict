# KnowWhen

KnowWhen tests whether switching prediction policies would reduce loss on
one fixed batch. Each policy predicts a class or declines to answer. Freeze
both policies, set a label budget, and buy labels where the outcome can
change the comparison.

At the default level, a challenger that ties or increases batch loss has at
most a 5% chance of approval under the audit's random draw. The library
uses only the Python 3.15 standard library.

| Decision | API | Method |
| --- | --- | --- |
| Reduce loss over all rows, at any coverage. Set a rejection price and optionally a classification loss matrix. | `freeze_chow` → `run_chow`, one label per informative row | Default `terminal` for one fixed-budget decision. Use `anytime` to stop early. |
| Reduce accepted errors when both policies accept the same positive number of rows. | `freeze` → `run`, one label per shared disagreement and two per exchange | Default `terminal` for one decision. Use `pooled-sign` for early stopping, `directional` for adaptive allocation, or `fixed` for prespecified stratum counts. |

Both audits decide exactly when the difference census is affordable. The
general audit can also decide with zero labels when frozen loss bounds
establish improvement or rule it out for every possible labeling.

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

On the income and sensor batches at equal coverage, the pooled endpoint
approved more improvements than `pooled-sign`, which spent fewer labels.
When coverage changed, `anytime` saved labels on both datasets and approved
fewer improvements than `terminal` on income and slightly more on sensor drift.

- **v0.3.0** · [Study and reproduction commands](docs/prospective.md) · [Protocol](docs/protocol-v0.3.md) · [Any-coverage theory](docs/policy-loss.md) · [Paired theory](docs/theory.md)
- **v0.2.0** · [Controlled experiments and Covertype holdouts](docs/v0.2-archive.md)
- **v1-studies** · [Ranking, repair and retraining](docs/v1-archive.md)
- [Development and verification](AGENTS.md)
