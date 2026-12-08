# KnowWhen

Suppose two classifiers each accept 614 of the same 768 forest plots and
defer the rest. The challenger changes some predicted classes and admits
some plots the incumbent deferred. You can buy 64 verified labels. Should
you switch on this batch, or keep the incumbent?

KnowWhen audits that single decision. A changed prediction on a shared plot
costs one label. An exchange needs two, one for the outgoing plot and one
for the incoming plot. Plots on which both policies take the same action
need no label. Freeze the two accepted-ID maps and their order before the
audit. At level 5%, the probability of switching to a policy with at least
as many accepted errors is at most 5% over the random draws on this batch.

| Your decision | Method |
| --- | --- |
| The budget covers all changed IDs | Every method buys the difference census and switches exactly when it improves the batch. |
| You can wait until the budget has been spent | Use `method="terminal"`. If the shared changes fit, check them all and test the exchanges once. Otherwise test one uniform mixed-price sample at its endpoint. |
| You can stop as soon as there is enough evidence, and can draw in uniform mixed order | `method="pooled-sign"` checks after each purchase. It can save labels or miss a change the terminal test detects. Its field comparison is exploratory. |
| You need to choose whether to inspect a changed prediction or an exchange next | Use `method="directional"` with a predictable allocation. This flexibility can cost power when gains in one group can be offset by unseen losses in the other. |
| You want independent, prespecified purchase counts in the two groups | Use `method="fixed"` for a single stratified endpoint. |

## Run an audit

Install with `uv sync --locked` and run this example with `uv run python`.
Both policies accept two IDs. The prediction changes on ID 10 and ID 30
replaces ID 20, so three purchased labels settle the decision.

```python
from fractions import Fraction

from knowwhen import Ledger, draw_seed, freeze, run, verify

diff = freeze({10: 0, 20: 1}, {10: 1, 30: 0}, binary=True)
labels = {10: 1, 20: 0, 30: 0}  # owned by the evaluator
ledger = Ledger(3, lambda ids: tuple(labels[i] for i in ids))
rank = draw_seed(diff)
level = Fraction(1, 20)
result = run(diff, ledger, seed=rank, alpha=level)
verify(diff, result, truth=labels, budget=3, seed=rank, alpha=level)
assert result.approved and result.cost == 3 and result.reason == "census"
```

The default is `terminal`. Fixed designs take no allocation argument.
Stratified anytime tests default to variance allocation. For reproducible
research the package also exposes the `scheduled` and `doubling` schedules,
the always-pooled endpoint (`pooled`), and three stratified predictors
(`joint`, `rate`, `robust`). Save the ordered maps, class domain, design,
rank (`rank_hex` and `read_rank`) and purchase transcript. For a separate evaluator use
`knowwhen.isolated.AuditWorker`. The audit depends only on the Python 3.15
standard library. The geographic refit uses the optional experiments group.

## Research record

In the frozen geographic study the terminal test approved 50 of 72 improving
trials and the stratified directional test with variance allocation approved
25. Both retained the incumbent on all 72 harmful trials. These are repeated
decisions on four batches in two wilderness areas. On the same revealed
data the exploratory pooled sign test approved 44 of the 72 improvements.
Pooling allows a single test of total gain whenever the next purchase is
drawn uniformly from all remaining units.

- [Study results and reproduction](docs/studies.md)
- [Frozen protocol and eligibility rules](docs/protocol.md)
- [Statistical guarantees and proofs](docs/theory.md)
- [Archived ranking, repair and retraining studies](docs/v1-archive.md)
- [Development checks](AGENTS.md)
