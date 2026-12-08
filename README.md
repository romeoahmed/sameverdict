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
| You need to choose which stratum to buy next | Use a stratified certificate with an allocation such as `"variance"`. The frozen `"joint"` and `"directional"` methods use different evidence from zeros. The exploratory `"rate"` and `"robust"` methods use both signs and discordance frequency. |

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
result = run(diff, ledger, seed=rank, alpha=level, method="terminal")
verify(diff, result, truth=labels, budget=3, seed=rank, alpha=level, method="terminal")
assert result.approved and result.cost == 3 and result.reason == "census"
```

Use `method="pooled"` for a single uniform pooled endpoint at any budget.
Fixed designs take no allocation argument. A stratified test defaults to
variance allocation. Save the accepted maps in order, their class domain, the design, permutation
rank and purchase transcript. For a separate evaluator process use
`knowwhen.isolated.AuditWorker`. The audit depends only on the Python 3.15
standard library. The geographic refit uses the optional experiments group.

## Research record

In the frozen geographic study the terminal test approved 50 of 72 improving
trials and the stratified directional test with variance allocation approved
25. Both retained the incumbent on all 72 harmful trials. These are repeated
decisions on four batches in two wilderness areas. The matched, post-outcome
comparisons in the study record distinguish the sampling design from the test.

- [Study results and reproduction](docs/studies.md)
- [Frozen protocol and eligibility rules](docs/protocol.md)
- [Statistical guarantees and proofs](docs/theory.md)
- [Archived ranking, repair and retraining studies](docs/v1-archive.md)
- [Development checks](AGENTS.md)
