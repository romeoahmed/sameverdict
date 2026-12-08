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
from knowwhen import Ledger, draw_seed, freeze, run, verify

diff = freeze({10: 0, 20: 1}, {10: 1, 30: 0}, binary=True)
labels = {10: 1, 20: 0, 30: 0}  # owned by the evaluator
ledger = Ledger(3, lambda ids: tuple(labels[i] for i in ids))
rank = draw_seed(diff)
result = run(diff, ledger, seed=rank)
verify(diff, result, truth=labels, budget=3, seed=rank)
assert result.approved and result.cost == 3 and result.reason == "census"
```

The default is one terminal look at level 1/20 (`Fraction`). Fixed designs take no allocation argument.
Stratified anytime tests default to variance allocation. For reproducible
research the package also exposes the `scheduled` and `doubling` schedules,
the always-pooled endpoint (`pooled`), and three stratified predictors
(`joint`, `rate`, `robust`). Save the ordered maps, class domain, design,
rank (`rank_hex` and `read_rank`) and purchase transcript. For a label provider in a separate process, use the public
`AuditWorker` with either type of frozen difference. The audit depends only on the Python 3.15
standard library. The geographic refit uses the optional experiments group.

## When acceptance counts differ

Give a rejection its deployment cost. Each changed row then costs one label
to compare, even if only one policy accepts it. The v0.3 development API
also accepts a frozen matrix of bounded classification losses. This example
removes four accepted rows, saves one error and pays for four new rejections.

```python
from fractions import Fraction

from knowwhen import Ledger, draw_seed, freeze_chow, run_chow, verify_chow

old = dict.fromkeys(range(5), 0)
change = freeze_chow(old, {4: 0}, reject_cost=Fraction(1, 8))
truth = {0: 1, 1: 0, 2: 0, 3: 0}
rank = draw_seed(change)
audit = run_chow(change, Ledger(4, lambda ids: tuple(truth[i] for i in ids)), seed=rank)
verify_chow(change, audit, truth=truth, budget=4, seed=rank)
assert audit.approved and audit.cost == 4
```

For a fixed budget, the Chow terminal audit uses the exact binary upper tail
when possible and the frozen widths of individual rows otherwise. Choose
`run_chow(..., method="anytime")` to check after each purchase. It uses a
finite-urn likelihood ratio for two-point gains and a bounded portfolio for
other gains. It stops when improvement is certified or when even the best
remaining labels cannot make the switch worthwhile. A sign already forced
by the policies costs zero. A fully funded audit can decide the sign exactly.

Use `verify_chow_design` with the signed policy maps and loss to check the
frozen input, then `verify_chow` to check purchases and the decision. For
a reproducible schedule, `derive_rank(master, domain, limit)` derives a
pseudorandom rank from one 64-character hex key. The protocol specifies the
domains and their coupling across methods.

For equal-coverage matching, pass `match_by=(old_scores, new_scores)` to
`freeze` to pair exclusive IDs by their estimated error ranks. Compute the
scores without target labels. Their observed advantage can reverse with
the error margins. [Matching, unequal coverage and bounded gains](docs/policy-loss.md)

## Research record

In the frozen geographic study the terminal test approved 50 of 72 improving
trials and the stratified directional test with variance allocation approved
25. Both retained the incumbent on all 72 harmful trials. These are repeated
decisions on four batches in two wilderness areas. On the same revealed
data the exploratory pooled sign test approved 44 of the 72 improvements.
Pooling allows a single test of total gain whenever the next purchase is
drawn uniformly from all remaining units.

- [Prospective multi-dataset protocol, awaiting final signature](docs/protocol-v0.3.md)
- [Study results and reproduction](docs/studies.md)
- [Frozen protocol and eligibility rules](docs/protocol.md)
- [Statistical guarantees and proofs](docs/theory.md)
- [Archived ranking, repair and retraining studies](docs/v1-archive.md)
- [Development checks](AGENTS.md)
