# KnowWhen

KnowWhen audits a proposed change between two frozen classifiers with selective
acceptance on a fixed batch. Both policies accept the same positive number of
samples. A successful whole-policy audit certifies a strict reduction in the
number of accepted errors on that batch, at the specified false-adoption level.

A disagreement on a jointly accepted prediction costs one label to resolve.
A balanced exchange costs two. If the budget covers every difference, the
auditor checks all of them and makes an exact decision. Otherwise it can
sample from the two strata and test their combined gain after each purchase.
The package uses Python 3.15 and the standard library.

## Study findings

With ten gains and six losses among sixteen exchanges, a one-sided test that
bets only on discordant signs raises exact eight-draw power from 1.05% to
9.27%. On the geographic holdout, the strongest observed yield came from a
single terminal test. It approved 50 of 72 improving candidate–budget–rank
trials. The directional test with variance allocation approved 25. Both
declined all 72 harmful trials. The four batches cover two wilderness areas.

- [Controlled mechanism and power study](docs/controlled.md)
- [Geographic holdout, screening and decisions](docs/covertype.md)

## Run a census

From the repository root run `uv sync --locked`, then `uv run python`:

```python
from fractions import Fraction

from knowwhen.audit import draw_seed
from knowwhen.diff import freeze
from knowwhen.isolated import isolated_run
from knowwhen.replay import verify

old = {10: 0, 20: 1}
new = {10: 1, 30: 0}
diff = freeze(old, new, binary=True)
design = dict(budget=3, seed=draw_seed(diff), alpha=Fraction(1, 20))
truth = {10: 1, 20: 0, 30: 0}  # evaluator-owned source
result = isolated_run(diff, truth, **design)
verify(diff, result, truth=truth, **design)
assert result.approved and result.reason == "census" and result.cost == 3
```

When running from a Python script, place the call to `isolated_run` inside
`if __name__ == "__main__":` for multiprocessing spawn. The spawned decision
process receives frozen predictions and purchased labels. The parent owns the
label source and independently enforces the budget. This is a data-flow
boundary for trusted research code. Keep source data out of import-time code.

The accepted-ID maps' insertion order fixes the matching of exclusive IDs.
Record the maps, order, class domain, initial budget, method, level and rank
with the result. Sample a fresh rank with `draw_seed` after freezing the plan.
Save ranks with `knowwhen.sampling.rank_hex` and restore them with `read_rank`.
A hand-picked rank is for deterministic replay. Use `verify` on small
populations and `verify(..., fast=True)` for an independent, exact
large-batch replay. Compare the difference to both source maps with
`verify_design` before replaying a saved transcript.

- [Experimental protocol](docs/protocol.md)
- [Theory and statistical contracts](docs/theory.md)
- [Archived ranking, repair and label-allocation studies](docs/v1-archive.md)
- [Development and verification](AGENTS.md)
