# Working on KnowWhen

Use English for repository prose, comments, figures and CLI output. Reply in the
user's language. Preserve unrelated working-tree changes.

## Research contract

Study two strategies frozen on one finite batch. For the equal-coverage
audit require equal positive accepted counts. For the unpaired audit,
freeze the rejection price and common classification loss at any coverage.
Normalize reject-option loss over the entire batch. Fold label-independent
gains into the null cap before drawing IDs. Freeze predictions, matching and
eligibility before buying deployment labels. Report total loss, accepted
errors and actual label costs. Identify any policy selected using purchased
labels. Keep fixed-batch guarantees separate from future-batch generalization.

Expose only purchased labels to the audit. Commit a whole unit or none, charge
both endpoints of a pair, and choose the next stratum from the observed history.
Keep the error guarantee, acquisition design and target inseparable. Prove any
change to the null, sampling or stopping rule before using it for adoption.
Verify likelihoods, tails and crossing decisions by definition on small
populations in the tests. Runtime replay may share the tested sampling and
decision rules. It checks the transcript against the frozen maps, source
labels, budget and first eligible stop.

Preserve negative results, null configurations and unaffordable cases. Freeze a
new experimental protocol before viewing outcomes. Record post-outcome design
changes as exploratory. Cite original sources and distinguish published results,
project derivations and unresolved conjectures. Do not imply priority from a
limited literature search. The historical studies are archived at
`v1-studies` and `v0.2.0`.

## Verification

Use Python 3.15 and run from the repository root:

```sh
uv sync --locked
uv run --locked ruff check .
uv run --locked ruff format --check .
uv run --locked ty check
uv run --locked pytest
uv run --locked --group experiments pytest
uv build
```

Keep strict warnings. For packaging changes build a wheel and check its public
entry points outside the checkout with `tests/wheel_smoke.py` and the built
wheel path. Keep raw runs and dataset caches local.
