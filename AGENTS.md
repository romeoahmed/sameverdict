# Working on KnowWhen

Use English for repository prose, comments, figures and CLI output. Reply in the
user's language. Preserve unrelated working-tree changes.

## Research contract

Study two strategies frozen on one finite batch. For the v0.2 equal-coverage
audit require equal positive accepted counts. For the v0.3 unpaired audit,
freeze the rejection price and common classification loss at any coverage.
Normalize reject-option loss over the entire batch. Fold label-independent gains into
the null cap before drawing any IDs. Freeze predictions, matching, prefix order
and candidate eligibility before buying deployment labels. Report total loss,
accepted errors and actual label costs. Identify any hybrid selected using
purchased labels. Keep a fixed-batch guarantee separate from future-batch generalization.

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
limited literature search. The historical studies are archived at v1-studies.

## Verification

Use Python 3.15 and run from the repository root:

```sh
uv sync --locked
uv run ruff check .
uv run ruff format --check .
uv run ty check
uv run pytest
```

Keep strict warnings. For packaging changes build a wheel and check its public
entry points outside the checkout. Keep raw runs and dataset caches local.
