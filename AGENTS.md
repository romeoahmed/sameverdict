# Working on KnowWhen

Use English for repository prose, comments, figures and CLI output. Reply in the
user's language. Preserve unrelated working-tree changes.

## Research contract

Freeze both policies, their predictions, matching and eligibility on the
same finite batch before buying labels. The paired audit requires equal,
positive accepted counts. At any coverage, freeze the rejection price and
classification loss, average loss over the whole batch, and fold constant
gains into the null cap. Report loss, accepted errors and actual cost.

Release labels only for purchased IDs. Charge both endpoints of a pair
atomically. Choose strata from the purchased history. Prove changes to the
null, sampling or stopping rule before using them to approve a switch.
Check likelihoods, tails and first crossings by definition on small
populations. Replay may share these tested rules and must check purchases,
source labels, budget and the first eligible stop against the frozen design.

Preregister experiments before viewing outcomes. Keep published outcomes
reproducible and the original protocol accessible in signed Git history.
Report negative, null and unaffordable cases. Identify policies selected
using purchased labels and mark post-outcome analyses as exploratory. State the
fixed-batch scope of each guarantee. Cite original sources and distinguish
published results, project derivations and conjectures. Substantiate claims
of novelty. Keep raw data and purchase records local.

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

Treat warnings as errors. For packaging changes, install the wheel in an
empty environment outside the checkout and run `tests/wheel_smoke.py`
with the wheel path.
