# Working on SameVerdict

Reply in the user's language. Use English in the repository, figures and
CLI. Keep unrelated working-tree changes intact.

## Keep the decision and schedule separate

- [Decision](src/sameverdict/decision.py) defines the terminal verdict
  and the two gaps. Derive changes to the null or cutoffs in the
  [sign test](docs/sign-test.md).
- [Schedule](src/sameverdict/schedule.py) chooses endpoints from the
  earliest possible stop, prices, allowance and capacity. Keep the
  [derivation](docs/theory.md) and [Lean proofs](formal/README.md) in sync.
- [Audit](src/sameverdict/audit.py) freezes the draw, buys whole batches
  and replays receipts. Charge both scores of a pair together. Choose
  requests from purchased answers only. Stop at the first decisive
  response and replay against trusted inputs and source labels.
- [Benchmarks](benchmarks/) may inspect full histograms. Keep these
  counts and model training out of the dispatcher. The wheel uses only
  the standard library.

[Preregister external comparisons](docs/protocol.md#external-study-proposal)
before seeing outcomes. The classifier API assumes full coverage and
whole-batch 0–1 loss. Keep data and receipts local under `data/` and
`runs/`. Preserve signed protocols and results in Git history.

## Verify from the repository root

Use [uv](https://docs.astral.sh/uv/) with the [project requirements](pyproject.toml).
Treat warnings as errors. When changing the rule or scheduler, check small
cases against direct tail counts, exhaustive completions or the first
decisive prefix, as appropriate.

```sh
uv sync --locked
uv run --locked ruff check .
uv run --locked ruff format --check .
uv run --locked ty check
uv run --locked pytest
uv run --locked python -W error -m benchmarks
uv build
```

For packaging or README changes, install the new wheel in an empty
environment outside the checkout. Run `tests/wheel_smoke.py` with that
interpreter and the wheel path. The [Python workflow](.github/workflows/python.yml)
runs every Python example from the installed metadata.

Use the signed [v0.3.0 tree](https://github.com/romeoahmed/sameverdict/tree/v0.3.0)
with its own lock and `uv run --locked --group experiments pytest` when
reproducing the archived studies.

## Verify the proofs

Use the pinned toolchain and manifest in `formal/`. Import new modules
through [`SameVerdict.lean`](formal/SameVerdict.lean), directly or via
an existing import. Review the hypotheses and keep proofs free of
placeholders and extra axioms.

Keep the decision and scheduling core free of Mathlib imports. Separate
general symmetric decisions from ternary cutoffs. Build the affected
target while editing, then run the [local Lean checks](formal/README.md#build-and-check)
with the same dependency cache. Fix warnings at the source. Leave
sandboxed kernel replay to [Linux CI](.github/workflows/lean.yml).
