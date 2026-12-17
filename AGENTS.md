# Working on SameVerdict

Reply in the user's language. Use English in the repository, figures and
CLI. Keep unrelated working-tree changes intact.

## Where to make a change

- `src/sameverdict/decision.py` defines the terminal rule and the two gaps.
  Derive changes to the null or cutoffs in [the sign test](docs/sign-test.md)
  before using them to approve a switch.
- `src/sameverdict/schedule.py` sets endpoints from prices, capacity and the
  earliest possible stop. Keep the [proof](docs/theory.md) in sync.
- `src/sameverdict/audit.py` freezes the panel, buys whole blocks and replays
  receipts. Charge both endpoints of a pair in the same request.
- `benchmarks/` counts possible outcomes. Keep full labels, histogram
  counts and model training out of scheduling. The wheel uses only the
  standard library.
- [`formal/`](formal/README.md) contains the Lean proofs. Keep general
  symmetric decisions separate from ternary cutoffs. Match changes to
  the rule, scheduler or counting law to the corresponding definitions
  and theorems. Keep the Python wheel independent.

## Research contract

Freeze the finite batch, both policies, predictions, eligibility, matching,
sampling law, draw, prices and terminal decision before paying. Use only
purchased answers to choose a block. Stop at the first decisive response.
Replay against trusted inputs and source labels. Preserve the original
horizon, budget and order.

For classifier comparisons report whole-batch loss, accepted errors, actual
cost and rounds. The current classifier API assumes full coverage and 0–1
loss. In the archived studies a paired audit requires equal positive
accepted counts. At varying coverage fix the rejection price and loss,
average over the whole batch and fold constant gains into the null cap.

[Preregister external studies](docs/protocol.md) before viewing outcomes.
Disclose selection using paid labels. Report negative, null and unaffordable
cases. Mark post-outcome work exploratory. Distinguish published claims,
derivations and conjectures. Keep data and receipts under `data/` and
`runs/` locally. Preserve signed protocols and results in Git history.

## Verify from the repository root

Use Python 3.15 and [uv](https://docs.astral.sh/uv/). Treat warnings as
errors. For changes to a decision or dispatch, compare small populations
against direct tails, all completions and first crossings by definition.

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

Build only the affected module locally, for example
`cd formal && lake build SameVerdict.Frontier`. Leave full builds, import
checks and [sandboxed replay](formal/README.md#build-and-check) to
[Linux CI](.github/workflows/lean.yml) unless explicitly requested.
