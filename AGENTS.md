# Working on SameVerdict

Reply in the user's language. Use English for the repository, figures
and CLI. Preserve unrelated work. Keep study outputs out of version control.

## Keep the contracts separate

- [Decision](src/sameverdict/decision.py) defines the terminal rule and
  both gaps. For classifier comparisons use full coverage, 0–1 loss and
  a margin in whole-batch error counts. Distinguish [conditional size](docs/sign-test.md)
  from [overall size and power](docs/design.md).
- [Schedule](src/sameverdict/schedule.py) takes the earliest possible
  stop, prices, capacity and a single allowance for the entire run.
  Check changes against the [deadline derivation](docs/theory.md).
- [Audit](src/sameverdict/audit.py) freezes the draw and buys whole
  requests using only paid answers. Charge both scores of a pair
  together. Stop at the first decisive response and replay receipts
  against trusted inputs and source values.
- [Benchmarks](benchmarks/) can see complete histograms. Keep them,
  training code and third-party dependencies out of the installed
  dispatcher. [Freeze one signed design](docs/study.md) before scoring.
  Keep raw inputs and receipts in `data/`. Share only track aggregates.

## Python

Use [uv](https://docs.astral.sh/uv/) from the repository root. Treat
warnings as errors. For changes to the mathematics, prefer a small
independent count or an exhaustive example at a boundary.

```sh
uv run --locked ruff check .
uv run --locked ruff format --check .
uv run --locked pytest
uv run --locked --group cc18 ty check
```

Use the [focused benchmark commands](docs/protocol.md#reproduce-the-mathematical-benchmark)
for power or tail calculations.

After packaging or README changes, follow the [Python workflow](.github/workflows/python.yml)
to test the installed wheel and README examples outside the checkout.

## Lean

Use the pinned toolchain and manifest in `formal/`. Keep the decision
and scheduling core independent of Mathlib. Separate symmetric decisions
from vote-specific cutoffs. Export statements through [SameVerdict.lean](formal/SameVerdict.lean)
and use private helpers for local arguments. Follow the Mathlib guides
for [style](https://mathlib.org/contribute/style.html) and
[documentation](https://mathlib.org/contribute/doc.html).

Build the affected target while editing. Check the hypotheses against
the derivation and state which numerical inputs are supplied separately.
Use the [proof guide](formal/README.md) for declaration review and local
checks. Fix warnings at the source and keep proofs free of placeholders
and extra axioms. Leave sandboxed kernel replay to [Linux CI](.github/workflows/lean.yml).
