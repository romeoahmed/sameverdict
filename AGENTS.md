# Working on SameVerdict

Reply in the user's language. Use English for repository text, figures
and CLI output. Preserve unrelated changes and local data.

## Boundaries

- [Library](src/sameverdict/) uses the standard library. A rule decides,
  a schedule sizes requests, and an audit sees only paid answers.
  Keep paired scores in one purchase and apply the allowance once per run.
- [Benchmarks](benchmarks/) count vote orders and samples from fixed
  populations. Keep integers or fractions until export. Check new
  identities on small independent examples near a decision boundary.
- [Study](study/) collectors write population tables. Compare schedules
  on the same ordered draw. Keep raw inputs and predictions in `data/`
  and local results in `runs/`. The [report](report/) reads only
  `runs/results.json`. Preview and export share a template.
- [Lean](formal/) uses the pinned toolchain. Keep general decisions
  separate from cutoff-specific arguments. Distinguish theorem
  hypotheses from numerical checks supplied by Python.

## Focused checks

From the repository root, use [uv](https://docs.astral.sh/uv/).

```sh
uv run --locked ruff check .
uv run --locked ruff format --check .
uv run --locked python -m pytest
uv run --locked --all-groups ty check
```

For packaging or README changes, see the [wheel check](.github/workflows/python.yml).
For numerical work, choose the relevant [benchmark](docs/benchmarks.md).

From `formal/`, build the affected module with `lake build`. Follow the
Mathlib guides for [style](https://mathlib.org/contribute/style.html)
and [documentation](https://mathlib.org/contribute/doc.html). Keep
proofs free of placeholders and extra axioms. Update the [proof index](formal/README.md)
for new public results. Leave sandboxed kernel replay to [Linux CI](.github/workflows/lean.yml).

## Preview the report

From the repository root, run the following command and open
[http://127.0.0.1:5000](http://127.0.0.1:5000).

```sh
uv run --locked --group report flask --app report run
```

On macOS, use `open runs/report.html` to view an existing offline copy.
After presentation changes, [export a fresh copy](docs/experiments.md#explore-the-results)
and compare its charts with the [study results](docs/experiments.md).
