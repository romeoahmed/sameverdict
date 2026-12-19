# Working on SameVerdict

Reply in the user's language. Use English for repository text, figures
and CLI output. Preserve unrelated changes and local data.

## Boundaries

- Keep the [library](src/sameverdict/) standard-library only. Rules
  determine verdicts, schedules set batch sizes, and audits see only
  paid answers. Buy paired scores together. Apply the allowance once per run.
- [Benchmarks](benchmarks/) count vote orders and samples from fixed
  populations. Keep integers or fractions until export. Check new
  identities on small independent examples near a decision boundary.
- [Study](study/) collectors write population tables. Compare schedules
  on the same ordered draw. Keep raw inputs and predictions in `data/`
  and local results in `runs/`. The [report](report/) reads only
  `runs/results.json`. Preview and export share a template.
- In [Lean](formal/), use the pinned toolchain and separate general
  decisions from cutoff arguments. Keep finite certificates needed for
  general theorems in Lean and evaluate example designs in Python.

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
for new public results.

## Preview the report

With [the report set up](docs/experiments.md#explore-the-results),
run this from the repository root and open [http://127.0.0.1:5000](http://127.0.0.1:5000).

```sh
uv run --locked --group report flask --app report run
```

On macOS, use `open runs/report.html` to view an existing offline copy.
After presentation changes, [export a fresh copy](docs/experiments.md#explore-the-results)
and compare its charts with the [study results](docs/experiments.md).

## Update the paper

Format the sources with `tex-fmt -r paper` from the repository root.
[Build the paper](README.md#explore-the-evidence) with LuaLaTeX and Biber.
To refresh figure data from `runs/benchmark.csv` and `runs/results.json`,
run `uv run --locked python -m paper.data` from the repository root.
Check the tables and quoted values against the same exports.
