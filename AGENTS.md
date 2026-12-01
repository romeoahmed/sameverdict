# Working on KnowWhen

Use English for repository prose, comments, figures, and CLI output. Reply in
the user's language. Preserve unrelated staged and working-tree changes.

## Choose the protocol

Start with the [study index](README.md#study-records). For ranking changes, read
the [original](docs/protocol.md) and [extension](docs/extension-protocol.md)
protocols. For fixed-batch repair, read the [repair protocol](docs/repair-protocol.md)
and [certificate proof](docs/repair-theory.md). For same-label retraining and
exchange size, use the [budget protocol](docs/budget-protocol.md). Candidate order, caps, and
audit looks are part of the protocol. Version changes to frozen grids or metric
semantics and update implementation, audit, tests, and descriptions together.

- Fit the fixed classifiers, preprocessing, and PCA on Train. For the budget
  comparators, refit the scaler and classifier on Train plus the purchased rows. Use Reference for errors,
  residuals, temperature, class support, and the repair error predictor.
- Choose ranking parameters by Validation AURC and thresholds by Validation
  coverage. Keep Test scores and labels out of selection. Preserve exact score
  ties, candidate tie order, and unclipped residual scores. Store undefined
  risk or error capture as JSON null.
- Freeze repair proposals and matching before buying Deployment labels. Sample
  whole pairs without replacement, pass only purchased prefixes to certificates,
  and charge both endpoints. Preserve the exact accepted count and distinguish
  an early certificate from a replacement census. Replay post-outcome
  comparators separately from the fitted protocol.

## Implement and verify

Use small NumPy/SciPy operations and scikit-learn pipelines. Keep fitting,
randomness, I/O, and rendering explicit. Leave caller-owned arrays unchanged,
reuse neighbor queries and proposal orderings, and compute local Test scores
only for selected candidates. See [Architecture](docs/architecture.md) for the
module boundaries and [Development](docs/development.md) for tooling.

Run from the repository root with Python 3.15 and the committed lockfile:

```sh
uv sync --locked
uv run ruff check .
uv run ruff format --check .
uv run ty check
uv run pytest
```

For packaging, also run `uv build --no-sources` and check imports and CLI from
the installed wheel outside the checkout. Keep strict warnings and the single
`pytest.toml`. Test numerical rules against independent calculations, including
ties, odd finite populations, and censuses. Use small fitted trials for
partition isolation and evidence replay.

## Protect research evidence

Use `rg --files --hidden -g '!.git/**'` to inventory the checkout. Downloads in
`data/` and raw runs in `runs/` are local. Use fresh destinations. Compare a
small trial first, then reproduce the affected study for numerical changes.
Check arrays, choices, and metrics against prior evidence and explain any
difference. Keep historical manifests attached to their original results.
[Reproducibility](docs/reproducibility.md) gives the commands and audit limits.

For editorial work, check links, commands, citations, and math rendering.
Preserve generated table values, negative results, and the order in which
hypotheses and comparators were introduced. Distinguish overlapping data
splits from audit repetitions on fixed batches. Record changes motivated by
results in the [research record](docs/research-direction.md) and source access
limitations in the [citation audit](docs/references.md).
