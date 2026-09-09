# AGENTS.md

## Purpose and scope

KnowWhen is a small Python research project on selective classification: a frozen
classifier predicts labels, and local error evidence changes which predictions
are accepted. Keep the implementation small, the experiments reproducible, and
claims proportional to the evidence.

These instructions apply throughout the repository. Keep repository prose,
comments, docstrings, figures, and CLI output in English; respond to the user in
their preferred language. Follow explicit task constraints. Preserve unrelated
working-tree and staged changes.

## Find the relevant code

Start with [README.md](README.md). Use `rg --files --hidden -g '!.git/**'` for
an inventory that respects ignore rules. Do not scan environments, downloaded
data, or raw runs as part of routine code review. Do not assume ignored local
artifacts exist in a fresh clone.

| Location                                   | Responsibility                                                                 |
| ------------------------------------------ | ------------------------------------------------------------------------------ |
| `src/knowwhen/data.py`                     | Fixed dataset definitions, UCI archive verification, deduplication, splits     |
| `src/knowwhen/protocol.py`                 | Model names, candidate grids/order, required selectors                         |
| `src/knowwhen/scores.py`, `metrics.py`     | Score construction, neighborhood statistics, ranking and acceptance semantics  |
| `src/knowwhen/experiment.py`               | Fitting, validation selection, trial and manifest persistence                  |
| `src/knowwhen/evidence.py`                 | Protocol completeness and replay of saved metrics/policies                     |
| `src/knowwhen/report.py`, `diagnostics.py` | Derived tables, diagnostics, PNG figures                                       |
| `src/knowwhen/cli.py`                      | `knowwhen run`, `audit`, and `report` commands                                 |
| `tests/`                                   | Scientific invariants, pipeline isolation, evidence damage, report integration |
| `scripts/projection_check.py`              | Deterministic illustration of an oracle identity                               |

Read [architecture](docs/architecture.md) for data flow and
[development](docs/development.md) for tooling and repository-content policy.
Read the relevant [original](docs/protocol.md) or
[extension](docs/extension-protocol.md) protocol before changing experimental
behavior. The executable definitions and their documentation must agree.

## Environment and checks

Run commands from the repository root. Use Python 3.14, uv, and the committed
`uv.lock`. Keep `pyproject.toml` and the lockfile synchronized when dependencies
intentionally change; do not upgrade dependencies incidentally.

```sh
uv sync --locked
uv run ruff check .
uv run ruff format --check .
uv run ty check --error-on-warning
uv run pytest
```

Run these checks for Python, dependency, or tool-configuration changes. Use
`uv run pytest tests/test_metrics.py` or another relevant test file while iterating.
For packaging changes, also run `uv build --no-sources` and check that the built
wheel imports and exposes the CLI outside the source checkout.

For documentation-only changes, check affected links, commands, and mathematical
notation; a complete benchmark rerun is unnecessary. Check math with a compatible
renderer when available, and review its meaning separately. Do not add a permanent
renderer dependency solely to validate a prose edit.

Keep `pytest.toml` as the only pytest configuration. Preserve strict warnings,
importlib imports, Ruff's configured rules, and ty's normal discovery. Do not add
blanket suppressions to make checks pass. The narrowly scoped Digits-loader warning
exception is explained in development notes; reassess it on dependency changes.
Report the checks actually run and any limitations, without copying old pass counts.

## Implementation conventions

- Compose small array transformations. Keep fitting, randomness, downloads, and
  writes at explicit boundaries; avoid global mutable state and hidden RNGs.
- Use frozen, slotted dataclasses for meaningful value groups. Their arrays are
  not deeply immutable: never mutate caller-owned arrays. Local temporaries may
  be updated without creating unnecessary copies.
- Prefer ordinary NumPy/SciPy operations, scikit-learn pipelines, `pathlib`, and
  `argparse`. Avoid custom estimator hierarchies, registries, and configuration
  frameworks unless the task establishes a concrete need.
- Validate numeric shapes, finiteness, and domain constraints at public boundaries.
  Use strict alignment checks where sequences must match. Keep docstrings in
  NumPy style and add annotations where they clarify contracts.
- Reuse neighbor queries and per-k validation statistics. Evaluate local Test
  scores only for the selected candidate; do not retain all Test candidates.
- Render scientific figures with the explicit Matplotlib Figure/Agg interface.
  Result figures are PNG; do not introduce PDF result generation.

## Scientific invariants

| Partition  | Permitted use                                                   |
| ---------- | --------------------------------------------------------------- |
| Train      | Fit preprocessing, classifier, and PCA geometry                 |
| Reference  | Estimate errors/residuals, Trust class support, and temperature |
| Validation | Choose hyperparameters and coverage thresholds                  |
| Test       | Evaluate the chosen scores and frozen policies                  |

Keep sample identities disjoint and the classifier fixed across selectors in each
trial. Test labels or Test-score statistics must not influence parameter selection.
Use explicit seeds and scoped native thread limits. Preserve recorded dataset
fingerprints, split identities, warnings, and candidate choices.

Lower scores mean greater confidence. Residual corrections are ranking scores,
not calibrated probabilities; do not clip them merely to force values into [0, 1].
Validation AURC chooses local candidates; exact ties favor weaker correction and
then larger neighborhoods, as enumerated in `protocol.py`.

AURC is the mean of conditional risks at nonempty ranked prefixes. Exact score
ties average uniform within-block orderings; near-ties remain distinct. Neighbor
distance ties follow the recorded reference order and library behavior, a separate
convention. AUGRC integrates accepted-error mass and is secondary to selection.

Acceptance uses `score <= threshold`. Validation budgets accept whole tie blocks;
Test coverage is measured, not guaranteed. Zero acceptance has undefined
conditional risk (`None`/JSON null). Zero original errors have undefined error
capture. Keep retrospective ranking separate from frozen-threshold outcomes.

## Change experiments and evidence together

When adding or changing a selector, trace its protocol definition, validation
selection, audit expectations, reporting, tests, and paper description. Version
changes to frozen grids or metric semantics and explicitly handle historical
evidence; do not relax the audit just to accept incompatible records.

Use a small trial for pipeline changes before the relevant full reproduction.
Choose unused output paths; both run and report destinations must be fresh:

```sh
uv run knowwhen run --datasets digits --models logistic --seeds 0 --output runs/check
uv run knowwhen audit runs/check
uv run knowwhen report runs/check --output runs/check-report
```

Complete-study commands are in README. `--extended` adds selectors; it does not
add the extra datasets automatically. Preserve source checksums and dataset
preprocessing choices when reproducing a study. For numerical refactors, compare
saved arrays, candidate choices, and metrics against the relevant reference when
raw evidence is available. Explain differences instead of overwriting them.

Keep raw runs under ignored `runs/` and downloaded data under ignored `data/`.
The versioned `docs/results/`, `docs/extension-results/`, and
`docs/projection-results/` are curated research evidence. Do not delete them as
build output or hand-edit generated numbers. Generate reports from audited raw
runs, inspect them, and deliberately update the appropriate research artifacts.

`knowwhen audit` needs the raw trial directory tree and NPZ arrays; it cannot audit
a compact report directory. Historical manifest hashes describe historical source.
Never rewrite them to claim an old experiment used new code. Load numerical
archives with pickle disabled and write strict JSON. See
[reproducibility](docs/reproducibility.md) for evidence layout and audit limits.

## Tests and research writing

Test behavior that survives refactoring: ordering/tie identities, empty-selection
semantics, array ownership, split isolation, Test-independent selection, and
rejection of incomplete or corrupted evidence. Use independent small calculations
and bounded Hypothesis cases. Prefer real small pipeline tests to mocks of library
internals. Avoid trained-weight snapshots, timing thresholds, redundant tests for
prose changes, and tests requiring an empirical method to outperform a baseline.

Preserve hypotheses, adaptation chronology, and negative findings in
[the research record](docs/research-direction.md). Keep the
[paper](docs/paper.md), protocols, and evidence consistent. Reused or overlapping
splits are not independent confirmation; paired SD is not a confidence interval.
Do not infer novelty, dominance, or certified risk control from successful tests
or empirical gains. Distinguish oracle identities, heuristic estimators, and
finite-sample ranking performance.

Use `$...$` for inline math and `$$` blocks for display math. Define symbols and
check assumptions as well as rendering. Verify citations against original papers,
proceedings, or official dataset records; distinguish publication dates from
preprint revisions. Keep claim-specific support and access limitations in
[the citation audit](docs/references.md). Do not invent references, author metadata,
DOIs, guarantees, or missing baseline results.

Keep enduring verification notes in reproducibility documentation. Do not create
separate task-completion reports, hard-code local machine paths, or add redundant
agent-instruction files. Update this file when the actual workflow changes.
