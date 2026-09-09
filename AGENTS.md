# Working on KnowWhen

These instructions apply throughout the repository. Keep source comments,
docstrings, figures, CLI output, and repository prose in English; respond in the
user's preferred language. Follow explicit task constraints and preserve
unrelated working-tree and staged changes.

KnowWhen is a small research project on selective classification and fixed-batch
repair. Keep computations transparent, experiments reproducible, and claims
proportional to the evidence.

## Start with the relevant contract

Read [README.md](README.md), then the document that governs the change:

| Change                                              | Contract                                                                                |
| --------------------------------------------------- | --------------------------------------------------------------------------------------- |
| Ranking scores, selection, or metrics               | [Original protocol](docs/protocol.md), [extension protocol](docs/extension-protocol.md) |
| Batch proposals, label acquisition, or certificates | [Repair protocol](docs/repair-protocol.md), [theory](docs/repair-theory.md)             |
| Module boundaries                                   | [Architecture](docs/architecture.md)                                                    |
| Environment and repository policy                   | [Development](docs/development.md)                                                      |
| Commands, evidence layout, and audit limits         | [Reproducibility](docs/reproducibility.md)                                              |
| Interpretation and attribution                      | [Research record](docs/research-direction.md), [citation audit](docs/references.md)     |

Use `rg --files --hidden -g '!.git/**'` for an inventory that respects ignore
rules. Do not routinely scan environments, downloaded data, or raw runs. Ignored
local artifacts may be absent from a fresh checkout.

## Implementation

Compose small array transformations, with fitting, randomness, downloads,
writes, and rendering at explicit boundaries. Use ordinary NumPy/SciPy operations,
scikit-learn pipelines, `pathlib`, and `argparse`. Add abstractions only when they
resolve a concrete need; avoid custom estimator hierarchies and registries.

Use frozen, slotted dataclasses for meaningful value groups. Their arrays remain
mutable: leave caller-owned arrays unchanged, while allowing local temporary
updates. Validate shapes, finiteness, and domains at public boundaries; use
strict alignment checks for corresponding sequences. Keep NumPy-style docstrings
and annotations that clarify contracts.

Reuse neighbor queries, per-k Validation statistics, and proposal orderings.
Compute local Test scores only for the selected candidate. Use explicit seeds
and scoped native thread limits. Render PNG figures with Matplotlib Figure/Agg.

## Scientific invariants

| Partition  | Permitted use                                                                           |
| ---------- | --------------------------------------------------------------------------------------- |
| Train      | Fit classifier, preprocessing, and PCA geometry                                         |
| Reference  | Estimate errors/residuals, Trust support, and temperature; train repair error predictor |
| Validation | Choose candidates, ranking thresholds, or repair proposals and caps                     |
| Test       | Evaluate frozen ranking scores and policies                                             |
| Deployment | Separate repair target; reveal only purchased pair labels before the audit decision     |

Keep partition identities disjoint and the classifier fixed across selectors.
Test labels and Test-score statistics must not influence parameter selection.
Preserve dataset fingerprints, split identities, warnings, and candidate choices.

Lower scores mean greater confidence. Residuals are ranking corrections, not
calibrated probabilities; do not clip scores to [0, 1]. Validation AURC selects
ranking candidates. Exact candidate ties favor weaker correction, then larger
neighborhoods, as enumerated in `protocol.py`.

AURC averages conditional risks over nonempty ranked prefixes. Average uniform
orders within exact score ties; keep near-ties distinct. Neighbor-distance ties
follow recorded Reference order and library behavior. AUGRC is secondary and
does not select parameters. Validation threshold budgets accept whole score-tie
blocks with `score <= threshold`; actual Test coverage can differ. Zero
acceptance has undefined risk, and zero original errors have undefined error
capture. Represent these as JSON null and report defined-value counts.

For repair, freeze proposals and matching before querying Deployment labels.
Pass only purchased prefixes to certificates, charge both pair endpoints, and
preserve the exact accepted count. Distinguish early certification from a full
replacement census. The guarantee concerns the fixed batch under the stated
sampling design; it does not transfer to future inputs. Keep the fitted v1
protocol intact when adding separate post-outcome comparator replays.

## Verification

Use Python 3.14, uv, and the committed lockfile. Do not upgrade dependencies
incidentally; synchronize the lockfile when dependencies intentionally change.
For Python, dependency, or tooling changes, run:

```sh
uv sync --locked
uv run ruff check .
uv run ruff format --check .
uv run ty check --error-on-warning
uv run pytest
```

Preserve the single `pytest.toml`, strict warnings, importlib imports, and normal
Ruff/ty discovery. The narrow Digits-loader warning exception is documented in
development notes; reassess it on dependency changes. Do not add blanket
suppressions. For packaging changes, also build with `uv build --no-sources` and
verify the wheel's imports and CLI outside the checkout.

Test stable behavior: mathematical identities, ties, empty selections, input
ownership, split isolation, Test-independent selection, and corrupted evidence.
Check finite-population formulas against independent small combinatorial
calculations, including odd totals and censuses. Use bounded Hypothesis cases
and real small pipelines. Avoid trained-weight snapshots, timing thresholds,
library-internal mocks, and assertions that a research method must win.

Start pipeline changes with a small trial, then reproduce the affected study.
For numerical refactors, compare saved arrays, candidate choices, and metrics
with available reference runs. Explain differences instead of overwriting them.
Documentation-only changes need link, command, citation, and mathematical checks;
they do not require a full benchmark rerun. Check both rendering and meaning
without adding a permanent renderer dependency. Report checks actually performed.

## Evidence and writing

Change protocol definitions, implementation, audit expectations, tests, and
scientific descriptions together. Version changes to frozen grids or metric
semantics; do not relax audits to accept incompatible evidence.

Use fresh run/report paths. Keep raw runs in ignored `runs/` and downloads in
ignored `data/`. Curated result directories are research evidence: preserve
generated numbers and historical hashes, and rebuild revised results from
audited raw runs. Never rewrite an old manifest to attribute it to new code.
Use strict JSON and load numerical archives with pickle disabled.

Preserve hypotheses, adaptation chronology, and negative findings. Distinguish
oracle identities, heuristic estimators, empirical outcomes, and guarantees.
Overlapping splits are not independent confirmation; split SD is descriptive.

Use `$...$` and `$$` for Markdown mathematics. Define symbols and assumptions.
Check attribution against primary papers, proceedings, or official dataset
records, and distinguish publication dates from preprint revisions. Record
access limitations in the citation audit; do not invent references or guarantees.

Keep enduring verification notes in reproducibility documentation. Avoid separate
completion reports, machine-specific paths, duplicate instruction files, and
invented release metadata. Update these instructions when the workflow changes.
